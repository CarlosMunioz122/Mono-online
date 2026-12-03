'use strict';
const http=require('http'),fs=require('fs'),path=require('path');
const {WebSocketServer}=require('ws');
const crypto=require('crypto');const OWNER_KEY=process.env.OWNER_KEY||'';
const sha=x=>crypto.createHash('sha256').update(String(x)).digest();
/* ===== MONO · lógica compartida (cliente local + servidor) ===== */
const TAU=Math.PI*2;
const clamp=(v,a,b)=>v<a?a:v>b?b:v;
const angd=(a,b)=>{let d=(a-b)%TAU;if(d>Math.PI)d-=TAU;if(d<-Math.PI)d+=TAU;return d};
const MAPS=[
  {id:0,n:'Backrooms',e:'🟨',cell:4.4,N:22,loops:.22,h:4.4},
  {id:1,n:'Minas',e:'⛏️',cell:3.6,N:26,loops:.06,h:3.6},
  {id:2,n:'Hospital',e:'🏥',cell:4,N:22,loops:.14,h:4.1},
  {id:3,n:'Instituto',e:'🏫',cell:4.2,N:22,loops:.16,h:3.9}];
const MODES=[{n:'1 monstruo',e:'👹',k:1},{n:'2 monstruos',e:'👹👹',k:2},{n:'Cambiaformas',e:'🎭',k:1,sh:1}];
const RULES={match:270,ping:20,freeze:8,count:5,end:9,maxP:12,atkR:2.7,atkCd:1.1,botWalk:4.1,botRun:5.2,auto:60,ts:9};
function mulberry(a){return()=>{a|=0;a=a+0x6D2B79F5|0;let t=Math.imul(a^a>>>15,1|a);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}
function genMaze(mid,seed){
  const M=MAPS[mid],N=M.N,C=M.cell,r=mulberry(seed>>>0),op=new Uint8Array(N*N),vis=new Uint8Array(N*N);
  const D=[[0,-1,1,4],[1,0,2,8],[0,1,4,1],[-1,0,8,2]],st=[0];vis[0]=1;
  while(st.length){const c=st[st.length-1],x=c%N,y=c/N|0,nb=[];
    for(const d of D){const nx=x+d[0],ny=y+d[1];if(nx>=0&&ny>=0&&nx<N&&ny<N&&!vis[ny*N+nx])nb.push(d)}
    if(!nb.length){st.pop();continue}
    const d=nb[r()*nb.length|0],n=(y+d[1])*N+x+d[0];op[c]|=d[2];op[n]|=d[3];vis[n]=1;st.push(n)}
  for(let y=0;y<N;y++)for(let x=0;x<N;x++){
    if(x<N-1&&!(op[y*N+x]&2)&&r()<M.loops){op[y*N+x]|=2;op[y*N+x+1]|=8}
    if(y<N-1&&!(op[y*N+x]&4)&&r()<M.loops){op[y*N+x]|=4;op[(y+1)*N+x]|=1}}
  const T=.6,w=[];
  for(let y=0;y<=N;y++)for(let x=0;x<N;x++){const wall=y===0||y===N||!(op[y*N+x]&1);if(wall)w.push([(x+.5)*C,y*C,C+T,T])}
  for(let x=0;x<=N;x++)for(let y=0;y<N;y++){const wall=x===0||x===N||!(op[y*N+x]&8);if(wall)w.push([x*C,(y+.5)*C,T,C+T])}
  return{N,C,op,w,T,mid,h:M.h}
}
function bfs(mz,from){const N=mz.N,dist=new Int16Array(N*N).fill(-1),par=new Int16Array(N*N).fill(-1),q=[from];dist[from]=0;
  for(let i=0;i<q.length;i++){const c=q[i],o=mz.op[c];
    for(const [b,n] of [[o&1,c-N],[o&2,c+1],[o&4,c+N],[o&8,c-1]])if(b&&dist[n]<0){dist[n]=dist[c]+1;par[n]=c;q.push(n)}}
  return{dist,par}}
const cellOf=(mz,x,z)=>clamp(z/mz.C|0,0,mz.N-1)*mz.N+clamp(x/mz.C|0,0,mz.N-1);
const cellPos=(mz,c)=>[(c%mz.N+.5)*mz.C,((c/mz.N|0)+.5)*mz.C];
const r2=v=>Math.round(v*100)/100;
const cleanName=s=>String(s||'Mono').replace(/[^\p{L}\p{N} _.-]/gu,'').trim().slice(0,14)||'Mono';
const cleanSkin=s=>{s=s||{};const i=(v,m)=>Number.isInteger(v)&&v>=0&&v<m?v:0;return{f:i(s.f,8),h:i(s.h,7),g:i(s.g,4)}};
function createRound(code,send){
  const MID=clamp(parseInt(String(code).slice(1))||0,0,MAPS.length-1);
  const S={kind:'round',auto:RULES.auto,ts:0,tsBy:0,lobT:0,code,map:MID,ph:'lobby',players:new Map(),pt:0,pg:0,fz:0,et:0,mz:null,bots:[],killers:[],mode:0,seed:0,dirty:true,acc:0};
  const P=()=>[...S.players.values()];
  const pickMax=a=>{const m=Math.max(...a),c=a.map((v,i)=>v===m?i:-1).filter(i=>i>=0);return c[Math.random()*c.length|0]};
  const info=()=>({t:'li',kind:'round',ph:S.ph,map:S.map,au:r2(Math.max(0,S.auto)),ps:P().map(p=>({id:p.id,nm:p.nm,sk:p.sk,vk:p.vk,k:S.killers.includes(p.id)?1:0,ow:p.ow?1:0,sd:p.sd?1:0,al:p.al?1:0,rl:p.role})),
    kc:[0,1,2].map(i=>P().filter(p=>p.vk===i).length)});
  function startMsg(late){const sp={};for(const p of P())if(p.role)sp[p.id]=[r2(p.x),r2(p.z)];
    return{t:'start',map:S.map,seed:S.seed,mode:S.mode,ks:S.killers.slice(),bots:S.bots.map(b=>[r2(b.x),r2(b.z),b.sk||0]),dsk:S.dsk||{},pt:S.pt,fz:S.fz,sp,late:late?1:0}}
  function join(id,nm,sk){
    if(S.players.size>=RULES.maxP)return false;
    const p={id,nm:cleanName(nm),sk:cleanSkin(sk),x:0,y:0,z:0,a:0,an:0,al:1,vk:-1,cd:0,role:''};
    S.players.set(id,p);send(id,{t:'welcome',id,code:S.code,kind:'round',map:S.map});
    if(S.ph==='play'||S.ph==='end'){p.al=0;p.role='';send(id,startMsg(true))}
    S.dirty=true;return true}
  function leave(id){
    const p=S.players.get(id);if(!p)return;S.players.delete(id);S.dirty=true;
    if(S.ph==='play'&&S.killers.includes(id)){S.killers=S.killers.filter(k=>k!==id);const b={x:p.x,z:p.z,a:p.a,an:0,cd:2,tg:null,rt:0,sk:0};S.bots.push(b);send(null,{t:'kbot',id,bot:[r2(p.x),r2(p.z)]})}
    if(S.players.size===0){S.ph='lobby';S.killers=[];S.bots=[];S.auto=RULES.auto;S.ts=0}}
  function kill(v,kid){v.al=0;S.dirty=true;send(null,{t:'kill',id:v.id,k:kid,x:r2(v.x),y:r2(v.y),z:r2(v.z)})}
  function atk(p){
    if(S.ph!=='play'||!S.killers.includes(p.id)||S.fz>0||p.cd>0||p.stn>0)return;p.cd=RULES.atkCd;send(null,{t:'atk',id:p.id});
    let best=null,bd=1e9;for(const v of P()){if(v.role!=='s'||!v.al||v.god)continue;const dx=v.x-p.x,dz=v.z-p.z,d=Math.hypot(dx,dz);
      if(d<=RULES.atkR&&Math.abs(angd(p.a,Math.atan2(dx,dz)))<1.15&&d<bd){bd=d;best=v}}
    if(best)kill(best,p.id)}
  function start(){
    const ps=P();if(!ps.length)return;
    const kc=[0,0,0];ps.forEach(p=>{if(p.vk>=0)kc[p.vk]++});
    S.mode=pickMax(kc);const MD=MODES[S.mode];
    S.seed=Math.random()*4294967296>>>0;S.mz=genMaze(S.map,S.seed);const mz=S.mz,n=mz.N*mz.N;
    const s0=Math.random()*n|0,bf=bfs(mz,s0);
    const far=[];for(let i=0;i<n;i++)if(bf.dist[i]>=0)far.push(i);far.sort((a,b)=>bf.dist[b]-bf.dist[a]);
    const near=[];for(let i=0;i<n;i++)if(bf.dist[i]>=0&&bf.dist[i]<=3)near.push(i);near.sort(()=>Math.random()-.5);
    const humans=Math.min(MD.k,Math.max(0,ps.length-1)),sh=ps.slice().sort(()=>Math.random()-.5);
    S.killers=sh.slice(0,humans).map(p=>p.id);S.bots=[];
    const spots=[];for(let i=0;i<MD.k;i++)spots.push(far[Math.min(far.length-1,i*Math.floor(far.length/Math.max(4,MD.k*4)))]);
    let k=0,ki=0;
    for(const p of ps){p.al=1;p.cd=0;p.stn=0;p.wb=0;p.role=S.killers.includes(p.id)?'k':'s';p.an=0;
      const c=p.role==='k'?spots[ki++]:near[k++%near.length],pos=cellPos(mz,c);p.x=pos[0];p.z=pos[1];p.y=0}
    const survs=ps.filter(p=>p.role==='s');S.dsk={};
    const rsk=()=>survs.length?survs[Math.random()*survs.length|0].sk:0;
    if(MD.sh)for(const id of S.killers)S.dsk[id]=rsk();
    for(;ki<MD.k;ki++){const pos=cellPos(mz,spots[ki]);S.bots.push({x:pos[0],z:pos[1],a:0,an:0,cd:2,tg:null,rt:0,sk:MD.sh?rsk():0})}
    S.auto=0;S.ts=0;S.tsBy=0;S.ph='play';S.pt=RULES.match;S.pg=RULES.ping;S.fz=RULES.freeze;S.dirty=true;send(null,startMsg(false))}
  function end(w){S.ph='end';S.et=RULES.end;S.dirty=true;send(null,{t:'end',w,ks:S.killers.slice()})}
  function toLobby(){S.ph='lobby';S.killers=[];S.bots=[];for(const p of P()){p.al=1;p.role='';p.vk=-1;p.an=0;p.wb=0;p.stn=0}S.lobT=.6;S.auto=RULES.auto;S.ts=0;S.tsBy=0;S.dirty=true;send(null,{t:'lobby'})}
  function botTick(dt){
    if(S.fz>0)return;
    const surv=P().filter(p=>p.role==='s'&&p.al&&!p.god);
    for(let bi=0;bi<S.bots.length;bi++){const b=S.bots[bi];b.cd-=dt;b.rt-=dt;if(b.stn>0){b.stn-=dt;b.an=0;continue}
      if(!surv.length){b.an=0;continue}
      const mz=S.mz,bc=cellOf(mz,b.x,b.z),bf=bfs(mz,bc);
      if(b.rt<=0||!S.players.get(b.tg)||!S.players.get(b.tg).al){b.rt=.4;let bd=1e9;for(const p of surv){const d=bf.dist[cellOf(mz,p.x,p.z)];if(d<bd){bd=d;b.tg=p.id}}}
      const tp=S.players.get(b.tg);if(!tp)continue;const tc=cellOf(mz,tp.x,tp.z);let tx,tz;
      if(bc===tc){tx=tp.x;tz=tp.z}else{let c=tc,g=0;while(bf.par[c]!==bc&&bf.par[c]>=0&&g++<400)c=bf.par[c];const q=cellPos(mz,c);tx=q[0];tz=q[1]}
      const dx=tx-b.x,dz=tz-b.z,d=Math.hypot(dx,dz),pd=Math.hypot(tp.x-b.x,tp.z-b.z),run=pd<14,sp=run?RULES.botRun:RULES.botWalk;
      if(d>.05){const s=Math.min(d,sp*dt);b.x+=dx/d*s;b.z+=dz/d*s;b.a=Math.atan2(dx,dz)}b.an=run?2:1;
      if(pd<1.9&&b.cd<=0){b.cd=RULES.atkCd+.4;b.a=Math.atan2(tp.x-b.x,tp.z-b.z);send(null,{t:'atk',id:'bot',bi});kill(tp,'bot')}}}
  const inFront=(p,x,z)=>{const dx=x-p.x,dz=z-p.z,d=Math.hypot(dx,dz);return d<=4.4&&(d<.8||Math.abs(angd(p.a,Math.atan2(dx,dz)))<.9)};
  function barrage(dt){for(const p of P()){if(!p.wb||!p.ow||!p.al||!p.role)continue;p.wbT-=dt;if(p.wbT>0)continue;p.wbT=.22;
    if(p.role==='k'){if(S.fz>0)continue;for(const v of P())if(v.role==='s'&&v.al&&!v.god&&inFront(p,v.x,v.z))kill(v,p.id)}
    else{for(const kid of S.killers){const k=S.players.get(kid);if(k&&k.al&&inFront(p,k.x,k.z)){k.stn=1.3;send(k.id,{t:'stun',d:1.3})}}
      for(const b of S.bots)if(inFront(p,b.x,b.z))b.stn=1.3}}}
  function playTick(dt){
    for(const p of S.players.values()){if(p.cd>0)p.cd-=dt;if(p.stn>0)p.stn-=dt}
    if(S.ts>0){S.ts-=dt;if(S.ts<=0){S.ts=0;S.tsBy=0;send(null,{t:'ts',by:0,d:0})}barrage(dt)}
    else{S.pt-=dt;if(S.fz>0)S.fz=Math.max(0,S.fz-dt);
      S.pg-=dt;if(S.pg<=0){S.pg+=RULES.ping;send(null,{t:'rv',l:P().filter(p=>p.role==='s'&&p.al).map(p=>[p.id,r2(p.x),r2(p.z)]),k:P().filter(p=>p.role==='k').map(p=>[p.id,r2(p.x),r2(p.z)]),kb:S.bots.map(b=>[r2(b.x),r2(b.z)])})}
      botTick(dt);barrage(dt)}
    const surv=P().filter(p=>p.role==='s');
    if(surv.length&&!surv.some(p=>p.al))end('k');
    else if(S.pt<=0)end('s');
    else if(!surv.length&&S.players.size)end('k')}
  function snap(){return{t:'s',ph:S.ph,pt:r2(S.pt),pg:r2(S.pg),fz:r2(S.fz),au:r2(Math.max(0,S.auto)),ts:r2(S.ts),
    ps:P().map(p=>[p.id,r2(p.x),r2(p.y),r2(p.z),r2(p.a),p.an,p.al]),b:S.bots.map(b=>[r2(b.x),r2(b.z),r2(b.a),b.an])}}
  function msg(id,m){
    const p=S.players.get(id);if(!p||!m||typeof m!=='object')return;const num=v=>typeof v==='number'&&isFinite(v);
    switch(m.t){
      case'st':if(S.ph==='play'&&(!p.al||S.pt>RULES.match-.6||p.stn>0||(S.ts>0&&id!==S.tsBy)))break;if(S.ph==='lobby'&&S.lobT>0)break;if(num(m.x)&&num(m.z)){p.x=clamp(m.x,-500,500);p.z=clamp(m.z,-500,500);p.y=num(m.y)?clamp(m.y,-5,20):0;p.a=num(m.a)?m.a:0;p.an=m.an===1||m.an===2?m.an:0}break;
      case'vote':if(S.ph!=='lobby')break;if(Number.isInteger(m.k)&&m.k>=0&&m.k<3)p.vk=m.k;S.dirty=true;break;
      case'skin':p.sk=cleanSkin(m.sk);S.dirty=true;break;
      case'atk':atk(p);break;
      case'sd':if(!p.ow)break;p.sd=m.v?1:0;if(!p.sd)p.wb=0;S.dirty=true;send(null,{t:'sd',id,v:p.sd});break;
      case'wb':if(!p.ow||!p.sd)break;p.wb=m.v?1:0;p.wbT=0;send(null,{t:'wb',id,v:p.wb});break;
      case'ts':if(!p.ow||S.ph!=='play'||S.ts>0)break;S.ts=RULES.ts;S.tsBy=id;send(null,{t:'ts',by:id,d:RULES.ts});break;
      case'cmd':ownerCmd(S,send,P,p,m);break;
      case'chat':{const s=String(m.m||'').replace(/[\u0000-\u001f]/g,'').slice(0,80).trim();if(s)send(null,{t:'chat',id,nm:p.nm,m:s});break}}}
  function tick(dt){
    if(S.lobT>0)S.lobT-=dt;
    if(S.ph==='lobby'){if(S.players.size){S.auto-=dt;if(S.auto<=0){S.auto=0;start()}}}
    else if(S.ph==='play')playTick(dt);
    else if(S.ph==='end'){S.et-=dt;if(S.et<=0)toLobby()}
    if(S.dirty){S.dirty=false;send(null,info())}
    S.acc+=dt;if(S.acc>=1/15){S.acc=0;if(S.players.size)send(null,snap())}}
  function setOwner(id){const p=S.players.get(id);if(!p)return;p.ow=1;S.dirty=true;send(id,{t:'owner',v:1});send(id,{t:'sys',m:OWNER_HELP})}
  return{join,leave,msg,tick,S,setOwner,size:()=>S.players.size}
}
const OWNER_HELP='👑 Ahora eres owner · G: The World · E: puñetazos · Q: parar el tiempo · /dios · /tp nombre · /money n · /dyna';
function ownerCmd(S,send,P,p,m){const c=String(m.c||'').toLowerCase().slice(0,12),a=String(m.a||'').slice(0,20).trim().toLowerCase(),id=p.id;
  if(!p.ow){send(id,{t:'sys',m:'🔒 Solo el owner puede usar comandos'});return}
  if(c==='dios'){p.god=!p.god;send(id,{t:'god',v:p.god?1:0});send(id,{t:'sys',m:p.god?'👑 Modo dios: ACTIVADO (inmortal)':'👑 Modo dios: desactivado'})}
  else if(c==='tp'){if(!a){send(id,{t:'sys',m:'Uso: /tp nombre'});return}
    const t=P().find(q=>q!==p&&q.nm.toLowerCase()===a)||P().find(q=>q!==p&&q.nm.toLowerCase().startsWith(a))||P().find(q=>q!==p&&q.nm.toLowerCase().includes(a));
    if(!t){send(id,{t:'sys',m:'❌ No hay ningún jugador así'});return}
    p.x=t.x;p.z=t.z;send(id,{t:'tp',x:r2(t.x),z:r2(t.z)});send(id,{t:'sys',m:'🌀 Teletransportado a '+t.nm})}
  else if(c==='money'||c==='dyna')send(id,{t:'sys',m:'Ese comando solo funciona en la base'})
  else send(id,{t:'sys',m:'Comandos: /dios · /tp nombre · /money n · /dyna [n]'})}


/* ===== MONO · mundo base (hub): lógica compartida ===== */
const HS=3,HGW=72,HGH=56,HH=3.6;
const ORES=[{n:'Carbón',t:0,v:4,tm:1.2,c:0x2a2a30},{n:'Cobre',t:1,v:10,tm:1.6,c:0xd0803a},{n:'Hierro',t:2,v:25,tm:2.4,c:0xc4c4cc},{n:'Oro',t:2,v:45,tm:3,c:0xffd23a},{n:'Diamante',t:3,v:120,tm:4.5,c:0x4ae6ff},{n:'Rubí',t:3,v:220,tm:5.5,c:0xff3358}];
const PICKS=[{n:'Manos',t:0,sp:1,cost:0},{n:'Pico de madera',t:1,sp:1.7,cost:20},{n:'Pico de piedra',t:2,sp:2.6,cost:120},{n:'Pico de obsidiana',t:3,sp:4,cost:600}];
const BAGS=[{n:'Sin mochila',cap:6,cost:0},{n:'Mochila',cap:16,cost:80},{n:'Mochila mejorada',cap:40,cost:350}];
const DYN_COST=60;
const MONS=[{n:'Acechador',z:'zA',sp:2.2,rs:5.3,sight:20,hear:12,cr:1.7,col:0x2a1a30},{n:'Ciego',z:'zB',sp:2,rs:4.4,sight:0,hear:30,cr:1.8,col:0xcfc8b8},
  {n:'Guardián',z:'zC',sp:1.7,rs:3.1,sight:16,hear:14,cr:2.5,col:0x4a5058},{n:'Minero',z:'deep',sp:2.3,rs:5,sight:24,hear:12,cr:1.9,col:0x5a4430}];
const FUSE_SPOTS=[[28,6],[43,5],[53,5],[66,12],[55,29],[67,37],[28,37],[31,27],[43,37],[44,28],[62,8],[35,10]];
const hubT=(x,y)=>[(x+.5)*HS,(y+.5)*HS];
let _HL=null;
function hubLayout(){
  if(_HL)return _HL;
  const g=[],rm=[];for(let y=0;y<HGH;y++){g.push(new Array(HGW).fill('#'));rm.push(new Array(HGW).fill(''))}
  const carve=(x1,y1,x2,y2,t)=>{for(let y=y1;y<=y2;y++)for(let x=x1;x<=x2;x++){g[y][x]='.';rm[y][x]=t}};
  carve(24,42,46,53,'lobby');carve(8,44,22,53,'mineE');
  carve(35,22,37,41,'hall');carve(24,20,69,22,'hall');carve(47,23,49,41,'hall');carve(44,41,49,41,'hall');
  carve(26,4,44,13,'zB');carve(36,14,36,19,'zB');carve(50,4,68,13,'zC');carve(59,14,59,19,'zC');
  carve(52,26,68,38,'zA');carve(59,23,59,25,'zA');
  carve(26,26,32,38,'ctrl');carve(33,31,34,31,'ctrl');carve(39,26,45,38,'srv');carve(38,31,38,31,'srv');
  carve(60,44,66,50,'vent');
  carve(14,30,16,43,'mine');carve(10,24,20,30,'mine');carve(14,14,16,23,'mine');carve(17,20,22,22,'mine');carve(8,8,21,13,'mine');
  carve(3,26,9,28,'mine');carve(3,15,5,25,'mine');
  carve(2,3,6,14,'deep');carve(17,7,19,7,'deep');carve(14,2,22,6,'deep');
  const DD=[[36,17,'m'],[59,17,'m'],[59,24,'m'],[33,31,'m'],[38,31,'m'],[23,48,'f'],[23,21,'c']];
  const doors=[],dmap={};
  DD.forEach(([x,y,ty],i)=>{if(ty!=='m'){rm[y][x]='door'}g[y][x]='D';dmap[y*HGW+x]=i;
    const fl=(a,b)=>a>=0&&b>=0&&a<HGW&&b<HGH&&g[b][a]!=='#';
    const vert=fl(x,y-1)&&fl(x,y+1)&&!(fl(x-1,y)&&fl(x+1,y)&&ty!=='m'&&false);
    const horiz=fl(x-1,y)&&fl(x+1,y);
    const ax=(vert&&!horiz)?'v':'h',[cx,cz]=hubT(x,y);
    const d={i,x,y,ty,ax,cx,cz,b:[]};
    if(ty==='m'){const lat=1.15;for(const s of[-1,1]){const off=HS*1.1*s;d.b.push(ax==='v'?[cx+lat,cz+off]:[cx+off,cz+lat])}}
    else{for(const s of[-1,1]){const off=1.9*s;d.b.push(ax==='v'?[cx,cz+off]:[cx+off,cz])}}
    doors.push(d)});
  /* zonas de monstruos (máscaras) */
  const zone={};for(const k of['zA','zB','zC','deep'])zone[k]=new Uint8Array(HGW*HGH);
  const tiles={zA:[],zB:[],zC:[],deep:[]};
  for(let y=0;y<HGH;y++)for(let x=0;x<HGW;x++){const t=rm[y][x];if(zone[t]){zone[t][y*HGW+x]=1;if(g[y][x]==='.')tiles[t].push([x,y])}}
  /* profundidad de la mina y minerales */
  const dist=new Int16Array(HGW*HGH).fill(-1),q=[43*HGW+15];dist[43*HGW+15]=0;
  for(let i=0;i<q.length;i++){const c=q[i],cx=c%HGW,cy=c/HGW|0;for(const[ox,oy]of[[1,0],[-1,0],[0,1],[0,-1]]){const nx=cx+ox,ny=cy+oy;if(nx<0||ny<0||nx>=HGW||ny>=HGH)continue;
      const t=rm[ny][nx];if(g[ny][nx]!=='.'||dist[ny*HGW+nx]>=0||(t!=='mine'&&t!=='deep'))continue;dist[ny*HGW+nx]=dist[c]+1;q.push(ny*HGW+nx)}}
  const r=mulberry(777),ores=[];
  const oreAt=(d)=>{const v=r();if(d<18)return v<.7?0:1;if(d<34)return v<.25?0:v<.6?1:v<.85?2:3;if(d<46)return v<.2?1:v<.45?2:v<.75?3:4;return v<.2?3:v<.55?4:5};
  for(let y=0;y<HGH;y++)for(let x=0;x<HGW;x++){const t=rm[y][x];if((t!=='mine'&&t!=='deep')||g[y][x]!=='.')continue;
    for(const[ox,oy]of[[0,-1],[1,0],[0,1],[-1,0]]){const nx=x+ox,ny=y+oy;if(nx<0||ny<0||nx>=HGW||ny>=HGH||g[ny][nx]!=='#')continue;
      if(r()<(t==='deep'?.7:.5)){const[cx,cz]=hubT(x,y),o=oreAt(Math.max(0,dist[y*HGW+x]));ores.push({i:ores.length,x:cx+ox*(HS/2-.3),z:cz+oy*(HS/2-.3),o,nx:ox,nz:oy,y:r()*1.4+.7})}}}
  const L={g,rm,doors,dmap,zone,tiles,ores,dist,
    spawn:hubT(35,48),term:hubT(35,45),machine:hubT(11,48),mineGate:hubT(15,43),
    pads:[hubT(28,52),hubT(33,52),hubT(38,52),hubT(43,52)],
    ventA:[hubT(42,26)[0],26*HS+.5],ventAexit:[hubT(42,26)[0],26*HS+2.3],ventB:[hubT(62,45)[0],45*HS+.5],ventBexit:[hubT(62,45)[0],45*HS+2.3],cardPos:hubT(63,48),
    mon:[hubT(60,32),hubT(35,9),hubT(59,8),hubT(18,4)],
    lobbyRect:[24*HS,42*HS,47*HS,54*HS]};
  _HL=L;return L}
function createHub(code,send){
  const L=hubLayout(),g=L.g,rm=L.rm;
  const S={kind:'hub',code,players:new Map(),ts:0,tsBy:0,dirty:true,acc:0,t:0};
  S.doors=L.doors.map(()=>({o:0,n:0}));S.doors.forEach((d,i)=>{});
  S.items=[];S.bombs=[];S.ore=L.ores.map(()=>({alive:1,rt:0}));S.fuseIn=0;
  const pool=FUSE_SPOTS.slice().sort(()=>Math.random()-.5);
  for(let i=0;i<2;i++){const[x,z]=hubT(...pool[i]);S.items.push({k:'fuse',x,z,h:0,gone:0})}
  S.items.push({k:'card',x:L.cardPos[0],z:L.cardPos[1],h:0,gone:0});
  S.mons=L.mon.map((p,i)=>({i,x:p[0],z:p[1],a:0,st:0,tg:0,lose:0,wp:null,path:[],pt:0,cd:0,stn:0,mv:0}));
  const P=()=>[...S.players.values()];
  const solidT=(tx,ty)=>tx<0||ty<0||tx>=HGW||ty>=HGH||g[ty][tx]==='#'||(g[ty][tx]==='D'&&!S.doors[L.dmap[ty*HGW+tx]].o);
  const los=(x1,z1,x2,z2)=>{const dx=x2-x1,dz=z2-z1,n=Math.ceil(Math.hypot(dx,dz)/.5);for(let i=1;i<n;i++)if(solidT((x1+dx*i/n)/HS|0,(z1+dz*i/n)/HS|0))return false;return true};
  const cap=p=>BAGS[p.bag].cap,used=p=>p.ores.reduce((a,b)=>a+b,0);
  const invMsg=p=>send(p.id,{t:'inv',m:p.m,pk:p.pk,bag:p.bag,dyn:p.dyn,o:p.ores.slice(),cap:cap(p)});
  const info=()=>({t:'li',kind:'hub',ps:P().map(p=>({id:p.id,nm:p.nm,sk:p.sk,ow:p.ow?1:0,sd:p.sd?1:0,al:1,rl:'',rd:0}))});
  const near=(p,x,z,r)=>Math.hypot(p.x-x,p.z-z)<=r;
  function initMsg(){return{t:'init',doors:S.doors.map(d=>d.o),items:S.items.map(i=>[i.k==='fuse'?0:1,r2(i.x),r2(i.z),i.h,i.gone]),ore:S.ore.map(o=>o.alive?1:0).join(''),fuseIn:S.fuseIn}}
  function join(id,nm,sk,sv){
    if(S.players.size>=16)return false;
    sv=sv&&typeof sv==='object'?sv:{};const ii=(v,lo,hi,d)=>Number.isInteger(v)&&v>=lo&&v<=hi?v:d;
    const p={id,nm:cleanName(nm),sk:cleanSkin(sk),x:L.spawn[0],y:0,z:L.spawn[1],a:Math.PI,an:0,m:ii(sv.m,0,5e6,30),pk:ii(sv.pk,0,3,0),bag:ii(sv.bag,0,2,0),dyn:ii(sv.dyn,0,9,0),ores:[0,0,0,0,0,0],h:-1,mp:null,inv:0,lastHit:0};
    S.players.set(id,p);send(id,{t:'welcome',id,code:S.code,kind:'hub'});send(id,initMsg());invMsg(p);S.dirty=true;return true}
  function dropHeld(p){if(p.h>=0){const it=S.items[p.h];it.h=0;it.x=p.x;it.z=p.z;send(null,{t:'it',i:p.h,h:0,x:r2(p.x),z:r2(p.z)});p.h=-1}}
  function leave(id){const p=S.players.get(id);if(!p)return;dropHeld(p);S.players.delete(id);S.dirty=true}
  function die(p,by){dropHeld(p);p.ores.fill(0);p.mp=null;send(null,{t:'die',id:p.id,x:r2(p.x),z:r2(p.z),by});p.x=L.spawn[0];p.z=L.spawn[1];p.inv=3;p.an=0;send(p.id,{t:'tp',x:r2(p.x),z:r2(p.z)});invMsg(p)}
  function tileMask(m){return m}
  function bfsZone(zm,sx,sy,tx,ty){
    if(sx===tx&&sy===ty)return[];const prev=new Int32Array(HGW*HGH).fill(-1),q=[sy*HGW+sx];prev[sy*HGW+sx]=sy*HGW+sx;const goal=ty*HGW+tx;
    for(let i=0;i<q.length&&prev[goal]<0;i++){const c=q[i],cx=c%HGW,cy=c/HGW|0;
      for(const[ox,oy]of[[1,0],[-1,0],[0,1],[0,-1]]){const nx=cx+ox,ny=cy+oy;if(nx<0||ny<0||nx>=HGW||ny>=HGH)continue;const k=ny*HGW+nx;if(prev[k]>=0||!zm[k]||solidT(nx,ny))continue;prev[k]=c;q.push(k)}}
    if(prev[goal]<0)return null;const out=[];let c=goal;while(c!==sy*HGW+sx){out.push([c%HGW,c/HGW|0]);c=prev[c]}return out.reverse()}
  function monTick(m,dt){
    const def=MONS[m.i],zm=L.zone[def.z];
    m.cd-=dt;if(m.stn>0){m.stn-=dt;m.mv=0;return}
    let best=null,bd=1e9;
    for(const p of S.players.values()){if(p.god||p.inv>0)continue;const k=(p.z/HS|0)*HGW+(p.x/HS|0);if(!zm[k])continue;
      const d=Math.hypot(p.x-m.x,p.z-m.z);let seen=d<3;
      if(!seen&&def.sight>0&&d<def.sight&&los(m.x,m.z,p.x,p.z))seen=true;
      if(!seen&&p.an===2&&d<def.hear)seen=true;
      if(seen&&d<bd){bd=d;best=p}}
    if(best){m.tg=best.id;m.lose=0}
    else if(m.tg){const tp=S.players.get(m.tg);if(!tp||!zm[(tp.z/HS|0)*HGW+(tp.x/HS|0)]||tp.inv>0){m.tg=0}else{m.lose+=dt;if(m.lose>4)m.tg=0}}
    let tx=null,tz=null,sp=def.sp;
    const mtx=m.x/HS|0,mty=m.z/HS|0;
    if(m.tg){const tp=S.players.get(m.tg);sp=def.rs;m.pt-=dt;
      const ttx=tp.x/HS|0,tty=tp.z/HS|0;
      if(mtx===ttx&&mty===tty){tx=tp.x;tz=tp.z;m.path=[]}
      else{if(m.pt<=0||!m.path.length){m.pt=.35;const pa=bfsZone(zm,mtx,mty,ttx,tty);m.path=pa||[]}
        if(m.path.length){const[px,py]=m.path[0],c=hubT(px,py);tx=c[0];tz=c[1];if(Math.hypot(tx-m.x,tz-m.z)<.35)m.path.shift()}}
      const d=Math.hypot(tp.x-m.x,tp.z-m.z);
      if(d<def.cr&&m.cd<=0){m.cd=1.3;send(null,{t:'matk',i:m.i});die(tp,def.n);m.tg=0}}
    else{m.path=[];if(!m.wp||Math.hypot(m.wp[0]-m.x,m.wp[1]-m.z)<.7||(m.pt-=dt)<-9){const ts=L.tiles[def.z],t=ts[Math.random()*ts.length|0];m.wp=hubT(t[0],t[1]);m.pt=0}
      // patrulla: ir al punto por la ruta de la zona
      const wtx=m.wp[0]/HS|0,wty=m.wp[1]/HS|0;
      if(mtx===wtx&&mty===wty){tx=m.wp[0];tz=m.wp[1]}
      else{if(!m.path.length){const pa=bfsZone(zm,mtx,mty,wtx,wty);m.path=pa||[];if(!pa)m.wp=null}
        if(m.path.length){const[px,py]=m.path[0],c=hubT(px,py);tx=c[0];tz=c[1];if(Math.hypot(tx-m.x,tz-m.z)<.35){m.path.shift()}}}}
    if(tx!==null){const dx=tx-m.x,dz=tz-m.z,d=Math.hypot(dx,dz);if(d>.02){const s=Math.min(d,sp*dt);m.x+=dx/d*s;m.z+=dz/d*s;m.a=Math.atan2(dx,dz);m.mv=sp>def.sp+.5?2:1}else m.mv=0}else m.mv=0;
    m.st=m.tg?1:0}
  function explode(b){
    const got=[];
    for(const p of [...S.players.values()]){if(Math.hypot(p.x-b.x,p.z-b.z)<3.4&&!p.god&&!(p.inv>0))die(p,'dinamita')}
    for(const m of S.mons){if(Math.hypot(m.x-b.x,m.z-b.z)<9){m.stn=6;m.tg=0;m.path=[]}}
    const by=S.players.get(b.by);
    L.ores.forEach((o,i)=>{if(!S.ore[i].alive)return;if(Math.hypot(o.x-b.x,o.z-b.z)<5.5){S.ore[i].alive=0;S.ore[i].rt=240;got.push(i);
      if(by&&used(by)<cap(by))by.ores[o.o]++}});
    send(null,{t:'boom',x:r2(b.x),z:r2(b.z),ns:got});if(by)invMsg(by)}
  function msg(id,m){
    const p=S.players.get(id);if(!p||!m||typeof m!=='object')return;const num=v=>typeof v==='number'&&isFinite(v);
    switch(m.t){
      case'st':if(S.ts>0&&id!==S.tsBy)break;if(num(m.x)&&num(m.z)){const nx=clamp(m.x,0,HGW*HS),nz=clamp(m.z,0,HGH*HS);
          if(Math.hypot(nx-p.x,nz-p.z)<9){p.x=nx;p.z=nz}else if(p.tpOk>0){p.x=nx;p.z=nz}
          p.y=0;p.a=num(m.a)?m.a:0;p.an=m.an===1||m.an===2?m.an:0}break;
      case'skin':p.sk=cleanSkin(m.sk);S.dirty=true;break;
      case'door':{const d=L.doors[m.i|0],st=S.doors[m.i|0];if(!d||d.ty!=='m'||!st)break;if(!d.b.some(b=>near(p,b[0],b[1],3.2)))break;
        if(st.o){let blk=false;for(const q of S.players.values())if(near(q,d.cx,d.cz,2))blk=true;for(const mo of S.mons)if(Math.hypot(mo.x-d.cx,mo.z-d.cz)<2.4)blk=true;if(blk){send(id,{t:'sys',m:'La puerta está bloqueada'});break}}
        st.o=st.o?0:1;send(null,{t:'dr',i:d.i,o:st.o});break}
      case'pick':{if(p.h>=0)break;let bi=-1,bd=2.8;S.items.forEach((it,i)=>{if(it.h||it.gone)return;const d=Math.hypot(it.x-p.x,it.z-p.z);if(d<bd){bd=d;bi=i}});
        if(bi>=0){S.items[bi].h=id;p.h=bi;send(null,{t:'it',i:bi,h:id,x:r2(p.x),z:r2(p.z)})}break}
      case'drop':dropHeld(p);break;
      case'ins':{const d=L.doors[5];if(S.doors[5].o||p.h<0||S.items[p.h].k!=='fuse'||!d.b.some(b=>near(p,b[0],b[1],3.2)))break;
        const it=S.items[p.h];it.gone=1;it.h=0;p.h=-1;S.fuseIn++;send(null,{t:'it',i:S.items.indexOf(it),h:0,gone:1});send(null,{t:'fz',n:S.fuseIn});
        if(S.fuseIn>=2){S.doors[5].o=1;send(null,{t:'dr',i:5,o:1});send(null,{t:'sys',m:'⚡ La puerta de la mina se ha abierto'})}break}
      case'card':{const d=L.doors[6];if(S.doors[6].o||p.h<0||S.items[p.h].k!=='card'||!d.b.some(b=>near(p,b[0],b[1],3.2)))break;S.doors[6].o=1;send(null,{t:'dr',i:6,o:1});send(null,{t:'sys',m:'🔓 Acceso a la mina desbloqueado'});break}
      case'vent':{const inV=rm[p.z/HS|0]&&rm[p.z/HS|0][p.x/HS|0]==='vent';
        if(inV&&near(p,L.ventB[0],L.ventB[1],3.2)){p.x=L.ventAexit[0];p.z=L.ventAexit[1];send(id,{t:'tp',x:r2(p.x),z:r2(p.z)})}
        else if(!inV&&near(p,L.ventA[0],L.ventA[1],3)){p.x=L.ventBexit[0];p.z=L.ventBexit[1];send(id,{t:'tp',x:r2(p.x),z:r2(p.z)})}break}
      case'hit':{const n=m.n|0,o=L.ores[n],st=S.ore[n];if(!o||!st||!st.alive||p.inv>1.5&&false)break;if(!near(p,o.x,o.z,3.6))break;
        const od=ORES[o.o],pk=PICKS[p.pk];const now=S.t;
        if(pk.t<od.t){if(now-(p.warn||0)>1.5){p.warn=now;send(id,{t:'sys',m:'⛏️ Necesitas un pico mejor para '+od.n})}break}
        if(used(p)>=cap(p)){if(now-(p.warn||0)>1.5){p.warn=now;send(id,{t:'sys',m:'🎒 Mochila llena: véndelo en la máquina'})}break}
        if(!p.mp||p.mp.n!==n)p.mp={n,pr:0};const dt=clamp(now-(p.lastHit||now-.1),.02,.3);p.lastHit=now;p.mp.pr+=dt*pk.sp;
        if(p.mp.pr>=od.tm){p.mp=null;st.alive=0;st.rt=240;p.ores[o.o]++;send(null,{t:'ore',i:n,v:0});send(id,{t:'mined',o:o.o});invMsg(p)}
        else send(id,{t:'mp',n,p:r2(p.mp.pr/od.tm)});break}
      case'buy':{if(!near(p,L.machine[0],L.machine[1],5))break;const k=String(m.k||'');let ok=false;
        if(k==='dyn'){if(p.dyn<9&&p.m>=DYN_COST){p.m-=DYN_COST;p.dyn++;ok=true}}
        else if(/^pk[1-3]$/.test(k)){const i=+k[2];if(p.pk<i&&p.m>=PICKS[i].cost){p.m-=PICKS[i].cost;p.pk=i;ok=true}}
        else if(/^bag[1-2]$/.test(k)){const i=+k[3];if(p.bag<i&&p.m>=BAGS[i].cost){p.m-=BAGS[i].cost;p.bag=i;ok=true}}
        send(id,{t:'sys',m:ok?'🛒 Comprado':'❌ No puedes comprarlo'});if(ok)send(id,{t:'bought'});invMsg(p);break}
      case'sell':{if(!near(p,L.machine[0],L.machine[1],5))break;let tot=0;p.ores.forEach((n,i)=>{tot+=n*ORES[i].v});p.ores.fill(0);p.m+=tot;send(id,{t:'sys',m:tot?'💰 Vendido por $'+tot:'No tienes minerales'});if(tot)send(id,{t:'sold',v:tot});invMsg(p);break}
      case'dyn':{if(p.dyn<1||S.bombs.length>8||!rm[p.z/HS|0]||!['mine','deep'].includes(rm[p.z/HS|0][p.x/HS|0]))break;p.dyn--;S.bombs.push({x:p.x,z:p.z,t:3,by:id});send(null,{t:'bomb',x:r2(p.x),z:r2(p.z)});invMsg(p);break}
      case'chat':{const s=String(m.m||'').replace(/[\u0000-\u001f]/g,'').slice(0,80).trim();if(s)send(null,{t:'chat',id,nm:p.nm,m:s});break}
      case'sd':if(!p.ow)break;p.sd=m.v?1:0;if(!p.sd)p.wb=0;S.dirty=true;send(null,{t:'sd',id,v:p.sd});break;
      case'wb':if(!p.ow||!p.sd)break;p.wb=m.v?1:0;p.wbT=0;send(null,{t:'wb',id,v:p.wb});break;
      case'ts':if(!p.ow||S.ts>0)break;S.ts=RULES.ts;S.tsBy=id;send(null,{t:'ts',by:id,d:RULES.ts});break;
      case'cmd':{const cc=String(m.c||'').toLowerCase();
        if(cc==='money'||cc==='dyna'){if(!p.ow){send(id,{t:'sys',m:'🔒 Solo el owner puede usar comandos'});break}const n=Math.floor(Number(String(m.a||'').replace(/[^0-9.]/g,'')));
          if(cc==='money'){if(!(n>0)){send(id,{t:'sys',m:'Uso: /money cantidad'});break}p.m=Math.min(1e9,p.m+n);send(id,{t:'sys',m:'💰 +$'+n})}
          else{const k=n>0?n:5;p.dyn=Math.min(99,p.dyn+k);send(id,{t:'sys',m:'🧨 +'+k+' dinamita (tienes '+p.dyn+')'})}
          invMsg(p);break}
        ownerCmd(S,send,P,p,m);p.tpOk=.5;break}}}
  function tick(dt){
    S.t+=dt;
    for(const p of S.players.values()){if(p.inv>0)p.inv-=dt;if(p.tpOk>0)p.tpOk-=dt}
    if(S.ts>0){S.ts-=dt;if(S.ts<=0){S.ts=0;S.tsBy=0;send(null,{t:'ts',by:0,d:0})}}
    else{for(const m of S.mons)monTick(m,dt)}
    for(const p of S.players.values()){if(!p.wb||!p.ow)continue;p.wbT-=dt;if(p.wbT>0)continue;p.wbT=.22;
      for(const m of S.mons){const dx=m.x-p.x,dz=m.z-p.z,d=Math.hypot(dx,dz);if(d<=4.4&&(d<.8||Math.abs(angd(p.a,Math.atan2(dx,dz)))<.9))m.stn=1.3}}
    for(let i=S.bombs.length-1;i>=0;i--){const b=S.bombs[i];b.t-=dt;if(b.t<=0){S.bombs.splice(i,1);explode(b)}}
    S.ore.forEach((o,i)=>{if(!o.alive){o.rt-=dt;if(o.rt<=0){o.alive=1;send(null,{t:'ore',i,v:1})}}});
    if(S.dirty){S.dirty=false;send(null,info())}
    S.acc+=dt;if(S.acc>=1/15){S.acc=0;if(S.players.size)send(null,{t:'s',ts:r2(S.ts),ps:P().map(p=>[p.id,r2(p.x),0,r2(p.z),r2(p.a),p.an,1,p.h]),mn:S.mons.map(m=>[r2(m.x),r2(m.z),r2(m.a),m.st?m.mv||1:0,m.stn>0?1:0])})}}
  function setOwner(id){const p=S.players.get(id);if(!p)return;p.ow=1;S.dirty=true;send(id,{t:'owner',v:1});send(id,{t:'sys',m:OWNER_HELP})}
  const exp=id=>{const p=S.players.get(id);return p?{m:p.m,pk:p.pk,bag:p.bag,dyn:p.dyn}:null};
  return{join,leave,msg,tick,S,setOwner,exp,size:()=>S.players.size}
}
function createRoom(code,send){return String(code)[0]==='R'?createRound(code,send):createHub(code,send)}

const PORT=process.env.PORT||3000;
let html='';try{html=fs.readFileSync(path.join(__dirname,'index.html'),'utf8').replace('<!--SERVER-->','<script>window.MONO_SERVER=1</script>')}catch(e){html='<h1>Falta index.html</h1>'}
const srv=http.createServer((q,r)=>{
  if(q.url.startsWith('/healthz')){r.writeHead(200);return r.end('ok')}
  r.writeHead(200,{'content-type':'text/html; charset=utf-8','cache-control':'no-cache'});r.end(html)});
const wss=new WebSocketServer({server:srv,path:'/ws',maxPayload:8192});
const rooms=new Map();let nid=1,rn=0;
const disp=c=>c[0]==='H'?c.slice(1):c;
function getRoom(code){let R=rooms.get(code);if(R)return R;
  R={code,kind:code[0]==='R'?'round':'hub',socks:new Map()};
  R.sim=createRoom(code,(to,m)=>{const s=JSON.stringify(m);if(to==null){for(const w of R.socks.values())if(w.readyState===1)w.send(s)}else{const w=R.socks.get(to);if(w&&w.readyState===1)w.send(s)}});
  rooms.set(code,R);return R}
const rnd4=()=>Array.from({length:4},()=>'ABCDEFGHJKLMNPQRSTUVWXYZ23456789'[Math.random()*32|0]).join('');
function bestHub(){let best=null;for(const R of rooms.values())if(R.kind==='hub'&&R.sim.size()<16&&(!best||R.sim.size()>best.sim.size()))best=R;
  return best?best.code:'H'+rnd4()}
function bestRound(map){let best=null;for(const R of rooms.values())if(R.kind==='round'&&R.sim.S.map===map&&R.sim.S.ph==='lobby'&&R.sim.size()<RULES.maxP&&(!best||R.sim.size()>best.sim.size()))best=R;
  return best?best.code:'R'+map+'-'+(++rn)}
function leaveRoom(ws){const R=ws.room;if(!R)return;
  if(R.kind==='hub'){const e=R.sim.exp(ws.id);if(e)ws.sv=e;ws.hub=R.code}
  R.sim.leave(ws.id);R.socks.delete(ws.id);ws.room=null;if(!R.socks.size)rooms.delete(R.code)}
function joinRoom(ws,code){
  const R=getRoom(code);R.socks.set(ws.id,ws);
  if(!R.sim.join(ws.id,ws.nm,ws.sk,R.kind==='hub'?ws.sv:undefined)){R.socks.delete(ws.id);if(!R.socks.size)rooms.delete(code);ws.send(JSON.stringify({t:'err',m:'La sala está llena'}));return false}
  ws.room=R;if(ws.owner)R.sim.setOwner(ws.id);return true}
wss.on('connection',ws=>{
  ws.id=nid++;ws.isAlive=true;ws.on('pong',()=>ws.isAlive=true);ws.room=null;
  ws.on('message',(d,isBin)=>{
    if(isBin){if(!ws.room||d.length<16||d.length>4000)return;const now=Date.now();ws.vt=(ws.vt||0);if(now-ws.vw>1000||!ws.vw){ws.vw=now;ws.vt=0}if(++ws.vt>60)return;
      const out=Buffer.allocUnsafe(d.length+2);out.writeUInt16LE(ws.id&65535,0);d.copy(out,2);for(const [id,w] of ws.room.socks)if(id!==ws.id&&w.readyState===1)w.send(out,{binary:true});return}
    let m;try{m=JSON.parse(d)}catch(e){return}if(!m||typeof m!=='object')return;
    if(!ws.room){if(m.t!=='join')return;
      ws.nm=m.nm;ws.sk=m.sk;ws.sv=m.sv;let code=String(m.code||'').toUpperCase().replace(/[^A-Z0-9]/g,'').slice(0,10);
      code=code.length>=2?'H'+code:bestHub();joinRoom(ws,code);return}
    if(m.t==='auth'){ws.authN=(ws.authN||0)+1;
      if(!OWNER_KEY){ws.send(JSON.stringify({t:'sys',m:'❌ El servidor no tiene OWNER_KEY configurada'}));return}
      if(ws.authN>6||typeof m.key!=='string')return;let ok=false;
      try{ok=crypto.timingSafeEqual(sha(m.key),sha(OWNER_KEY))}catch(e){}
      if(ok){ws.owner=true;ws.room.sim.setOwner(ws.id)}else ws.send(JSON.stringify({t:'sys',m:'❌ Clave incorrecta'}));return}
    if(m.t==='go'&&ws.room.kind==='hub'){const mp=m.m|0;if(mp<0||mp>=MAPS.length)return;const now=Date.now();if(now-(ws.goT||0)<2000)return;ws.goT=now;
      const code=bestRound(mp);const hub=ws.room.code;leaveRoom(ws);ws.hub=hub;joinRoom(ws,code);return}
    if(m.t==='back'&&ws.room.kind==='round'){const hub=ws.hub&&rooms.has(ws.hub)?ws.hub:bestHub();leaveRoom(ws);joinRoom(ws,hub);return}
    if(m.t==='skin'){ws.sk=m.sk}
    ws.room.sim.msg(ws.id,m)});
  ws.on('close',()=>leaveRoom(ws))});
setInterval(()=>{for(const R of rooms.values())R.sim.tick(1/15)},1000/15);
setInterval(()=>{for(const w of wss.clients){if(!w.isAlive){w.terminate();continue}w.isAlive=false;try{w.ping()}catch(e){}}},25000);
srv.listen(PORT,()=>console.log('MONO en puerto '+PORT));
