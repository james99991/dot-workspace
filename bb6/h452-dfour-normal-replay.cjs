"use strict";
// Finite replay checks for the ordinary and rollover D4-to-D2 arcs. This is
// independent of the closed first-arc proof and is not a blank proof.
const assert=require("node:assert/strict");
const {step}=require("./h452-frontier-big.cjs"),{skip}=require("./h452-fast-counted.cjs");
const W=x=>["W",x],Z=x=>["Z",x],O=x=>["O",x];
const is=(x,t,w)=>x?.[0]===t&&(w==null||x[1]===w);
const pack=(state,ws,rs)=>({q:state,l:[O(3n),W(ws[0]),...ws.slice(1).flatMap(w=>[Z(2n),W(w)]),O(2n)],
 r:[W(rs[0]),...rs.slice(1).flatMap(w=>[O(2n),W(w)])]});
function next(s,lim){
 let i=0n,iter=0;
 while(i<lim&&iter++<2000000){
  if(i && s.q===4&&is(s.l[0],"O",3n)&&is(s.l[1],"W")&&s.l[1][1]>=3n&&s.l[1][1]%2n&&is(s.l[2],"Z",2n)&&is(s.l[3],"W"))return {i,s,state:"donor"};
  const j=skip(s,lim-i);
  if(j&&j.ms<=lim-i){s=j;i+=j.ms;continue;}
  const t=step(s);if(!t)return {i,s,state:"stop"};s=t;i++;
 }
 return {i,s,state:"bound"};
}
function widths(N,h){
 return [(1039n*N/8n-775823n)/3n,...Array.from({length:h-2},(_,j)=>5n*N/(2n*4n**BigInt(j+2))),0n];
}
let passes=0, below=0, tight=0;
for(const h of [6,8,9,12,16,24])for(const offset of [0n,2n,128n,1048576n]){
 const N=4n**BigInt(h+1), debit=widths(N,h), H=(2303n*N)/8n+4824759n;
 const ws=debit.map((w,j)=>j===h-1?2n:w+2n+2n*offset*BigInt(j+1));
 const s=pack(4,ws,[2n,2n*N-26n,98n,16n*N-30n,130n]);
 const t=29538n*N+60n*BigInt(h)+137246492n, out=next(s,t+1n);
 assert.equal(out.state,"donor");assert.equal(out.i,t);
 const g=pack(4,[2303n*N/2n+4824759n,...ws.map((w,j)=>w-debit[j])],[2n,4n*N,10n]);
 assert.deepEqual([out.s.q,out.s.l,out.s.r],[g.q,g.l,g.r]);
 passes++;if(ws[0]<H-N/4n+2n)below++;if(!offset)tight++;
}
let rollover=0;
for(const h of [6,8,12,16]){
 const N=4n**BigInt(h+1), debit=widths(N,h), t=29538n*N+60n*BigInt(h)+137246492n;
 const ws=debit.map((d,j)=>j===0?d:d+2n);
 const out=next(pack(4,ws,[2n,2n*N-26n,98n,16n*N-30n,130n]),t+10000000n);
 assert.equal(out.state,"donor");
 assert.notEqual(out.s.r[2]?.[1],4n*N);
 rollover++;
}
console.log("H452: checked "+passes+" ordinary D4 packets ("+below+" below the old-head line, "+tight+" tight), and "+rollover+" rollover controls");
let shallowRollovers=0;
for(const h of [7,9,10,12,15,17])for(const extra of [0n,6n,38n]){
 const N=4n**BigInt(h+1), debit=widths(N,h);
 const ws=debit.map((v,j)=>j===h-1?2n:j===h-2?12n:v+2n+extra);
 const base=pack(4,ws,[2n,2n*N-26n,98n,16n*N-30n,130n]);
 const t=2160n*N+30n*BigInt(h)+299713n, out=next(base,t+1n);
 assert.equal(out.state,"donor"); assert.equal(out.i,t);
 const inherited=ws.slice(0,-2).map((w,j)=>w-15n*N/(64n*4n**BigInt(j))+(j===0?3n:0n));
 const exact=pack(4,[12n*N+15465n,9n*N-3864n,49n*N/4n-318n,17n*N/16n-24n,...inherited,2n],[2n,64n*N,10n]);
 assert.deepEqual([out.s.q,out.s.l,out.s.r],[exact.q,exact.l,exact.r]);
 shallowRollovers++;
}
console.log("H452: checked "+shallowRollovers+" W12 rollover packets, including exact times and inherited widths");
let splitCases=0;
for(const depth of [2,3,5,8,14]){
 const P=4n**BigInt(depth), slack=Array.from({length:depth+3},(_,j)=>BigInt(2*j+1));
 const q=slack.slice(0,-1).map((w,j)=>72n*4n**BigInt(slack.length-2-j)+2n*w+2n).reverse();
 const r=[["Z",1n],W(2n*slack.at(-1)+21n),
   ...[...q,5504n*P-24n,54784n*P-318n,55296n*P-3864n,40960n*P+15466n].flatMap(w=>[O(2n),W(w)])];
 const s={q:5,l:[O(3n),W(1n),O(2n),W(1n),Z(1n),O(1n)],r};
 const t=6635520n*P+19n*BigInt(depth)+443n, out=next(s,t+1n);
 assert.equal(out.state,"donor"); assert.equal(out.i,t);
 const exact=pack(4,[49152n*P+15465n,36864n*P-3864n,50176n*P-318n,4352n*P-24n,
   ...slack.map(w=>2n*w+2n),2n],[2n,262144n*P,10n]);
 assert.deepEqual([out.s.q,out.s.l,out.s.r],[exact.q,exact.l,exact.r]);splitCases++;
}
console.log("H452: checked "+splitCases+" exact post-split rollover rejoin packets");
function reach(s,lim){
 let i=0n,k=0n;
 while(i<lim){
  const u=skip(s,lim-i);
  if(u&&u.ms<=lim-i){s=u;i+=u.ms;k+=u.k;continue;}
  s=step(s);assert(s);k+=s.k;i++;
 }
 return {s,k};
}
function bPack(ws){return {q:1,l:[W(ws[0]),...ws.slice(1).flatMap(w=>[Z(2n),W(w)]),O(2n)],r:[O(1n)]};}
for(const h of [6,7,10,14,24]){
 const N=4n**BigInt(h+1), debit=Array.from({length:h},(_,j)=>j===h-1?0n:N/(4n*4n**BigInt(j+1)));
 const ws=debit.map((d,j)=>j===h-1?2n:d+(j===0?1n:2n)+4n*BigInt(j%3));
 const in0=pack(4,ws,[2n,2n*N-26n,98n,16n*N-30n,130n]);
 const t=72n*N+6n*BigInt(h)+20908n, out=reach(in0,t).s;
 const expected=bPack([4n*N+1290n,15n*N-320n,7n*N/4n-24n,
   ...ws.map((w,j)=>w-debit[j]+(j===0?3n:0n))]);
 assert.deepEqual([out.q,out.l,out.r],[expected.q,expected.l,expected.r]);
}
const tm="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
function physical(s){
 const bits=L=>L.map(([k,a])=>({O:"1",Z:"0",W:"011"})[k].repeat(Number(a))).join("");
 const T=new Set(),sep=+(s.q<=1);
 [...bits(s.l)].forEach((v,j)=>{if(v==="1")T.add(-j-sep)});
 [...bits(s.r)].forEach((v,j)=>{if(v==="1")T.add(j+1-sep)});
 return T;
}
function literal(s,count){
 const T=physical(s);let q=s.q,h=0;
 for(let j=0;j<count;j++){
  const op=tm[2*q+Number(T.has(h))];assert.notEqual(op,"---");
  if(op[0]==="1")T.add(h);else T.delete(h);
  h+=op[1]==="R"?1:-1; q=op[2].charCodeAt(0)-65;
 }
 return [q,[...T].map(v=>v-h).sort((a,b)=>a-b)];
}
let tailSamples=0;
for(const xs of [[],[3n],[3n,15n],[1n,7n,11n,31n]])for(const V of [2n,6n,20n]){
 const P=16n,Q=10n,a=7n;
 const s={q:0,l:[O(1n),Z(1n),W(2n),O(2n),W(1n),Z(1n),W(P),O(2n),W(1n),Z(1n),W(Q),O(2n),W(1n),
   ...[a,...xs].flatMap(w=>[Z(1n),W(w),Z(1n),W(1n)]),Z(1n),O(1n)],
   r:[W(6n),O(2n),W(V)]};
 // Between relayed words the preceding Z,W1 is shared, so the
 // above concatenation is the exact wordRelayLeft package.
 const out=reach(s,767n+18n*BigInt(xs.length));
 const want=bPack([V+40n,P-2n,Q,a+1n,...xs.map(w=>w+1n),2n]);
 assert.deepEqual([out.s.q,out.s.l,out.s.r],[want.q,want.l,want.r]);
 assert.deepEqual(literal(s,Number(out.k)),[want.q,[...physical(want)].sort((a,b)=>a-b)]);
 tailSamples++;
}
console.log("H452: checked five first D4 sweeps and "+tailSamples+" literal recharge suffixes");
const saved=require("./H452Checkpoint-300045207604.json");
const seed={q:saved.s.q,l:saved.s.l.map(([k,a])=>[k,BigInt(a)]),r:saved.s.r.map(([k,a])=>[k,BigInt(a)])};
const N=4194304n,h=10n;
const splitAt=540n*N+11n*h+299365n, endAt=2160n*N+30n*h+299713n;
const split=reach(seed,splitAt), end=reach(split.s,endAt-splitAt);
assert.equal(BigInt(saved.i)+splitAt,302310431239n);
assert.equal(BigInt(saved.i)+endAt,309105204257n);
assert.equal(BigInt(saved.k)+split.k,567621652239660594827n);
assert.equal(BigInt(saved.k)+split.k+end.k,568145599757610101652n);
assert.deepEqual(split.s.l,[O(3n),W(1n),O(2n),W(1n),Z(1n),O(1n)]);
assert.equal(split.s.q,5);
const inherited=seed.l.filter(x=>x[0]==="W").slice(0,-2).map((w,j)=>w[1]-15n*N/(64n*4n**BigInt(j))+(j===0?3n:0n));
const goal=pack(4,[12n*N+15465n,9n*N-3864n,49n*N/4n-318n,17n*N/16n-24n,...inherited,2n],[2n,64n*N,10n]);
assert.deepEqual([end.s.q,end.s.l,end.s.r],[goal.q,goal.l,goal.r]);
console.log("H452: replayed both weighted W12 boundaries from the saved trajectory checkpoint");
for(const h of [6,7,10,14,24]){
 const N=4n**BigInt(h+1), debit=Array.from({length:h},(_,j)=>j===h-1?0n:N/(2n*4n**BigInt(j+1)));
 const ws=debit.map((d,j)=>j===h-1?2n:d+(j===0?1n:2n)+4n*BigInt(j%3));
 const in0=pack(4,ws,[2n,2n*N-26n,98n,16n*N-30n,130n]);
 const t=360n*N+12n*BigInt(h)+20980n, out=reach(in0,t).s;
 const expected=bPack([16n*N+2n,1290n,14n*N-320n,3n*N/2n-24n,
   ...ws.map((w,j)=>w-debit[j]+(j===0?3n:0n))]);
 assert.deepEqual([out.q,out.l,out.r],[expected.q,expected.l,expected.r]);
}
console.log("H452: checked both initial D4 sweeps with tight two-pass budgets");
for(const h of [6,7,8,10,14,24]){
 const N=4n**BigInt(h+1);
 // The theorem's f=22 supplies the larger reserve needed by
 // the independent affine stencils in the third ordinary sweep.
 const ps=Array.from({length:h-1},(_,j)=>4n**BigInt(h-j-2));
 const ws=ps.map((v,j)=>48n*v+2n*BigInt(j)+(j===0?1n:2n)).concat(2n);
 const base=pack(4,ws,[2n,2n*N-26n,98n,16n*N-30n,130n]);
 const t3=648n*N+18n*BigInt(h)+299404n,t4=1800n*N+24n*BigInt(h)+299482n;
 const a=reach(base,t3).s, b=reach(a,t4-t3).s;
 const debt=(w,j,k)=>w-(j===h-1?0n:BigInt(4*k)*ps[j])+(j===0?3n:0n);
 const A=bPack([16n*N+15466n,12n*N-3864n,13n*N-318n,5n*N/4n-24n,
   ...ws.map((w,j)=>debt(w,j,3))]);
 const B=bPack([64n*N+2n,15466n,8n*N-3864n,12n*N-318n,N-24n,
   ...ws.map((w,j)=>debt(w,j,4))]);
 assert.deepEqual([a.q,a.l,a.r],[A.q,A.l,A.r]);
 assert.deepEqual([b.q,b.l,b.r],[B.q,B.l,B.r]);
}
console.log("H452: checked exact third and fourth ordinary resets at six geometries");
let normW12=0;
for(const h of [8,9,10,12,16,24])for(const extra of [0n,17n,1031n]){
 const N=4n**BigInt(h+1);
 const slack=Array.from({length:h-2},(_,j)=>extra*BigInt(j+1));
 const ws=slack.map((s,j)=>60n*4n**BigInt(h-j-3)+2n*s+(j===0?-1n:2n)).concat(12n,2n);
 const start=pack(4,ws,[2n,2n*N-26n,98n,16n*N-30n,130n]);
 const ta=360n*N+12n*BigInt(h)+20980n, tb=540n*N+11n*BigInt(h)+299365n;
 const end=2160n*N+30n*BigInt(h)+299713n;
 const a=reach(start,ta).s;
 const A=bPack([16n*N+2n,1290n,14n*N-320n,3n*N/2n-24n,
   ...slack.map((s,j)=>28n*4n**BigInt(h-j-3)+2n*s+2n),4n,2n]);
 assert.deepEqual([a.q,a.l,a.r],[A.q,A.l,A.r]);
 const f=reach(a,tb-ta).s;
 const F={q:5,l:[O(3n),W(1n),O(2n),W(1n),Z(1n),O(1n)],
   r:[Z(1n),W(2n*slack.at(-1)+21n),
     ...[...slack.slice(0,-1).reverse().map((s,j)=>72n*4n**BigInt(j)+2n*s+2n),
       43n*N/32n-24n,107n*N/8n-318n,27n*N/2n-3864n,10n*N+15466n].flatMap(w=>[O(2n),W(w)])]};
 assert.deepEqual([f.q,f.l,f.r],[F.q,F.l,F.r]);
 const b=reach(f,end-tb).s;
 const B=pack(4,[12n*N+15465n,9n*N-3864n,49n*N/4n-318n,17n*N/16n-24n,
   ...slack.map(s=>2n*s+2n),2n],[2n,64n*N,10n]);
 assert.deepEqual([b.q,b.l,b.r],[B.q,B.l,B.r]);normW12++;
}
console.log("H452: checked "+normW12+" exact W12 starts, second resets, F splits and D2 returns");
const authSlack=[605114205n,4696262814n,212145346n,4252544n,107315n,96556n,3641n,6121n];
const reconstructed=pack(4,authSlack.map((s,j)=>60n*4n**BigInt(7-j)+2n*s+(j===0?-1n:2n)).concat(12n,2n),
  [2n,2n*N-26n,98n,16n*N-30n,130n]);
assert.deepEqual([seed.q,seed.l,seed.r],[reconstructed.q,reconstructed.l,reconstructed.r]);
console.log("H452: the saved D4 checkpoint satisfies the complete W12 theorem's exact input shape");
for(const h of [7,8,10,14,24]){
 const N=4n**BigInt(h+1);
 const ps=Array.from({length:h-1},(_,j)=>4n**BigInt(h-j-2));
 const ws=ps.map((v,j)=>56n*v+2n*BigInt(j)+(j===0?1n:2n)).concat(2n);
 const base=pack(4,ws,[2n,2n*N-26n,98n,16n*N-30n,130n]);
 const t=2952n*N+30n*BigInt(h)+3639928n, out=reach(base,t).s;
 const B=bPack([64n*N+185578n,48n*N-46392n,4n*N-3862n,11n*N-318n,3n*N/4n-24n,
   ...ws.map((w,j)=>w-(j===h-1?0n:20n*ps[j])+(j===0?3n:0n))]);
 assert.deepEqual([out.q,out.l,out.r],[B.q,B.l,B.r]);
}
console.log("H452: checked exact fifth ordinary resets at five geometries");
for(const N of [16384n,65536n,1048576n,67108864n]){
 const p=9n,b=7n,a=12n,xs=[13n,59n,119n];
 const J=(122n*N-767210n)/6n,u=p+J+4n;
 const source={q:5,l:[O(1n),W(4n),Z(1n),W(2n*u+2n*(N-8700n)+1n),Z(1n),W(2n*b+128n),O(2n),W(1n),
  ...[a,...xs].flatMap(a=>[Z(1n),W(2n*a+1n),Z(1n),W(1n)]),Z(1n),O(1n)],
  r:[Z(1n),O(1n),W(8n*N-43810n),O(2n),W(24n*N-208776n),O(2n),W(224n*N-1577150n),O(2n),W(256n*N+11133340n)]};
 const t=7344n*N-58316033n,F=reach(source,t).s;
 assert.deepEqual(F.r,[W(122n*N-767204n),O(2n),W(664n*N+7893560n)]);
 assert.equal(F.q,0);
 const end=reach(F,8784n*N-55239120n+767n+18n*BigInt(xs.length)).s;
 const expected=bPack([1152n*N+4824760n,2n*p+4n,2n*b+126n,2n*a+2n,...xs.map(x=>2n*x+2n),2n]);
 assert.deepEqual([end.q,end.l,end.r],[expected.q,expected.l,expected.r]);
}
console.log("H452: checked the entire affine recharge suffix at four scales");
// Fixed final tall corridor plus the W10 detour and arbitrary odd tail.
function relayFeed(ws){return [O(1n),Z(1n),O(1n),W(ws[0]),...ws.slice(1).flatMap(w=>[O(2n),W(w)])];}
function oddTail(xs){return [...xs.flatMap(x=>[Z(1n),W(1n),Z(1n),W(2n*x+3n)]),Z(1n),W(1n),Z(1n),O(1n)];}
for(const v of [[0n,0n,0n,0n,0n,0n,0n,0n],[1n,2n,3n,4n,5n,6n,7n,8n],[9011n,730n,240n,50n,97n,1371n,127n,851n]])for(const len of [0,1,7]){
 const [p,q,a,b,c,d,e,f]=v,xs=Array.from({length:len},(_,j)=>BigInt(3*j));
 const src={q:1,l:[O(3n),W(2n*c+134n),O(2n),W(2n*d+130n),O(2n),W(2n*e+64n),O(2n),W(2n*f+75n),...oddTail(xs)],
   r:relayFeed([2n*b+526n,2n*a+2104n,234n,2n*p+4992n,251114n,2n*q+2n])};
 const thin=reach(src,258038n).s;
 const expected={q:1,l:[O(3n),W(2n*a+2048n),O(2n),W(2n*b+512n),O(2n),W(1n),Z(1n),W(2n*c+129n),Z(1n),W(1n),Z(1n),W(2n*d+128n),O(2n),W(2n*e+64n),O(2n),W(2n*f+75n),...oddTail(xs)],
   r:relayFeed([10n,2n*p+4096n,247530n,2n*q+14338n])};
 assert.deepEqual([thin.q,thin.l,thin.r],[expected.q,expected.l,expected.r]);
 const end=reach(thin,1122689n+18n*BigInt(len)).s;
 const goal=bPack([2n*q+76706n,231938n,2n*p+198n,2n*a+1082n,2n*b+270n,2n*c+70n,2n*d+114n,2n*e+60n,2n*f+74n,...xs.map(x=>2n*x+4n),2n]);
 assert.deepEqual([end.q,end.l,end.r],[goal.q,goal.l,goal.r]);
}
console.log("H452: checked the last two tall stages, W10, and reset six on nine independent packets");
function rightSweep(ws,charge){
 return ws.map((w,j)=>w+(j===ws.length-1?1n:-1n)*charge*4n**BigInt(j));
}
function checkClock(ws,charge){
 assert(ws.length>0);
 ws.forEach((v,j)=>{assert.equal(v%2n,1n);if(j+1<ws.length)assert(v>=charge*4n**BigInt(j)+1n);});
}
let pass6cases=0;
for(const h of [7,8,10,14,30])for(const offset of [0n,6n,403n]){
 const N=4n**BigInt(h+1), depth=h-5, P=4n**BigInt(depth);
 const inherited=Array.from({length:h-1},(_,j)=>36n*4n**BigInt(h-j-2)+2n*offset*BigInt(j+1)+(j===0?4n:2n));
 const leads=[64n*N+185578n,48n*N-46392n,4n*N-3862n,11n*N-318n,3n*N/4n-24n];
 const packet=[...leads,...inherited,2n];
 const [a,p,q,...peel]=packet.slice(0,-1).map(w=>(w-4n)/2n);
 assert.equal(4n**BigInt(peel.length),N);
 const input=[2n*a+1n,9n], side=[p,q,...peel];
 const charge46=48n*N-2n;
 for(let j=0;j<peel.length;j++)assert(2n*side[j]>=48n*4n**BigInt(peel.length-j-1)-2n);
 assert(2n*side.at(-2)>=14n&&side.at(-1)>=1n);
 checkClock(input,charge46);
 const v=side.slice(0,-2).reverse().map((w,j)=>2n*w+1n-(48n*4n**BigInt(j)-2n));
 const source=[...v,...rightSweep(input,charge46)], U=source.slice(0,depth), V=source.slice(depth);
 U.forEach((w,j)=>{assert.equal(w%2n,1n);assert(w>=88n*4n**BigInt(j)+1n);});
 assert.equal(V.length,8);
 const charge=16n*(P-1n);
 checkClock(V,charge);
 const late=rightSweep(V,charge);
 assert.equal(late[4],233n);assert.equal(late[6],251113n);
 const start=bPack(packet);
 const finish=4608n*N+6n*BigInt(h)-3337842n;
 const tailStart=finish-(1380727n+18n*BigInt(depth));
 const earlyTime=3456n*N-BigInt(h)+44n;
 assert.equal(tailStart,earlyTime+4718592n*(P-1n)-11n*BigInt(depth)+14n);
 const early=reach(start,earlyTime).s;
 const p0=(2n*side.at(-2)+1n-10n-5n)/2n,q0=2n*side.at(-1)-2n;
 assert(p0>=36n);
 const earlyShape={q:1,l:[O(3n),W(2n*p0+6n),O(2n),W(q0+3n),...oddTail([])],r:relayFeed(source.map(w=>w+1n))};
 assert.deepEqual([early.q,early.l,early.r],[earlyShape.q,earlyShape.l,earlyShape.r]);
 let head=p0,qleft=q0,T=[],prefix=U;
 while(prefix.length){
  const c=prefix[0];
  T=[(qleft-2n)/2n,...T];
  qleft=2n*head;head=(c-17n)/2n;
  prefix=prefix.slice(1).map((w,j)=>w-48n*4n**BigInt(j));
 }
 const pre={q:1,l:[O(3n),W(late[1]+1n),O(2n),W(late[0]+1n),O(2n),W(2n*head+6n),O(2n),W(qleft+3n),...oddTail(T)],r:relayFeed(late.slice(2).map(w=>w+1n))};
 const got=reach(early,tailStart-earlyTime).s;
 assert.deepEqual([got.q,got.l,got.r],[pre.q,pre.l,pre.r]);
 const end=reach(got,finish-tailStart).s;
 const expected=bPack([256n*N-185438n,231938n,32n*N-34802n,10n*N-316n,N/2n-24n,
   ...inherited.map((w,j)=>w-4n*4n**BigInt(h-j-2)),2n]);
 assert.deepEqual([end.q,end.l,end.r],[expected.q,expected.l,expected.r]);
 pass6cases++;
}
console.log("H452: checked all sixth-sweep algebraic guards, three interior boundaries and the exact reset on "+pass6cases+" geometric inputs");
let f5checks=0,w8checks=0;
for(const N of [16384n,65536n,1048576n,67108864n]){
 const p=9n,b=7n,a=12n,xs=[13n,59n,119n];
 const J=(122n*N-767210n)/6n,u=p+J+4n+N-8700n;
 const tail=[Z(1n),W(2n*a+1n),...oddTail(xs.map(x=>x-1n))];
 const src={q:5,l:[O(1n),W(4n),Z(1n),W(2n*u+14535n),Z(1n),W(2n*b+128n),O(2n),W(1n),...tail],
  r:[Z(1n),O(1n),W(8n*N-208n),O(2n),W(24n*N-34368n),O(2n),W(224n*N-879520n),O(2n),W(2790154n),O(2n),W(256n*N-27646n)]};
 const pre={q:1,l:[O(3n),W(2n*b+130n),O(2n),W(2n*a+3n),...oddTail(xs.map(x=>x-1n))],
   r:relayFeed([2n*u+14544n,40n,8n*N-60n,24n*N-33776n,224n*N-877152n,2799626n,256n*N-65534n])};
 const detour=reach(pre,681967n).s;
 assert.deepEqual([detour.q,detour.l,detour.r],[src.q,src.l,src.r]);w8checks++;
 const mid=reach(src,200897749n).s;
 assert.deepEqual(mid.l,[O(1n),W(4n),Z(1n),W(2n*u+1n),Z(1n),W(2n*b+128n),O(2n),W(1n),...tail]);
 assert.deepEqual(mid.r,[Z(1n),O(1n),W(8n*N-43810n),O(2n),W(24n*N-208776n),O(2n),W(224n*N-1577150n),O(2n),W(256n*N+11133340n)]);
 const end=reach(mid,16128n*N+18n*BigInt(xs.length)-113554386n).s;
 const expected=bPack([1152n*N+4824760n,2n*p+4n,2n*b+126n,2n*a+2n,...xs.map(x=>2n*x+2n),2n]);
 assert.deepEqual([end.q,end.l,end.r],[expected.q,expected.l,expected.r]);f5checks++;
}
console.log("H452: checked the W8-to-F5 connector on "+w8checks+" packet scales and the full F5 recharge on "+f5checks);
let prefix6=0;
for(const h of [7,8,11,15,28]){
 const N=4n**BigInt(h+1);
 const ws=Array.from({length:h-1},(_,j)=>56n*4n**BigInt(h-j-2)+2n*BigInt(j%5)+(j===0?1n:2n)).concat(2n);
 const start=pack(4,ws,[2n,2n*N-26n,98n,16n*N-30n,130n]);
 const t=7560n*N+36n*BigInt(h)+302086n,out=reach(start,t).s;
 const expected=bPack([256n*N-185438n,231938n,32n*N-34802n,10n*N-316n,N/2n-24n,
   ...ws.slice(0,-1).map((w,j)=>w-24n*4n**BigInt(h-j-2)+(j===0?3n:0n)),2n]);
 assert.deepEqual([out.q,out.l,out.r],[expected.q,expected.l,expected.r]);prefix6++;
}
console.log("H452: checked all first six ordinary sweeps jointly at "+prefix6+" scales");
let seventhGuard=0;
for(const h of [6,8,10,14,24])for(const offset of [2n,101n]){
 const N=4n**BigInt(h+1),k=h-4,P=4n**BigInt(k);
 const ws=[(1039n*N/8n-775823n)/3n+2n*offset,
    ...Array.from({length:h-2},(_,j)=>5n*N/(2n*4n**BigInt(j+2))+2n*offset),2n];
 const packet=[64n*N+2783242n,240n*N-881248n,28n*N-34800n,9n*N-316n,N/4n-24n,
    ...ws.map((w,j)=>w-(j===h-1?0n:7n*N/(4n*4n**BigInt(j+1)))+(j===0?3n:0n))];
 const [a,p,q,...peel]=packet.slice(0,-1).map(w=>(w-4n)/2n),side=[p,q,...peel];
 const seed0=[2n*a+1n,9n],v=side.slice(0,-2).reverse().map((w,j)=>2n*w+1n-(48n*4n**BigInt(j)-2n));
 checkClock(seed0,48n*N-2n);
 for(let j=0;j<peel.length;j++)assert(2n*side[j]>=48n*4n**BigInt(peel.length-j-1)-2n);
 const src=[...v,...rightSweep(seed0,48n*N-2n)], U=src.slice(0,k), V=src.slice(k);
 assert.equal(V.length,7);
 U.forEach((v,j)=>{assert.equal(v%2n,1n);assert(v>=16n*4n**BigInt(j)+1n);});
 const charge=16n*(P-1n);
 checkClock(V,charge);
 let head=(2n*side.at(-2)+1n-10n-5n)/2n,qleft=2n*side.at(-1)-2n,T=[],prefix=U;
 while(prefix.length){
  const c=prefix[0];T=[(qleft-2n)/2n,...T];qleft=2n*head;head=(c-17n)/2n;
  prefix=prefix.slice(1).map((w,j)=>w-48n*4n**BigInt(j));
 }
 const late=rightSweep(V,charge);
 assert.deepEqual(late.slice(1),[39n,8n*N-61n,24n*N-33777n,224n*N-877153n,2799625n,256n*N-65535n]);
 const pt=(late[0]-39n)/2n-7252n-(122n*N-767210n)/6n-4n-(N-8700n), b0=head-62n,a0=(qleft-2n)/2n;
 assert(pt>=0n&&b0>=0n&&a0>=0n);
 const provePacket={q:1,l:[O(3n),W(2n*head+6n),O(2n),W(qleft+3n),...oddTail(T)],r:relayFeed(late.map(w=>w+1n))};
 const times=(3456n*N-BigInt(h)+44n)+(72n*4n**7n*(P-1n)-11n*BigInt(k));
 const got=reach(bPack(packet),times).s;
 assert.deepEqual([got.q,got.l,got.r],[provePacket.q,provePacket.l,provePacket.r]);
 const end=reach(got,16128n*N+18n*BigInt(k)+88025330n).s;
 const expected=bPack([1152n*N+4824760n,2n*pt+4n,2n*b0+126n,2n*a0+4n,...T.map(x=>2n*x+4n),2n]);
 assert.deepEqual([end.q,end.l,end.r],[expected.q,expected.l,expected.r]);const X=pt+1n-N/16n;
 assert(X>=0n);
 const donor=reach(end,90n*N+12n*BigInt(k)+358n).s;
 const tailWidths=expected.l.filter(x=>x[0]==="W").slice(2,-1).map((w,j,all)=>w[1]-8n*4n**BigInt(all.length-1-j));
 const exact=pack(4,[2303n*N/2n+4824759n,2n*X+2n,...tailWidths,2n],[2n,4n*N,10n]);
 assert.deepEqual([donor.q,donor.l,donor.r],[exact.q,exact.l,exact.r]);seventhGuard++;
}
console.log("H452: checked seventh-restart charge, exact W8-lane input, and D2 return on "+seventhGuard+" geometric packets");
let sharedSplit=0,terminalSeal=0;
for(const x of [1n,2n,6n,20n])for(const u of [3n,9n,23n])
 for(const T of [[],[Z(1n),O(1n)],[O(2n),W(5n)],[Z(2n),W(2n),O(2n)]]){
 const R=[O(2n),W(6n)];
 const s={q:5,l:[O(3n),W(1n),O(2n),W(x),...T],r:[Z(1n),W(u),...R]};
 const t={q:1,l:[O(3n),W(x+2n),...T],r:[O(1n),Z(1n),O(1n),W(u-1n),...R]};
 const got=reach(s,12n);
 assert.equal(got.k,40n);
 assert.deepEqual([got.s.q,got.s.l,got.s.r],[t.q,t.l,t.r]);
 assert.deepEqual(literal(s,40),[1,[...physical(t)].sort((a,b)=>a-b)]);
 sharedSplit++;
 }
for(const depth of [2,3,4])for(const u of [0n,2n,13n]){
 const P=4n**BigInt(depth-1);
 const widths=Array.from({length:depth},(_,j)=>14n*4n**BigInt(j)+2n+2n*u);
 const s={q:1,l:[O(3n),W(1n),Z(1n),W(2n*u+4n),O(1n),W(1n),O(2n)],r:relayFeed(widths)};
 const phase1=108n*P-1n, f=reach(s,phase1);
 const F={q:5,l:[O(1n),W(2n),Z(1n),O(1n)],
  r:[Z(1n),O(1n),W(2n*u+4n),...rightSweep(widths,6n).flatMap(w=>[O(2n),W(w)])]};
 assert.deepEqual([f.s.q,f.s.l,f.s.r],[F.q,F.l,F.r]);
 const phase2=144n*P+8n+7n*BigInt(depth+1);
 const out=reach(F,phase2);
 const want=bPack([...rightSweep(widths,14n).reverse(),2n*u+2n,2n]);
 assert.deepEqual([out.s.q,out.s.l,out.s.r],[want.q,want.l,want.r]);
 if(depth<=3) assert.deepEqual(literal(s,Number(f.k+out.k)),[1,[...physical(want)].sort((a,b)=>a-b)]);
 terminalSeal++;
}
console.log("H452: checked "+sharedSplit+" shared depletion connectors and "+terminalSeal+" seventh-sweep terminal seals");
let deepSeals=0;
for(const k of [0,1,3,7])for(const offset of [0n,9n,63n]){
 const P=4n**BigInt(k);
 const half=Array.from({length:k+2},(_,i)=>96n*4n**BigInt(Math.max(k-i,0))+1n+offset*BigInt(i+1));
 const [p,q,...peel]=half, n=2;
 const right=[64n*P+3n,29n+2n*offset].map(x=>x+1n);
 const start={q:1,l:[O(3n),W(1n),Z(1n),W(2n*p+2n),O(1n),W(2n*q+3n),
   ...peel.flatMap(x=>[Z(2n),W(2n*x+4n)]),Z(2n),W(2n),O(2n)],r:relayFeed(right)};
 const elapsed=1152n*4n**BigInt(n-1+k)-36n*4n**BigInt(n-1)+6n*BigInt(k)+7n*BigInt(n-1)+27n;
 const older=half.slice(0,k).reverse().map((x,i)=>2n*x+2n-(64n*4n**BigInt(i)-2n));
 const left=[2n*half[k]+2n-14n,...older,...rightSweep(right,64n*P-2n)].reverse();
 const want=bPack([...left,2n*half[k+1],2n]);
 const got=reach(start,elapsed).s;
 assert.deepEqual([got.q,got.l,got.r],[want.q,want.l,want.r]);
 deepSeals++;
}
console.log("H452: checked "+deepSeals+" variable-depth seventh-sweep peels through final redistribution");
let ninePeels=0;
for(const off of [1n,5n,13n,59n,801n,9053n,401011n]){
 const [p,q,r,s,a,b,c,d,e,f,g]=Array.from({length:11},(_,j)=>off*BigInt(j+1));
 const tail=[Z(2n),W(58n),Z(2n),W(2n),O(2n)];
 const initial=[2n*p+927748n,231938n,2n*q+57986n,2n*r+14498n,2n*s+3626n,2n*a+908n,2n*b+230n,
   2n*c+60n,2n*d+16n,2n*e+6n,2n*f+4n,2n*g+4n];
 const start={q:1,l:[W(initial[0]),...initial.slice(1).flatMap(w=>[Z(2n),W(w)]),...tail],r:[O(1n)]};
 const out=reach(start,37748771n).s;
 const wide=[2n*e+4n,2n*d+8n,2n*c+28n,2n*b+102n,2n*a+396n,2n*s+1578n,2n*r+6306n,2n*q+25218n,100866n,2n*p+403460n,2097154n];
 const want={q:1,l:[O(3n),W(1n),Z(1n),W(2n*f+2n),O(1n),W(2n*g+3n),...tail],r:relayFeed(wide)};
 assert.deepEqual([out.q,out.l,out.r],[want.q,want.l,want.r]);
 const next=reach(out,18874370n).s;
 const paid=rightSweep(wide.slice(1),4n);
 const expect={q:1,l:[O(3n),W(paid[0]),O(2n),W(2n*e+3n),Z(1n),W(1n),Z(1n),
   W(2n*f+2n),O(1n),W(2n*g+3n),...tail],r:relayFeed(paid.slice(1))};
 assert.deepEqual([next.q,next.l,next.r],[expect.q,expect.l,expect.r]);
 ninePeels++;
}
console.log("H452: checked the first nine peels and the first double lift on "+ninePeels+" packets");

function p7ReplayState(s,k) { const t=reach(s,k).s;return [t.q,t.l,t.r]; }
function p7ReplayPack(a,t) {
 return {q:1,l:[W(a[0]),...a.slice(1).flatMap(w=>[Z(2n),W(w)]),...t],r:[O(1n)]};
}
let narrowOpeningChecks=0;
for(const off of [1n,3n,6n,20n,900n,12347n,54321n,10293875n])
for(const T of [[O(2n)], [Z(2n),W(58n),Z(2n),W(2n),O(2n)]]){
 const [p,q,r,s,a,b,c,d,e,f,g]=Array.from({length:11},(_,j)=>3n+off*BigInt(j+1));
 const theStart=p7ReplayPack([2n*p+927748n,231938n,2n*q+57986n,2n*r+14498n,2n*s+3626n,
     2n*a+908n,2n*b+230n,2n*c+60n,2n*d+16n,2n*e+6n,2n*f+4n,2n*g+4n],T);
 const tail=[O(2n),W(1n),Z(1n),W(2n*c+2n),O(2n),W(2n*d+2n),O(2n),W(1n),Z(1n),W(2n*e+1n), Z(1n),W(1n),
   Z(1n),W(2n*f+2n),O(1n),W(2n*g+3n),...T];
 const narrow=[1,[O(3n),W(2n*a+2n),O(2n),W(1n),Z(1n),W(2n*b+2n),...tail],
      relayFeed([2n*s+2n,2n*r+2n,2n*q+2n,2n,2n*p+4n,3710978n])];
 assert.deepEqual(p7ReplayState(theStart,66797608n),narrow);
 const want=[1,[O(3n),W(2n*q+4n),O(2n),W(2n*r+2n),O(2n),W(2n*s+2n),O(2n),W(2n*a+2n),
    O(2n),W(1n),Z(1n),W(2n*b+2n),...tail],
    relayFeed([2n*p+2n,3710986n])];
 assert.deepEqual(p7ReplayState({q:narrow[0],l:narrow[1],r:narrow[2]},166n),want);
 narrowOpeningChecks++;
}
console.log("H452: checked reset to narrow and exact diversion exit using "+narrowOpeningChecks+" affine prepared packets");

for(const h of [9,10,12,16,24,44])for(const extra of [0n,7n,1283n]){
 const N=4n**BigInt(h+1),f=26n+extra;
 const b=Array.from({length:h-1},(_,i)=>(2n*f-20n)*4n**BigInt(h-i-2)+2n+2n*extra*BigInt(i+1));
 const q=bPack([256n*N-185438n,231938n,32n*N-34802n,10n*N-316n,N/2n-24n,...b,2n]);
 const at=201093298n, T=reach(q,at);
 const M=[...b,2n];
 const R=Array.from({length:7},(_,i)=>b[6-i]-2n*4n**BigInt(i)).concat(
   [N/2n-32792n,10n*N-131388n,32n*N-559088n,256n*N-2978400n,11171850n]);
 const want={q:1,l:[O(3n),W(1n),Z(1n),W(M[7]-2n),O(1n),W(M[8]-1n),
   ...M.slice(9).flatMap(w=>[Z(2n),W(w)]),O(2n)],r:relayFeed(R)};
 assert.deepEqual([T.s.q,T.s.l,T.s.r],[want.q,want.l,want.r]);
 const end=1152n*N+6n*BigInt(h)+50098398n;
 const out=reach(T.s,end-at).s;
 const goal=bPack([64n*N+2783242n,240n*N-881248n,28n*N-34800n,9n*N-316n,N/4n-24n,
   ...b.map((w,i)=>w-4n*4n**BigInt(h-i-2)),2n]);
 assert.deepEqual([out.q,out.l,out.r],[goal.q,goal.l,goal.r]);
}
console.log("H452: checked exact seventh-sweep recovered frame and reset on 18 prepared geometry inputs");
let fullSeven=0;
for(const h of [10,11,13,16,24,44])for(const offset of [0n,9n,129n]){
 const N=4n**BigInt(h+1);
 const w=Array.from({length:h-1},(_,i)=>(56n+2n*offset)*4n**BigInt(h-i-2)+
   2n*BigInt(i%7)+(i===0?1n:2n));
 const start=pack(4,[...w,2n],[2n,2n*N-26n,98n,16n*N-30n,130n]);
 const t=8712n*N+42n*BigInt(h)+50400484n;
 const out=reach(start,t).s;
 const goal=bPack([64n*N+2783242n,240n*N-881248n,28n*N-34800n,9n*N-316n,N/4n-24n,
    ...w.map((z,i)=>z-28n*4n**BigInt(h-i-2)+(i===0?3n:0n)),2n]);
 assert.deepEqual([out.q,out.l,out.r],[goal.q,goal.l,goal.r]);
 fullSeven++;
}
console.log("H452: checked all first seven ordinary sweeps jointly at "+fullSeven+" deep D4 inputs");
let deepD4Closure=0;
for(const h of [10,11,13,16,24,44])for(const extra of [0n,3n,109n]){
 const N=4n**BigInt(h+1),Q=N/1024n,f=28n+extra,J=(122n*N-767210n)/6n;
 const m=16n*(f-12n)-32n;
 const x=64n*Q+J+N-m*Q-1435n+extra;
 assert(x>=0n);
 const slack=Array.from({length:h-1},(_,i)=>i===0?x:BigInt(i%7));
 const ws=slack.map((s,i)=>(2n*f+(i===0?0n:4n))*4n**BigInt(h-i-2)+2n*s+(i===0?N/16n+1n:2n));
 const start=pack(4,[...ws,2n],[2n,2n*N-26n,98n,16n*N-30n,130n]);
 const t=29538n*N+60n*BigInt(h)+137246492n;
 const out=reach(start,t).s;
 const X=m*Q+x+1435n-J-N-64n*Q;
 const want=pack(4,[2303n*N/2n+4824759n,2n*X+2n,
   ...slack.slice(1).map((s,i)=>2n*(f-18n)*4n**BigInt(h-i-3)+2n*s+2n),2n],[2n,4n*N,10n]);
 assert.deepEqual([out.q,out.l,out.r],[want.q,want.l,want.r]);
 deepD4Closure++;
}
console.log("H452: checked the entire deep ordinary D4-to-D2 arc on "+deepD4Closure+" prepared inputs, including tight recharge");
