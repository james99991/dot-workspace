"use strict";
const A=require("node:assert/strict");
const {step}=require("./h452-frontier-big.cjs"),{skip}=require("./h452-fast-counted.cjs");
const W=x=>["W",x],O=x=>["O",x],Z=x=>["Z",x];
const stack=(ws)=>[W(ws[0]),...ws.slice(1).flatMap(w=>[Z(2n),W(w)]),O(2n)];
function prepared(ws,N){
  return {q:4,l:[O(3n),...stack(ws)],r:[W(2n),O(2n),W(N),O(2n),W(10n)]};
}
function pass(ws){return {q:1,l:stack(ws),r:[O(1n)]};}
function reach(s,t){
  for(let i=0n;i<t;){
    const j=skip(s,t-i);
    if(j&&j.ms<=t-i){s=j;i+=j.ms;continue;}
    const r=step(s);A(r,"machine stopped before the checkpoint");s=r;i++;
  }
  return [s.q,s.l,s.r];
}
if(require.main===module&&process.argv[2]!=="--ledger"){
let checked=0;
for(const h of [6,7,9,13,22,44])for(const extra of [0n,17n,103n]){
 const P=4n**BigInt(h-3),N=256n*P;
 const xs=Array.from({length:h-1},(_,i)=>extra*BigInt(i+1)+(i<2?(i===0?8n:2n)*P:0n));
 const L=xs.map((v,i)=>12n*4n**BigInt(h-i-2)+2n*v+(i===0?1n:2n)).concat(2n);
 const start=prepared(L,N);
 const m=BigInt(h-3);
 // At zero deeper slack, every non-leading word starts strictly below the fourth-sweep guard.
 if(extra===0n) A(L[2]<16n*4n**BigInt(h-4)+2n);
 const final=pass([4n*N+106n,3n*N-24n,N/4n+2n,...xs.map((v,i)=>2n*v+(i===0?4n:2n)),2n]);
 A.deepEqual(reach(start,162n*N+18n*m+2078n),[final.q,final.l,final.r]);
 checked++;
}
console.log("H452: checked three complete D2 sweeps on "+checked+" low-reserve prepared packets, including failures of the fourth guard");
}
function relayWidths(s){
 const {q,l,r}=s;
 A.equal(q,1,"expected B core boundary");
 A.deepEqual(r.slice(0,3),[O(1n),Z(1n),O(1n)]);
 A.equal(l[0][0],"O");A.equal(l[0][1],3n);
 return r.slice(3).filter(([tag])=>tag==="W").map(([,n])=>n);
}
function fails(ws,k){
 return ws.slice(0,-1).flatMap((w,i)=>w<k*4n**BigInt(i)+2n?[i]:[]);
}
function toState(v){return {q:v[0],l:v[1],r:v[2]};}
function descendUntilHead(s,ix){
 let elapsed=0n, trace=[];
 while(ix>0){
   const before=relayWidths(s);
   A.equal(before[0]%2n,0n);
   A(before[0]>=6n);
   const childClock=18n*4n**BigInt(before.length-1)-19n;
   s=toState(reach(s,7n)); elapsed+=7n;
   let child=0;
   for(;child<4;child++){
     const widths=relayWidths(s);
     const bad=fails(widths,4n);
     if(bad.length){
       A.deepEqual(bad,[ix-1]);
       break;
     }
     const g=skip(s,childClock);
     A(g&&g.ms===childClock);
     s=toState(reach(g,[7n,25n,7n,14n][child]));
     elapsed+=childClock+[7n,25n,7n,14n][child];
   }
   A(child<4);
   const p=4n**BigInt(ix), widths=relayWidths(s);
   A.equal(widths[ix-1],before[ix]-BigInt(child)*p);
   trace.push(child);
   ix--;
 }
 const head=relayWidths(s)[0];
 A(head===2n||head===4n);
 return {s,elapsed,trace,head};
}
// Evaluate the pure Lean coordinate equations independently of step/skip.
function clockSweepStored(k,R){
 return R.map((v,i)=>v+(i+1===R.length?1n:-1n)*k*4n**BigInt(i));
}
function leafCoordinates(a,w,A,R,T){
 while(A.length){
   const power=4n**BigInt(A.length);
   const k=[3n,2n,1n,0n].find(k=>w>=k*power+1n);
   const d=k*power;
   const prefix=k<2n?[k===0n?O(2n):Z(1n),W(a+3n)]:
     [k===2n?O(2n):Z(1n),W(1n),Z(1n),W(a+1n)];
   T=prefix.concat(T);
   a=2n*((A[0]-5n)/2n)+3n-k;
   w-=d;
   A=A.slice(1).map((v,i)=>v-4n*k*4n**BigInt(i));
   R=clockSweepStored(4n*d,R);
 }
 return {a,w,R,T};
}
// Finite replay only: check the longer short phase beyond the
// certified second core on the 323-word geometry.
function verifyShortChain(initial){
 let s=initial;
 for(let i=0;i<220;i++){s=skip(s)??step(s);A(s);}
 const reserve=i=>2n*(4n**BigInt(i)-1n)/3n;
 A.deepEqual(fails(relayWidths(s),reserve(28)),[]);
 for(let k=0;k<28;k++){
   const L=s.l,R=relayWidths(s);
   A.equal(R.length,296+k);
   const p=L[3][1],q=L[5][1];
   A(p>=3n&&p%2n===1n&&q>=5n&&q%2n===1n,"short chain at "+k+" p="+p+" q="+q);
   A(p>=reserve(27-k)+1n);
   A.deepEqual(L.slice(0,6),[O(3n),W(1n),Z(1n),W(p),Z(1n),W(q)]);
   A.deepEqual(fails(R,2n),[]);
   const core=skip(s);
   A(core&&core.ms===9n*4n**BigInt(R.length)-13n);
   const next=toState(reach(core,18n)),out=clockSweepStored(2n,R.map(w=>w-1n));
   A.deepEqual(next,{q:1,l:[O(3n),W(1n),Z(1n),W(q-2n),...L.slice(6)],
    r:[O(1n),Z(1n),O(1n),W(p+1n),...out.flatMap(w=>[O(2n),W(w+1n)])]});
   s=next;
 }
 // The final short core pays too, but the next width is W1:
 // its exit is not another instance of the 18-relay connector.
 A.equal(relayWidths(s).length,324);
 A.deepEqual(s.l.slice(4,6),[Z(1n),W(1n)]);
 A.equal(skip(s)?.ms,9n*4n**324n-13n);
}
function verifyAgedPath(initial,N,j){
 const h=initial.length+1, D=4n**BigInt(h-j), P=D/64n;
 A.equal(N,4n**BigInt(h+1));
 const old=(5n*D/2n+15250106n)/3n;
 A.equal(initial[j],old);
 const start=prepared(initial.concat(2n),N);
 const t3=162n*N+18n*BigInt(h)+2024n;
 const shortEnter=t3+36n*N+44n-BigInt(h);
 const tallEnter=shortEnter+36n*N-3n;
 const s=reach(start,shortEnter),v=reach(start,tallEnter);
 const Ws=relayWidths({q:s[0],l:s[1],r:s[2]}),Wt=relayWidths({q:v[0],l:v[1],r:v[2]});
 // Recover the exact guarded Lean input, independently of the replayer.
 const K=N/256n, a=512n*K+51n, p=384n*K-14n, q=32n*K-1n;
 const oldAfterThree=initial.map((w,i)=>w-12n*4n**BigInt(h-i-2)+(i===0?3n:0n));
 const U=oldAfterThree.map(w=>{ A(w>=4n&&w%2n===0n);return (w-4n)/2n; });
 const tape=[p,q,...U];
 const charge=(z,k)=>(z+2n)*4n**BigInt(k)-2n;
 for(let i=0;i<U.length;i++)A(2n*tape[i]>=charge(14n,U.length-1-i));
 A(2n*a+1n>=charge(14n,U.length)+1n);
 A(U.at(-1)>=1n);
 const donors=tape.slice(0,U.length).reverse().map(v=>2n*v+1n);
 const raw=donors.map((v,i)=>v-charge(0n,i));
 const d=charge(0n,U.length);
 raw.push(2n*a+1n-d,9n+4n*d);
 const finalFeed=[2n*U.at(-2)-1n,...raw.map((v,i)=>v+(i===raw.length-1?1n:-1n)*14n*4n**BigInt(i))];
 A.deepEqual(Wt,finalFeed.map(v=>v+1n));
 const ix=h-j-3;
 // The virtual proof budget replaces only the selected raw clock.
 const rawHole=ix-1;
 const patchedRaw=raw.slice();
 patchedRaw[rawHole]=30n*4n**BigInt(rawHole)+1n;
 A.equal(raw[rawHole],old-3n*D/4n-3n-charge(0n,rawHole));
 patchedRaw.forEach((v,i)=>{
   A.equal(v%2n,1n);
   if(i+1<patchedRaw.length)A(v>=30n*4n**BigInt(i)+1n);
 });
 const patchedTall=Wt.slice();
 patchedTall[ix]=4n*4n**BigInt(ix)+2n;
 A.deepEqual(fails(patchedTall,4n),[]);
 A.equal(Ws.length,h+2);A.equal(Wt.length,h+2);
 A.equal(Ws[ix], old-3n*D/4n-2n*P);
 A.equal(Wt[ix],Ws[ix]-2n*P);
 A.deepEqual(fails(Ws,2n),[]);
 A.deepEqual(fails(Wt,4n),[ix]);
 const g=descendUntilHead(toState(v),ix);
 const scale=4n**BigInt(ix);
 A.equal(Wt[ix],(4n*scale+15250106n)/3n);
 const startRun=ix-11;
 A(g.trace.slice(0,startRun).every(x=>x===1));
 A.equal(g.trace[startRun],2);
 const Q=N/D;
 const expectedPath="1".repeat(ix-11)+"22023212033";
 A.equal(g.trace.join(""),expectedPath);
 A.equal(tallEnter+g.elapsed,258n*N+5856038400n*Q+12n*BigInt(h)+5n*BigInt(j)+2116n);
 const split=tallEnter+g.elapsed+576n*Q-11n;
 const sf=reach(g.s,576n*Q-11n);
 A.equal(sf[0],5);
 A.deepEqual(sf[1].slice(0,3),[O(3n),W(1n),O(2n)]);
 const control=initial.slice();
 control[j]+=2n;
 const cf=reach(prepared(control.concat(2n),N),split);
 A.equal(cf[0],5);
 A.deepEqual(cf[1].slice(0,3),[O(3n),W(3n),O(2n)]);
 A.deepEqual(cf[1].slice(3),sf[1].slice(3));
 A.deepEqual(cf[2],sf[2]);
 // Rejoin after the 12-macro F connector. Compare the entire
 // returned tape with the exact two-core post-leaf equation.
 const leafR=relayWidths(g.s);
 const stored=Wt.map(w=>w-1n);
 const M=leafCoordinates(v[1][1][1]-3n,stored[ix],stored.slice(0,ix),stored.slice(ix+1),v[1].slice(2));
 A.deepEqual(g.s.l,[O(3n),W(M.a+3n),...M.T]);
 A.deepEqual(leafR,[M.w,...M.R].map(w=>w+1n));
 const rejoined=reach(g.s,576n*Q+1n);
 const older=leafR.slice(2).map((w,i,arr)=>w+(i+1===arr.length?1n:-1n)*8n*4n**BigInt(i));
 const expectedRight=[O(1n),Z(1n),O(1n),W(leafR[1]-2n),...older.flatMap(w=>[O(2n),W(w)])];
 A.deepEqual(rejoined,[1,[O(3n),W(g.s.l[1][1]+2n),...g.s.l.slice(2)],expectedRight]);
 A.equal(tallEnter+g.elapsed+576n*Q+1n,
   258n*N+5856038976n*Q+12n*BigInt(h)+5n*BigInt(j)+2117n);
 // The last 0,3,3 descents leave exactly two Z1/W1/Z1/word
 // motifs followed by O2. Pay the first tall core, then verify the
 // two-motif deposit and O2 turn in one 29-relay exact comparison.
 const first=skip(toState(rejoined));
 A(first,"first post-bypass tall core unpaid");
 const [L,R]=[first.l,first.r];
 const c=L[5][1],v2=L[9][1],x=L[11][1];
 A(v2%2n===0n);
 A.deepEqual(L.slice(2,12),[Z(1n),W(1n),Z(1n),W(c),Z(1n),W(1n),Z(1n),W(v2),O(2n),W(x)]);
 const next=toState(reach(first,29n));
 A.deepEqual(next,{q:1,l:[O(3n),W(v2+1n),Z(1n),W(x),...L.slice(12)],
   r:[O(1n),Z(1n),O(1n),W(c+1n),O(2n),W(L[1][1]),O(2n),W(R[0][1]-1n),...R.slice(1)]});
 A.deepEqual(fails(relayWidths(next),4n),[]);
 const second=skip(next);
 A(second,"second post-bypass tall core unpaid");
 const paid=clockSweepStored(4n,relayWidths(next).map(w=>w-1n));
 A.deepEqual([second.q,second.l,second.r],
  [1,[O(2n),W(v2),Z(1n),W(x),...L.slice(12)],
   [W(paid[0]+2n),...paid.slice(1).flatMap(w=>[O(2n),W(w+1n)])]]);
 if(h===323&&j===280)verifyShortChain(toState(rejoined));
 if(process.env.H452_TRACE==="1")
   console.log(JSON.stringify({h,j,elapsed:String(g.elapsed),trace:g.trace.join(""),head:String(g.head),
     leftHead:g.s.l.slice(0,8).map(([k,v])=>[k,String(v)]),
     rightHead:g.s.r.slice(0,13).map(([k,v])=>[k,String(v)])}));
 return {split, path:g.trace.join(""), leaf:g.s, f:toState(sf)};
}
if(require.main===module&&process.argv[2]!=="--ledger"){
let sealed=0;
for(const [h,j] of [[31,7],[32,8],[39,13],[48,18],[65,24],[323,280]]){
 const D=4n**BigInt(h-j),N=4n**BigInt(h+1);
 const old=(5n*D/2n+15250106n)/3n;
 A.equal(old%2n,0n);
 const initial=Array.from({length:h-1},(_,i)=>7n*(N/4n**BigInt(i+1))/2n+2n);
 initial[0]=initial[0]+2n*N-1n;
 initial[j]=old;
 verifyAgedPath(initial,N,j);
 sealed++;
}
console.log("H452: checked the virtual budget, recursive descent, and complete W2 bypass on "+sealed+" prepared packets");
}
if(require.main===module&&process.argv[2]==="--ledger"){
 const fs=require("node:fs");
 const index=Number(process.argv[4]??10),j=Number(process.argv[5]??280);
 const rows=fs.readFileSync(process.argv[3],"utf8").trim().split("\n").map(JSON.parse);
 const row=rows.find(x=>x.index===index);
 A(row);
 const w=row.before.map(BigInt);A.equal(w.pop(),2n);
 const res=verifyAgedPath(w,BigInt(row.beforeScale),j);
 console.log(JSON.stringify({index,j,words:w.length+1,split:String(res.split),leafPath:res.path,
   checkedThroughSecondPostBypassTall:true}));
}
module.exports={verifyAgedPath};
