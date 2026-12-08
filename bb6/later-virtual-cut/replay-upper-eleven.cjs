"use strict";
// H452: from second F4 to the 11-macro sweep entry.
// Prepared fixtures and algebra only; no authentic reachability claim.
const A=require("node:assert/strict");
const {step}=require(process.cwd()+"/bb6/h452-frontier-big.cjs"),{skipCountOnly:skip}=require(process.cwd()+"/bb6/h452-fast-counted.cjs");
const W=w=>["W",BigInt(w)],O=w=>["O",BigInt(w)],Z=w=>["Z",BigInt(w)];
const pow=i=>1n<<(2n*BigInt(i)), Ser=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
const pack=R=>R.flatMap((w,i)=>i===0?[W(w)]:[O(2),W(w)]);
const F4=(l,R)=>({q:5,l,r:[Z(1),O(1),...pack(R)]});
const eq=(a,b)=>A.equal(Ser(a),Ser(b));
const view=({q,l,r})=>({q,l,r});
function pay(s,calls,gates,dt){
 let n=0n;for(let i=0;i<calls;i++){
  const g=skip(s,null,false); A.equal(!!g,gates.includes(i));
  s=g??step(s); A(s); n+=g?.ms??1n;
 }
 A.equal(n,dt); return view(s);
}
function bulk(s,kind,dt){ const x=skip(s);A(x?.[kind]);A.equal(x.ms,dt);return view(x); }
const J=(39040273408n*pow(349)-11132974n)/6n;
const G=4n*pow(366)+3660025632n*pow(352)+2340267520n*pow(350)+44531702n;
A.equal(39040273408n*pow(349)-11132928n,6n*J+46n);
A.equal(J%3n,1n);
for(const j of [1,2,27,64,784,1380]){
 const N=pow(j+365);
 A(16n*J<=7n*N && G<=19n*N);
 const a=8n*N-43804n,b=24n*N-208752n,c=224n*N-1577056n,e=1024n*N-G;
 const j5=N-8700n,j3=N+4192n;
 const scale=48n*pow(j+367)+1n+16n*(pow(j+367)-76250534n*pow(353))+1220008544n*pow(352)+6n;
 A.equal(e,scale+2n-4n*pow(366)-(2340267520n*pow(350)-108n*pow(5))-44642304n+1n);
 A.equal(b,24n*j5+48n);
 A.equal(a,2n*j3+6n*j5+12n);
 A.equal((61n*N-383604n-J)%3n,0n);
 const j2=(61n*N-383604n-J)/3n;
 A.equal(c,6n*j2+200n+2n*J+96n*j5+6n*j3);
 A.equal(59748n+27648n*j5+1728n*j3+1728n*j2,64512n*N-576n*J-454189980n);
 const hd=N/4n+(1039n*N/8n-775823n)/3n;
 for(const [w0,h,v,f] of [[hd,8n,7n,2n],[2303n*N/8n+4824759n,14n,21n,2n+2n*N]]){
  const x=(w0+1n-19n*N/16n)/2n,L0=448n*(N/1024n)+2n*x-14521n;
  A.equal(19n*N/16n+2n*x-1n,w0);
  const K=L0-5n-2n*j5-2n*j2, M=e-4n*c-16n*J-168n, R=f+16n*c+64n*J+672n;
  A.equal(3n*K,3n*w0-521n*N/4n+2n*J+775833n);
  A(K>=6n&&M>=42n);
  const tail=[W(v),Z(1),W(1),O(2)], T=[Z(1),W(h),O(2),W(1),Z(1),...tail];
  let s=F4([O(1),W(4),Z(1),W(1),Z(1),W(c-2n*J-4n),O(2),W(1),Z(1),W(b-2n),O(2),W(a),O(2),W(3),Z(1),W(L0),...T],
    [e-24n*J-178n,f+96n*J+712n]);
  s=pay(s,185,[1,34,42,61,80,99,107,126,159,167],27213n);
  s=bulk(s,"ffour",27648n*j5); A.equal(s.r[4][1],24n);
  s=pay(s,56,[1,34,49],24188n);
  s=bulk(s,"ffour",1728n*j3); A.equal(s.l[3][1],1n);
  s=pay(s,151,[1,34,42,61,105,113,146],5483n);
  s=bulk(s,"along",1728n*j2);
  eq(s.r,pack([4n,M,R])); A.equal(s.l[6][1],K);A.equal(s.l[10][1],h-2n);
  s=pay(s,158,[3,36,44,63,82,104,112,131,150],2864n);
  eq(s,{q:1,l:[O(1),...tail],r:[O(1),Z(1),O(1),Z(1),...pack([h-1n,K-4n,M-40n,R+160n])]});
 }
}
console.log("12 prepared shapes passed exact F5, F3, A-long, connector, and closed output checks");

