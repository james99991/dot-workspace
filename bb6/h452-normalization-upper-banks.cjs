"use strict";
const A=require("node:assert/strict"),fs=require("node:fs");
const {step}=require("./h452-frontier-big.cjs"),{skipCountOnly:skip}=require("./h452-fast-counted.cjs");
const W=w=>["W",w],O=w=>["O",BigInt(w)],Z=w=>["Z",BigInt(w)];
const widths=R=>R.filter(([z])=>z==="W").map(([,w])=>w);
const pack=R=>R.flatMap((w,i)=>i===0?[W(w)]:[O(2),W(w)]);
const F=(l,R)=>({q:5,l,r:[Z(1),O(1),...pack(R)]});
const view=({q,l,r})=>({q,l,r});
function pay(s,calls,offsets,time){
  let t=0n;
  for(let i=0;i<calls;i++){
    const g=skip(s,null,false);
    A.equal(!!g,offsets.includes(i));
    s=g??step(s);A(s);t+=g?.ms??1n;
  }
  A.equal(t,time);
  return view(s);
}
for(const path of process.argv.slice(2)){
  const x=JSON.parse(fs.readFileSync(path,"utf8")),v=x.s??x;
  const conv=S=>S.map(([z,w])=>[z,BigInt(w)]);
  let s={q:v.q,l:conv(v.l),r:conv(v.r)};
  let counts;
  for(let i=0;i<29604;i++){
    const j=skip(s);
    if(i===29457){
      const [a,b,c,mid,d]=widths(s.r);
      A.equal(mid,12n);A.equal((d-46n)%6n,0n);
      const j1=(d-46n)/6n;
      A.equal((b-48n)%24n,0n);
      const j5=(b-48n)/24n;
      A.equal((a-12n-6n*j5)%2n,0n);
      const j3=(a-12n-6n*j5)/2n;
      A.equal((c-200n-2n*j1-96n*j5-6n*j3)%6n,0n);
      const j2=(c-200n-2n*j1-96n*j5-6n*j3)/6n;
      counts=[j1,j5,j3,j2];A(counts.every(x=>x>=1n));
    }
    if(i===29566)A.equal(j.ms,1728n*counts[0]);
    s=j??step(s);A(s);
  }
  const [a,b,c,d]=[s.l[5][1],s.l[9][1],s.l[11][1],s.l[15][1]], [p,r]=widths(s.r), T=s.l.slice(16);
  A(a>=92n&&b>=24n&&c>=8n&&d>=3n&&p>=380n&&r>=2n);
  const five=pay(s,185,[1,34,42,61,80,99,107,126,159,167],27213n);
  A.deepEqual(five,F([O(1),W(4n),Z(1),W(d-2n),...T],[c-6n,b-22n,a-90n,p-378n,r+1512n]));
  const x5=skip(five);
  A(x5.ffour); const j5=x5.ms/27648n;
  A.equal(x5.ms,27648n*j5);A.equal(j5,counts[1]);A(j5>=1n);
  A.equal(widths(x5.r)[1],24n);
  const Y=x5.l[3][1], [R0,,R2,R3,R4]=widths(x5.r);
  A(Y>=3n&&R0>=8n&&R2>=86n&&R3>=338n&&R4>=2n);
  const three=pay(x5,56,[1,34,49],24188n);
  A.deepEqual(three,F([O(1),W(4n),Z(1),W(R0-5n),Z(1),W(2n),O(2),W(1n),Z(1),W(Y-2n),...T],
    [R2-84n,R3-336n,R4+1344n]));
  const x3=skip(three);
  A(x3.ffour);const j3=(three.l[3][1]-1n)/2n;A(j3>=1n);
  A.equal(x3.ms,1728n*j3);A.equal(j3,counts[2]);A.equal(x3.l[3][1],1n);
  const V=Y-2n, B=x3.l[11][1], [P,Q,S]=widths(x3.r), TT=x3.l.slice(12);
  A(V>=3n&&B>=4n&&P>=22n&&Q>=78n&&S>=2n);
  const secondA=pay(x3,151,[1,34,42,61,105,113,146],5483n);
  A.deepEqual(secondA,{q:0,l:[O(1),Z(1),W(2n),O(2),W(1n),Z(1),W(V-1n),O(2),W(1n),Z(1),W(B-2n),...TT],
    r:pack([P-18n,Q-76n,S+304n])});
  const X=skip(secondA);A(X.along); const jA=X.ms/1728n;A.equal(jA,counts[3]);A(jA>=1n);
  A.equal(X.ms,1728n*jA); A.equal(widths(X.r)[0],4n);
  const K=X.l[6][1], L=X.l[10][1],[,M,N]=widths(X.r), T3=X.l.slice(14);
  A(K>=6n&&L>=2n&&M>=42n&&N>=2n&&T3[0][0]==="W");
  const next=pay(X,158,[3,36,44,63,82,104,112,131,150],2864n);
  A.deepEqual(next,{q:1,l:[O(1),...T3],r:[O(1),Z(1),O(1),Z(1),...pack([L+1n,K-4n,M-40n,N+160n])]});
  console.log(path,"the middle F5/F3/A banks and all four exact bridges match");
}
