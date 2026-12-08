"use strict";
const A=require("node:assert/strict"); const fs=require("node:fs");
const conv=x=>x.map(([z,w])=>[z,BigInt(w)]);
const O=x=>["O",BigInt(x)],W=x=>["W",x],Z=x=>["Z",BigInt(x)];
const four=k=>4n**BigInt(k),B=k=>4n*(four(k)-1n);
const widths=L=>L.filter(([z])=>z==="W").map(([,w])=>w);
const pack=R=>R.flatMap((w,i)=>i===0?[W(w)]:[O(2),W(w)]);
const feed=R=>[O(1),Z(1),O(1),...pack(R)];
function sweep(V,k){return V.map((w,i)=>{
 const cost=k*four(i); A(w%2n===0n&&w>=2n);
 A(i===V.length-1||w>=cost+2n);
 return w+(i===V.length-1?cost:-cost);
});}
function verify(startPath,cutPath){
 const F=JSON.parse(fs.readFileSync(cutPath,"utf8")),Q=JSON.parse(fs.readFileSync(startPath,"utf8")),
   conf=s=>({q:s.q,l:conv(s.l),r:conv(s.r)});
 const start=conf(Q.s??Q),actual=conf(F.s??F);
 const [x,y,z,u,...rest]=widths(start.l), k=1+rest.length-1, D=four(k+1),C=76250534n*four(353);
 A.equal(k,(F.pos[1]-3)/2); A.equal(x,16n*D+2n);A.equal(y,64n*four(k-1)+2n-C);
 A.deepEqual(start,{q:1,l:[x,y,z,u,...rest.slice(0,-1)].flatMap(w=>[W(w),Z(2)]).concat([W(2n),O(2)]),
    r:[O(1)]});
 A.equal(rest.at(-1),2n);const a=y-1n,b=z,c=u-1n, E=rest;
 const r=[x-4n,18n];
 // Last left width W2 supplies the final short suffix, not a division-by-zero case.
 const writes=[a-3n,b-4n,c-3n,...E.slice(0,k-3).map(w=>w-4n)];
 const endA=E[k-3]-1n,endB=E[k-2];
 const V=writes.reverse().map((w,j)=>{A(w>=B(j)+2n);return w-B(j);}).concat(sweep(r,B(k)));
 const rail=[endA-11n,...sweep(V,44n)];
 const out=[O(3),W(endB-3n),Z(1),W(1n),Z(1),O(1)];
 A.deepEqual(actual,{q:1,l:out,r:feed(rail)});
 A.deepEqual(rail.slice(-3),[D-C+2n,4n*D+2n,48n*D+2n]);
 const t=3456n*four(k)+38n-BigInt(k); A.equal(t,BigInt(F.t));
 const virtual=[...rail.slice(0,-3),D+2n,...rail.slice(-2)]; sweep(virtual,4n);
 console.log(startPath,'exact computed second-cut tape, clock, and virtual guard agree at scale',2*(k+1));
}
A(process.argv.length>=4&&process.argv.length%2===0,"pass pairs: peel-end.json actual-cut.json");
for(let j=2;j<process.argv.length;j+=2)verify(process.argv[j],process.argv[j+1]);
