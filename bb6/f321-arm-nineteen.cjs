"use strict";
const A=require("node:assert/strict");
const mod=(a,m)=>(a%m+m)%m;
// A segment starts at z=19 mod 24 and advances by 24. Return
// reachable-equivalent segments, indexed by the exact Far depth.
function armNineteenBands(U,first,len,word=""){
 A(U>=1n&&U%4n===1n&&first>=19n&&first%24n===19n&&len>=0n);
 let N=(U+31n)/4n+9n*((first-19n)/24n),stride=24n,z=first,depth=0n;
 const out=[];
 while(len>=0n&&N>0n){
  const want=1n+2n*(depth%2n),i=mod(want-N,4n);
  if(i<=len){
   let Z=z+i*stride,V=N+9n*i,L=(len-i)/4n;
   const dz=stride*4n,k=depth+1n;
   // This is the only possible tiny odd part of a maximal decomposition.
   if(V===1n){V+=36n;Z+=dz;L--;}
   if(L>=0n){
    const w=U+2n*Z+1n-V-6n*k,q=(w-3n)/2n;
    A(w>2n&&w%4n===1n);
    out.push({a:V+q,d:q,da:dz+18n,dd:dz-18n,len:L,lastR:"",
     word:"H"+"F".repeat(Number(k))+"H"+word,k,z:Z,dz,V,dv:36n});
   }
  }
  const i0=mod(-N,4n);
  if(i0>len)break;
  N=(N+9n*i0)/4n;z+=i0*stride;len=(len-i0)/4n;stride*=4n;depth++;
 }
 return out;
}
module.exports={armNineteenBands};
