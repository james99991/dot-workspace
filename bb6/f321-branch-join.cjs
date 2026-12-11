"use strict";
const A=require("node:assert/strict");
const {fullStep}=require("./f321-backward-reset.cjs");
const {exactParents,rejection,replay}=require("./f321-moving-high.cjs");
const eq=(got,...want)=>A.deepEqual(got,want);
function join(j){
 const d=96n*j+85n,H=[144n*j+129n,48n*j+41n],F=[24n*j+20n,168n*j+145n];
 const HH=[168n*j+150n,24n*j+19n],FH=[108n*j+93n,84n*j+71n];
 const HHH=[180n*j+160n,12n*j+8n],HHF=[42n*j+36n,150n*j+127n];
 eq(exactParents(d+1n,d),[...H,"H"],[...F,"F"]);
 eq(exactParents(...H),[...HH,"H"]);
 eq(exactParents(...F),[...FH,"H"]);
 eq(exactParents(...HH),[...HHH,"H"],[...HHF,"F"]);
 A.equal(FH[0]%2n,1n);A.equal(FH[1]%4n,3n);
 A.equal(HHH[1]%2n,0n);A.equal((HHH[0]+2n)%4n,2n);
 let [a,b]=HHF;
 for(const z of "FHH"){const r=fullStep(a,b);A.equal(r?.[2],z);[a,b]=r;}
 eq([a,b],d+1n,d);
 A.equal(fullStep(a,b),null);
 return HHF;
}
function even(n){
 const HHF=join(2n*n),src=[234n*n+100n,150n*n+62n];
 eq(exactParents(...HHF),[...src,"H"]);
 return src;
}
function audit(){
 for(let n=0n;n<256n;n++){
  const p=even(2n*n);
  A.equal(p[1]%2n,0n);A.equal((p[0]+2n)%4n,2n);
  const c=join(4n*n+3n);
  const pH=[468n*n+451n,300n*n+287n],pF=[42n*n+39n,726n*n+694n];
  eq(exactParents(...c),[...pH,"H"],[...pF,"F"]);
  A.equal(pH[0]%2n,1n);A.equal(pH[1]%4n,3n);
  A.equal(pF[1]%2n,0n);A.notEqual((pF[0]+2n)%4n,0n);
  const x=even(2n*(4n*n+2n)+1n),y=even(2n*(4n*n+3n)+1n);
  const aOdd=8n*(159n+234n*n), U=435n+468n*n;
  A.equal(x[0]+2n,aOdd);
  A.equal((aOdd/8n)%2n,1n);
  A.equal(y[0]+2n,4n*U);
  A.notEqual((y[0]+y[1])%4n,(U+5n)%4n);
  const q=join(4n*n+1n);
  eq(exactParents(...q),[468n*n+217n,300n*n+137n,"H"],[42n*n+18n,726n*n+331n,"F"]);
 }
 for(const [d,dd,kind] of [[2197n,6144n,"two"],[9493n,24576n,"three"],
  [29461n,98304n,"two"],[46357n,98304n,"four"]]){
   for(let j=0n;j<256n;j++){
    const [a,b]=even((d+dd*j-85n)/192n), r=rejection(a,b);
    A.equal(r?.kind,kind);replay(a,b,r);
   }
 }
 // Continue the all-scale family beyond a machine-word-sized j.
 for(const j of [2n**100n,2n**256n,10n**400n]){
  join(j);join(j+1n);even(j);even(j+1n);
 }
 console.log(JSON.stringify({topForkPreparedChecks:2304,mod384Closed:[85,373],extraMod1536Closed:[1045,1429],movingGateChecks:1024,wideIndexAudits:12}));
}
if(require.main===module)audit();
module.exports={join,even};
