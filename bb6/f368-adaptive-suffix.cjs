"use strict";
const A=require("node:assert/strict"),crypto=require("node:crypto"),path=require("node:path");
const f=require(path.resolve(process.argv[2]??".","f368-replay.cjs"));
const hash=s=>crypto.createHash("sha256").update(s).digest("hex");
function closureAdaptive(N,maxNodes=4000){
 const roster=[""],states=new Set(roster),failures=[];
 let complete=0,pending=0,k=0,minFail=null;
 for(;k<roster.length&&roster.length<maxNodes;k++){
  const start=roster[k];
  let s=start;
  for(let r=0;r<=N;r++){
   const D=f.norm(false,s);
   if(!D){
    failures.push({phase:"D",start,r,final:s,kind:"halt"});
    minFail=minFail===null?r:Math.min(minFail,r);
   }else{
    if(!states.has(D.suffix)){states.add(D.suffix);roster.push(D.suffix);}
    complete++;
   }
   if(r<N){
    const P=f.norm(true,s);
    if(!P||!/^U+$/.test(P.lead)){failures.push({phase:"P",start,r,final:s,kind:!P?"halt":"nonzeroLead"});break;}
    s=P.suffix;pending++;
   }
  }
 }
 return {N,capped:k<roster.length,states:roster.length,seen:k,complete,pending,minFail,
    hash:hash(JSON.stringify([...roster].sort())),failures,roster};
}
if(require.main===module){
 let max=Number(process.argv[3]??309);
 const r=closureAdaptive(max);
 console.log(JSON.stringify({...r,roster:undefined,failures:r.failures.map(({phase,start,r,final,kind})=>({phase,start,cut:r,finalHash:hash(final),kind}))}));
}
module.exports={closureAdaptive};
