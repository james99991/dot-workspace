"use strict";
const A=require("node:assert/strict");
const {phaseTwoPieces}=require("./f321-phase-two-pieces.cjs");
const {fullStep,checkRoute}=require("./f321-backward-reset.cjs");
const {prepared,rootAncestry}=require("./f321-affine-ancestry.cjs");
function format(x){return JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);}
function summarize(a){
 return phaseTwoPieces(a).map(({kind,d,dd,len})=>({kind,first:d,step:dd,count:len+1n}));
}
function audit(){
 let inputs=0n,compared=0,seen=0,far=0,middle=0,aliasesSeven=0,aliasesNine=0,checkedLines=0;
 for(let a=0n;a<=2400n;a++){
  let U=a+2n,k=0n;while(U%4n===0n){U/=4n;k++;}
  if(!k||U<=1n||U%2n!==1n)continue;
  const P=phaseTwoPieces(a), list=new Map();
  for(const s of P)for(let i=0n;i<=s.len;i++){
   const u=s.a+i*s.da,v=s.d+i*s.dd;
   A.deepEqual(checkRoute(u,v,s.word),[a,2n]);
   A(!list.has(v));list.set(v,s.kind);inputs++;
  }
  for(let z=1n;z<=2n*a+1n;z+=6n){
   let p=U+z,d=z,word="";
   for(let j=0n;j<k+1n;j++){
    const s=fullStep(p,d);if(!s)break;
    [p,d]=s;word+=s[2];
   }
   const expectedPrefix="H"+"F".repeat(Number(k-1n));
   const last=word.at(-1);
   const target=word.startsWith(expectedPrefix)&&(last==="M"||last==="F")&&p===a&&d===2n;
   A.equal(list.get(z),target?last:undefined);
   compared++;
  }
 }
 let a=1n,d=1n,run=[];
 for(let i=0;i<2000000;i++){
  if(d>2n&&d%6n===1n&&a>=d&&(a-d)%8n===1n){
   A(d%8n===3n||d%8n===5n);
   checkedLines++;
  }
  const t=fullStep(a,d);A(t);run.push({a,d,c:t[2]});if(run.length>128)run.shift();
  [a,d]=t;
  if(d!==2n)continue;
  const found=phaseTwoPieces(a).find(s=>{
   if(s.kind!==t[2]||s.word.length>run.length)return false;
   const q=run.at(-s.word.length),eq=run.slice(-s.word.length).map(x=>x.c).join("")===s.word;
   if(!eq)return false;
   if(s.len===0n)return q.a===s.a&&q.d===s.d;
   const n=q.d-s.d;
   return n>=0n&&n%6n===0n&&n/6n<=s.len&&q.a===s.a+n;
  });
  A(found);
  seen++;if(found.kind==="F")far++;else middle++;
  if(a%192n===126n&&(a+2n)%256n===64n)aliasesSeven++;
  if(a%192n===130n)aliasesNine++;
 }
 A.deepEqual(summarize(26n),[{kind:"F",first:7n,step:0n,count:1n}]);
 A.deepEqual(summarize(18n),[{kind:"M",first:1n,step:6n,count:1n}]);
 let baseline=0,compact=0,examples=0;
 for(let a=0n;a<=1680n;a++){
  const g=rootAncestry(a,2n),s=rootAncestry(a,2n,{phaseTwo:true});
  A(g.complete&&s.complete);A.equal(s.root,g.root);
  baseline+=g.popped;compact+=s.popped;examples++;
 }
 const preparedProfiles=[];
 for(const row of [[1,7,2,174,384],[3,9,2,20892,32256]])for(let j=0n;j<4n;j++){
  const t=prepared(row,j),pieces=summarize(t.a);
  const allowFar=row[1]===7&&j%2n===1n;
  A.equal(t.a%192n,row[1]===7?126n:130n);
  if(row[1]===7&&!allowFar)A.equal((t.a+2n)%256n,64n);
  A.equal(pieces.some(x=>x.kind==="F"),allowFar);
  A.equal(pieces.some(x=>x.kind==="M"),true);
  const refined=phaseTwoPieces(t.a,"",true);
  if(row[1]===9){
   A.equal((t.a+2n)%32n,4n);
   A.equal(refined.length,2);
   A(refined.every(p=>p.kind==="M"&&p.dd===24n&&[13n,19n].includes(p.d%24n)));
  }
  preparedProfiles.push({h:Number(t.h),family:row[1],allowFar,refinedPieces:refined.length});
 }
 console.log(format({model:"F321 counter model, no blank verdict",inputs,compared,
  authenticTwoMillionSteps:{phaseTwo:seen,middle,far,aliasesSeven,aliasesNine,checkedLines},
  reverseSearchComparison:{examples,baseline,compact},preparedProfiles}));
}
if(require.main===module)audit();
