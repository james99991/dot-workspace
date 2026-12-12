"use strict";
const A=require("node:assert/strict");
const {graph}=require("./f368-fatal-product-graph.cjs");
const {ALPH,minimize,specialize,commonWord}=require("./f368-outer-preimage.cjs");
const {image,product,complement}=require("./f368-regular-quotient.cjs");

const cap=Number(process.argv[2]??30000), limit=Number(process.argv[3]??12);
const allow=graph().allow;
const halt=minimize(specialize({t:[[0,0,0]],a:[false]},cap));
function shortest(d){
 const todo=[[0,""]],seen=new Set();
 for(const [p,w] of todo){
  if(seen.has(p))continue;
  seen.add(p);
  if(d.a[p])return w;
  for(let b=0;b<3;b++)todo.push([d.t[p][b],w+ALPH[b]]);
 }
 return null;
}
let d=allow;
for(let i=0;i<limit;i++){
 const residual=shortest(minimize(product(d,halt,(a,b)=>a&&b)));
 console.log(JSON.stringify({i,states:d.t.length,residual,encodedLength:residual?.length??null}));
 if(residual===null)break;
 try{
  const e=image(d,cap);
  A.equal(commonWord(e,complement(d)),null);
  if(commonWord(d,complement(e))===null){console.log(JSON.stringify({stable:true,state:e.t.length}));break;}
  d=e;
 }catch(e){if(!String(e.message).endsWith(" cap"))throw e;console.log(JSON.stringify({next:i+1,error:e.message}));break;}
}
