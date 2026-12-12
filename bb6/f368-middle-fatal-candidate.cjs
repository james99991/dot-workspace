"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const {exactPre}=require("./f368-success-preimage.cjs");
const {image,product,complement,nfa,determinize,singleton,directImage,widen}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord,accept,decoder}=require("./f368-outer-preimage.cjs");
const cap=35000;
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q));
const or=(a,b)=>minimize(product(a,b,(p,q)=>p||q));
const minus=(a,b)=>and(a,complement(b));
const rev=(w)=>[...w].reverse().join("");
function padded(d){
 const a=nfa(cap),s=a.id();d.t.forEach(()=>a.id());a.edge(s,"0",s);a.edge(s,"",1);
 const e=a.id();a.a[e]=true;a.edge(e,"0",e);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>a.edge(p+1,"01#"[b],q+1));if(d.a[p])a.edge(p+1,"",e);});
 return minimize(determinize(a,[s],cap));
}
let dom=g.allow;
for(const f of ['extended-fatal-guard','framed-connector-guard','separator-j6-candidate','left101-canonical'])
 dom=minus(dom,padded(require('./f368-'+f+'.json')));
function family(which){
 const a=nfa(cap),s=a.id(),tail=a.id(),data=a.id(),out=a.id();
 for(const [j,h] of [[0,3],[1,6]]) {
 const t=a.id();a.edge(s,rev('01'.repeat(j)),t);a.edge(t,rev('01'.repeat(h)),t);a.edge(t,'101'+rev('0101'),tail);
 }
 a.edge(tail,rev('01'.repeat(3)),tail);
 if(which==='single')a.edge(tail,rev('10101110101011')+'#0',out);
 if(which==='double'){a.edge(tail,'',data);a.edge(data,rev('011101'),data);a.edge(data,rev('1010111010101110101')+'#0',out);}
 a.a[out]=true;
 return minimize(determinize(a,[s],cap));
}
const ex=rev('10101110101011010110101010101010101')+'#0';
A(accept(dom,ex)); const dest=directImage(ex); A(accept(family('single'),ex)); console.error({ex:decoder(ex),dest:dest&&decoder(dest)});
{
  const v=and(dom,family('single'));
  A(!accept(v,'101#0')); A(accept(v,ex));
  const pad=padded(v), refined=minus(dom,pad);
  A.equal(commonWord(and(dom,exactPre(v,dom,cap).dfa),dom),null);
  A.equal(commonWord(image(refined,cap),pad),null);
  console.log(JSON.stringify(v)); process.exit(0);
}
