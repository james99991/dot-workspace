"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const {exactPre}=require("./f368-success-preimage.cjs");
const {image,product,complement,nfa,determinize}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord,accept,decoder}=require("./f368-outer-preimage.cjs");
const cap=60000;
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q));
const or=(a,b)=>minimize(product(a,b,(p,q)=>p||q));
const minus=(a,b)=>and(a,complement(b));
function padded(d){
 const a=nfa(cap),s=a.id();d.t.forEach(()=>a.id());a.edge(s,"0",s);a.edge(s,"",1);
 const e=a.id();a.a[e]=true;a.edge(e,"0",e);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>a.edge(p+1,"01#"[b],q+1));if(d.a[p])a.edge(p+1,"",e);});
 return minimize(determinize(a,[s],cap));
}
let dom=g.allow;
for(const f of ['extended-fatal-guard','framed-connector-guard','separator-j6-candidate'])
 dom=minus(dom,padded(require('./f368-'+f+'.json')));



const seed='101#0';

function rect(x,L,R,rightFree=true){
 const a=nfa(cap),s=a.id(),e=a.id();
 for(const b of '01'){if(rightFree)a.edge(s,b,s);a.edge(e,b,e);}
 a.edge(s,[...R].reverse().join('')+'#'+x+L,e);a.a[e]=true;
 return minimize(determinize(a,[s],cap));
}
const fresh=require('./f368-short-halt-literal-guard.json');
const safe=minus(minus(dom,padded(fresh)),padded(require("./f368-long19-fixed-right-guard.json")));

const x=process.argv[2]||'0', l=process.argv[3], r=process.argv[4], mode=process.argv[5]||'prefix';
let q=rect(x,l,r,mode!=='exact');
if(mode!=='exact'&&r.endsWith('0')){
 let j=r;
 while(j.endsWith('0')){j=j.slice(0,-1);q=or(q,rect(x,l,j,false));}
}
let gate=and(safe,q),seen=gate;
A(!accept(seen,seed));
console.error(JSON.stringify({l,r,mode,start:gate.t.length,w:decoder(commonWord(seen,safe)||seed)}));
for(let d=0;d<12;d++){
 const p=and(safe,exactPre(gate,safe,cap).dfa), v=minus(p,seen);
 const witness=commonWord(v,safe);
 console.error(JSON.stringify({d,frontier:v.t.length,w:witness&&decoder(witness)}));
 A(!accept(v,seed));
 if(!witness){
  const norm=padded(seen);
  A.equal(commonWord(exactPre(seen,safe,cap).dfa,complement(norm)),null);
  A.equal(commonWord(image(minus(safe,norm),cap),norm),null);
  console.error(JSON.stringify({excluded:seen.t.length}));
  console.log(JSON.stringify(seen));process.exit(0);
 }
 seen=or(seen,v);gate=v;
}
throw Error("no closure");
