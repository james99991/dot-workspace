"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const {nfa,determinize,product,complement,image}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord,accept}=require("./f368-outer-preimage.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const cap=60000,alph="01#",seed="101#0";
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q));
const or=(a,b)=>minimize(product(a,b,(p,q)=>p||q));
const minus=(a,b)=>and(a,complement(b));
function padded(d){
 const n=nfa(cap),s=n.id();d.t.forEach(()=>n.id());n.edge(s,"0",s);n.edge(s,"",1);
 const end=n.id();n.a[end]=true;n.edge(end,"0",end);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>n.edge(p+1,alph[b],q+1));if(d.a[p])n.edge(p+1,"",end);});
 return minimize(determinize(n,[s],cap));
}
let dom=g.allow;
for(const f of ["extended-fatal-guard","framed-connector-guard","late-double-k-framed-guard","trailing-parametric-guard"])
 dom=minus(dom,padded(require("./f368-"+f+".json")));
function ray(withK,limit=0){
 const n=nfa(cap),s=n.id(),odd=n.id(),e=n.id();
 n.edge(s,"101010",s);
 if(withK){n.edge(odd,"101010",odd);n.edge(s,"101110",odd);n.edge(odd,"101110",s);}
 if(limit){
   n.edge(s,"10101#0011",e);
   let q=e;for(let i=3;i<limit;i++){const p=n.id();n.edge(q,"0",p);n.edge(q,"1",p);n.a[p]=true;q=p;}
 }else for(const w of ["01101","011001"])n.edge(s,"10101#0"+w,e);
 n.a[e]=true;
 return minimize(determinize(n,[s],cap));
}
const target=and(dom,ray(false,10));
const pre=exactPre(target,dom,cap).dfa;
const guard=or(target,pre),bad=padded(guard),safe=minus(dom,bad);
A(accept(safe,seed));
A.equal(commonWord(target,safe),null);
A.equal(commonWord(exactPre(guard,dom,cap).dfa,complement(bad)),null);
A.equal(commonWord(image(safe,cap),bad),null);
const rows=[],idx=new Map();
function id(v){const k=v.join();if(!idx.has(k)){idx.set(k,rows.length);rows.push(v);}}
const rd=(q,w)=>w.reduce((s,b)=>bad.t[s][b],q);
for(const [q,pre] of g.entries)id([q,0,rd(0,pre)]);
let finals=0,edges=0,skip=0;
for(const [q,p,r] of rows){
 if(!safe.a[p]&&safe.t[p].every(v=>v===p)){skip++;continue;}
 if(g.final[q]&&safe.a[p]){A(!bad.a[rd(r,g.final[q])]);finals++;}
 for(const [b,t,w] of g.edges[q]){id([t,safe.t[p][b],rd(r,w)]);edges++;}
}
console.error(JSON.stringify({base:dom.t.length,target:target.t.length,pre:pre.t.length,guard:guard.t.length,bad:bad.t.length,safe:safe.t.length,rows:rows.length,finals,edges,skip}));
if(process.argv[2]==="json")console.log(JSON.stringify(guard));
