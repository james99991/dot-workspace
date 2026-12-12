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
const n=nfa(cap),root=n.id(),end=n.id();
n.edge(root,"101010",root);
n.edge(root,"10101#00110101",end);n.a[end]=true;
const ray=minimize(determinize(n,[root],cap));
const target=and(dom,ray);
const one=exactPre(target,dom,cap).dfa;
const guard=or(target,one),bad=padded(guard),safe=minus(dom,bad);
A(accept(safe,seed));
A.equal(commonWord(and(dom,ray),safe),null);
A.equal(commonWord(exactPre(guard,dom,cap).dfa,complement(bad)),null);
A.equal(commonWord(image(safe,cap),bad),null);
A.equal(commonWord(exactPre(minus(one,target),dom,cap).dfa,complement(bad)),null);
console.log(JSON.stringify({base:dom.t.length,ray:target.t.length,first:minus(one,target).t.length,guard:guard.t.length,padded:bad.t.length,safe:safe.t.length}));
