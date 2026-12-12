"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const {exactPre}=require("./f368-success-preimage.cjs");
const {image,product,complement,nfa,determinize}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord}=require("./f368-outer-preimage.cjs");
const cap=60000;
const uni=(a,b)=>minimize(product(a,b,(p,q)=>p||q));
const read=(d,q,w)=>w.reduce((s,v)=>d.t[s][v],q);
function padded(d){
 const a=nfa(cap*4),s=a.id();d.t.forEach(()=>a.id());a.edge(s,"0",s);a.edge(s,"",1);
 const f=a.id();a.a[f]=true;a.edge(f,"0",f);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>a.edge(p+1,"01#"[b],q+1));if(d.a[p])a.edge(p+1,"",f);});
 return minimize(determinize(a,[s],cap));
}
const drop=(d,f)=>minimize(product(d,padded(require("./f368-"+f+".json")),(a,b)=>a&&!b));
const base=["extended-fatal-guard","framed-connector-guard","late-double-k-framed-guard","trailing-parametric-guard","pure-pair-left10-guard","phase-parser-guard"].reduce(drop,g.allow);
const guard=padded(require("./f368-phase-paired-cut-guard.json"));
const safe=minimize(product(base,guard,(a,b)=>a&&!b));
A.deepEqual(safe.t[1],[1,1,1]);A(!safe.a[1]);
A.equal(guard.t[0][0],0);A(guard.a.every((b,q)=>!b||guard.a[guard.t[q][0]]));
const P="101",Aword="01",K="011101",B="010101",J="000101";
const rev=w=>[...w].reverse().map(Number);
const p=[read(safe,0,rev(Aword))];
for(const q of p)for(const w of [K,B]){
 const dest=read(safe,q,rev(w));if(!p.includes(dest))p.push(dest);
}
const end=[...rev(P),2,0,...[...P+J+Aword+P].map(Number)];
const initials=[...new Set(p.map(q=>read(safe,q,end)))];
const alive=[...initials];
for(const q of alive)for(const b of [0,1]){
 const t=safe.t[q][b];if(!alive.includes(t))alive.push(t);
}
const rej=[];
function add(t){if(!rej.includes(t))rej.push(t);}
for(const q of alive)for(let i=0;i<16;i++){
 if(i===5)continue;
 const tail=i.toString(2).padStart(4,"0").split("").map(Number);
 // Only canonical words with last bit 1 matter.
 if(tail[3]) add(read(safe,q,tail));
}
for(const q of initials)for(const w of ["","1","11","001","011","101","111"])
 add(read(safe,q,[...w].map(Number)));
for(const q of rej){add(safe.t[q][0]);}
A(rej.every(q=>!safe.a[q]));
console.log(JSON.stringify({initials,alive,rej,p,end}));
