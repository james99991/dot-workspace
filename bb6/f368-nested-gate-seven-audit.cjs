const Q=require("node:assert/strict"),g=require("./f368-fatal-product-graph.cjs").graph();
const {nfa,determinize,product,complement,image,widen,reverseDFA,directImage,singleton}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord,accept,decoder}=require("./f368-outer-preimage.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const cap=60000,alph="01#",seed="101#0",and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q)),or=(a,b)=>minimize(product(a,b,(p,q)=>p||q)),minus=(a,b)=>and(a,complement(b));
function padded(d){
 const n=nfa(cap),s=n.id();d.t.forEach(()=>n.id());n.edge(s,"0",s);n.edge(s,"",1);
 const end=n.id();n.a[end]=true;n.edge(end,"0",end);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>n.edge(p+1,alph[b],q+1));if(d.a[p])n.edge(p+1,"",end);});return minimize(determinize(n,[s],cap));
}
let base=g.allow;
for(const f of ["extended-fatal-guard","framed-connector-guard","late-double-k-framed-guard","trailing-parametric-guard","pure-pair-left10-guard","phase-parser-guard","phase-paired-cut-guard"])base=minus(base,padded(require("./f368-"+f+".json")));

const P="101",A="01",K="011101",M="011",rev=w=>[...w].reverse().join("");
const n=nfa(cap),s=n.id(),e=n.id();n.edge(s,rev(P+M+K.repeat(7))+"#0"+P+A+P+A,e);n.a[e]=true;
const target=and(base,minimize(determinize(n,[s],cap)));
let guard=target,layer=target,stats=[],closed=false;
for(let i=0;i<30;i++){
 const p=exactPre(layer,base,cap).dfa,f=minus(p,guard);
 stats.push([layer.t.length,p.t.length,f.t.length]);
 if(commonWord(f,base)===null){closed=true;break;}
 guard=or(guard,f);layer=f;
}
Q(closed);
const bad=padded(guard),safe=minus(base,bad);
Q(accept(safe,seed));Q.equal(commonWord(target,safe),null);
// Independent reachable product, without determinizing an output image.
let rows=[],idx=new Map();function id(v){const k=v.join();if(!idx.has(k)){idx.set(k,rows.length);rows.push(v);}}
const rd=(q,w)=>w.reduce((s,b)=>bad.t[s][b],q);
for(const [q,pre] of g.entries)id([q,0,rd(0,pre)]);
let finals=0,edges=0,skip=0;
for(const [q,p,r] of rows){
 if(!safe.a[p]&&safe.t[p].every(v=>v===p)){skip++;continue;}
 if(g.final[q]&&safe.a[p]){Q(!bad.a[rd(r,g.final[q])]);finals++;}
 for(const [b,t,w] of g.edges[q]){id([t,safe.t[p][b],rd(r,w)]);edges++;}
}
console.error(JSON.stringify({base:base.t.length,guard:guard.t.length,bad:bad.t.length,safe:safe.t.length,rows:rows.length,finals,edges,skip,stats}));
if(process.argv[2]==="json")console.log(JSON.stringify(guard));

