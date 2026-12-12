"use strict";
const A=require("node:assert/strict");
const {ALPH,init,advance,finish,minimize}=require("./f368-outer-preimage.cjs");
const {nfa,determinize,product,qualifiedTagged}=require("./f368-regular-quotient.cjs");
const bad=require("./f368-fatal-family-certificate.json").dfa;
function padded(d,cap=30000){
 const n=nfa(cap*4),root=n.id();d.t.forEach(()=>n.id());
 n.edge(root,"0",root);n.edge(root,"",1);
 const end=n.id();n.a[end]=true;n.edge(end,"0",end);
 for(const [p,row] of d.t.entries()){
  for(const [b,q] of row.entries())n.edge(p+1,ALPH[b],q+1);
  if(d.a[p])n.edge(p+1,"",end);
 }
 return minimize(determinize(n,[root],cap));
}
function graph(){
 const cap=90000,dom=qualifiedTagged(cap),allow=minimize(product(dom,bad,(a,b)=>a&&!b)),out=padded(bad);
 const states=[],lookup=new Map(),edges=[],final=[];
 const code=w=>[...w].map(b=>ALPH.indexOf(b));
 function idState(v){const k=JSON.stringify(v);if(!lookup.has(k)){lookup.set(k,states.length);states.push(v);}return lookup.get(k);}
 let start=[[init,""]];
 for(let i=0;i<2;i++)start=start.flatMap(([p,w])=>advance(p,"0").map(([q,u])=>[q,w+u]));
 const entries=start.filter(([v])=>v[3]!=="H").map(([v,w])=>[idState(v),code(w)]);
 for(const [p,v] of states.entries()){
  const f=finish(v);
  final[p]=f&&!f.hit?code(f.out):null;
  edges[p]=ALPH.flatMap((b,i)=>advance(v,b).filter(([u])=>u[3]!=="H").map(([u,w])=>[i,idState(u),code(w)]));
 }
 const read=(d,q,w)=>w.reduce((s,b)=>d.t[s][b],q);
 const rows=[],index=new Map();
 function row(v){
  const k=v.join(",");
  if(!index.has(k)){index.set(k,rows.length);rows.push({v,kids:null});}
  return index.get(k);
 }
 const roots=entries.map(([a,w])=>row([a,0,read(out,0,w)]));
 for(const r of rows){
  const [a,p,q]=r.v;
  if(final[a]&&allow.a[p]) A(!out.a[read(out,q,final[a])]);
  r.kids=edges[a].map(([b,a2,w])=>row([a2,allow.t[p][b],read(out,q,w)]));
 }
 return {allow,out,entries,edges,final,roots,rows,states};
}
if(require.main===module){
 let g=graph();
 console.log(JSON.stringify({input:g.allow.t.length,output:g.out.t.length,transducer:g.edges.length,entries:g.entries.length,rows:g.rows.length,edges:g.rows.reduce((x,r)=>x+r.kids.length,0)}));
}
module.exports={graph};
