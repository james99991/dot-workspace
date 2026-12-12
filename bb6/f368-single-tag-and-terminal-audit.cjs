const Q=require("node:assert/strict"),g=require("./f368-fatal-product-graph.cjs").graph();
const {nfa,determinize,product,complement,image}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord,accept,decoder,specialize}=require("./f368-outer-preimage.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const cap=60000,alph="01#",seed="101#0",and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q)),or=(a,b)=>minimize(product(a,b,(p,q)=>p||q)),minus=(a,b)=>and(a,complement(b));
function padded(d){
 const n=nfa(cap),s=n.id();d.t.forEach(()=>n.id());n.edge(s,"0",s);n.edge(s,"",1);
 const end=n.id();n.a[end]=true;n.edge(end,"0",end);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>n.edge(p+1,alph[b],q+1));if(d.a[p])n.edge(p+1,"",end);});return minimize(determinize(n,[s],cap));
}
let base=g.allow;
for(const f of ["extended-fatal-guard","framed-connector-guard","late-double-k-framed-guard","trailing-parametric-guard","pure-pair-left10-guard"])base=minus(base,padded(require("./f368-"+f+".json")));
function target(L,mode="full",lim=0){
 const n=nfa(cap),a=[n.id(),n.id(),n.id(),n.id()],r=n.id(),e=n.id();
 if(mode==="full"){
  for(const [p,q] of [[0,1],[1,2],[2,0],[3,3]])n.edge(a[p],"10",a[q]);
  for(const [p,q] of [[1,3],[2,2],[3,1]])n.edge(a[p],"101110",a[q]);
 }else{
  n.edge(a[1],"10",a[2]);n.edge(a[2],"101110",a[2]);
  if(mode==="singleMixed") n.edge(a[2],"101010",a[2]);
  if(mode==="leadMixed") {
   n.edge(a[2],"101010",a[2]);
   n.edge(a[2],"101110",a[3]);n.edge(a[3],"101110",a[3]);
  }
 }
 if(mode==="leadMixed")n.edge(a[3],"101#0"+L,e);
 n.edge(a[2],"101#0"+L,e);n.a[e]=true;
 if(lim===-1)for(const b of "01")n.edge(e,b,e);
 else {let q=e;for(let i=L.length;i<lim;i++){const p=n.id();for(const b of "01")n.edge(q,b,p);n.a[p]=true;q=p;}}
 return minimize(determinize(n,[a[1]],cap));
}
const raw=require("./f368-stop-graph.json"),n=nfa(cap);
raw.t.forEach(()=>n.id());raw.t.forEach((v,p)=>v.forEach((qs,b)=>qs.forEach(q=>n.edge(p,alph[b],q))));raw.a.forEach((yes,p)=>n.a[p]=yes);
const stop=minimize(determinize(n,raw.roots,cap));

const item=and(base,target("011","singleMixed",10));
const leading=and(base,target("011","leadMixed",10));
Q.equal(commonWord(item,complement(leading)),null);
const ray=and(base,target("011","ray",10));
Q.equal(commonWord(item,complement(stop)),null);
const layer1=or(item,exactPre(item,base,cap).dfa);

const single=or(layer1,exactPre(layer1,base,cap).dfa);
const d2=minus(base,padded(single));
const z=nfa(cap),r=z.id(),k=z.id(),e=z.id();
z.edge(r,"101110101110",k);
z.edge(k,"101010",k);
z.edge(k,"10101#00110101",e);z.a[e]=true;
const term=and(d2,minimize(determinize(z,[r],cap)));
const t1=or(term,exactPre(term,d2,cap).dfa);
const tg=or(t1,exactPre(t1,d2,cap).dfa);
Q.equal(commonWord(exactPre(tg,d2,cap).dfa,complement(padded(tg))),null);
const guard=or(single,tg),bad=padded(guard),safe=minus(base,bad);
Q.equal(commonWord(term,safe),null);
Q(accept(safe,seed));Q.equal(commonWord(item,safe),null);
Q.equal(commonWord(exactPre(guard,base,cap).dfa,complement(bad)),null);
Q.equal(commonWord(image(safe,cap),bad),null);
let rows=[],idx=new Map();function id(v){const k=v.join();if(!idx.has(k)){idx.set(k,rows.length);rows.push(v);}}
const rd=(q,w)=>w.reduce((s,b)=>bad.t[s][b],q);
for(const [q,pre] of g.entries)id([q,0,rd(0,pre)]);
let finals=0,edges=0,skip=0;
for(const [q,p,r] of rows){
 if(!safe.a[p]&&safe.t[p].every(v=>v===p)){skip++;continue;}
 if(g.final[q]&&safe.a[p]){Q(!bad.a[rd(r,g.final[q])]);finals++;}
 for(const [b,t,w] of g.edges[q]){id([t,safe.t[p][b],rd(r,w)]);edges++;}
}
const outside=and(and(safe,target("011","full",10)),complement(item));
const fmt=w=>w===null?null:decoder(w);
console.error(JSON.stringify({base:base.t.length,term:term.t.length,termGuard:tg.t.length,item:item.t.length,layer1:layer1.t.length,guard:guard.t.length,bad:bad.t.length,safe:safe.t.length,rows,finals,edges,skip,beyondRay:fmt(commonWord(item,complement(ray))),fullParserStillOpen:fmt(commonWord(outside,safe))},(k,v)=>k==="rows"?v.length:v));
if(process.argv[2]==="json")console.log(JSON.stringify(guard));

