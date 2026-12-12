"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const {exactPre}=require("./f368-success-preimage.cjs");
const {image,product,complement,nfa,determinize}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord}=require("./f368-outer-preimage.cjs");
const cap=60000,safe=g.allow,alph="01#";
const read=(d,q,w)=>w.reduce((s,v)=>d.t[s][v],q);
A.deepEqual(safe.t[1],[1,1,1]);A(!safe.a[1]);



const cons=(make)=>{
 const rows=[],index=new Map();
 function id(v){
  const k=v.join(",");
  if(!index.has(k)){index.set(k,rows.length);rows.push({v,kids:null});}
  return index.get(k);
 }
 const roots=make(id,rows);
 return {rows,roots};
};
function project(d,k,kind){
 const n=nfa(cap*2), todo=[], cache=new Map();
 const prev=d.t.map(()=>[]), live=new Set(), queue=[];
 d.t.forEach((v,p)=>[v[0],v[1]].forEach(q=>prev[q].push(p)));
 d.a.forEach((v,p)=>{if(v){live.add(p);queue.push(p);}});
 for(const q of queue)for(const p of prev[q])if(!live.has(p)){live.add(p);queue.push(p);}
 const tail=n.id();n.a[tail]=true;for(const b of "01")n.edge(tail,b,tail);
 function id(q,j){
  const key=q+","+j;
  if(!cache.has(key)){cache.set(key,n.id());todo.push([q,j,cache.get(key)]);}
  return cache.get(key);
 }
 const root=id(0,-2);
 for(const [q,j,v] of todo){
  if(j===-2){for(const [x,b] of [...alph].entries())n.edge(v,b,id(d.t[q][x],x===2?-1:-2));}
  else if(j===-1){for(const [x,b] of [..."01"].entries())n.edge(v,b,id(d.t[q][x],0));}
  else if(j===k){if(live.has(q))n.edge(v,"",tail);}
  else {if(d.a[q])n.a[v]=true;for(const [x,b] of [..."01"].entries())n.edge(v,b,id(d.t[q][x],j+1));}
 }
 return minimize(determinize(n,[root],cap));
}
function padded(d){
 const n=nfa(cap*2),s=n.id();
 d.t.forEach(()=>n.id());n.edge(s,"0",s);n.edge(s,"",1);
 const end=n.id();n.a[end]=true;n.edge(end,"0",end);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>n.edge(p+1,"01#"[b],q+1));if(d.a[p])n.edge(p+1,"",end);});
 return minimize(determinize(n,[s],cap));
}
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q));
const or=(a,b)=>minimize(product(a,b,(p,q)=>p||q));
const {singleton}=require("./f368-regular-quotient.cjs");
const seed=singleton("101#0"), out=image(safe,cap);
const query=and(project(safe,0),complement(project(or(out,seed),0)));
const target=padded(query);
A.equal(target.t[0][0],0);
A(target.a.every((v,p)=>!v||target.a[target.t[p][0]]));
const rows=cons((id,rows)=>{
 const starts=g.entries.map(([s,w])=>id([s,0,read(target,0,w)]));
 for(const r of rows){
   const [s,q,p]=r.v;
   if(q===1){r.kids=[];continue;}
   if(g.final[s]&&safe.a[q])A(!target.a[read(target,p,g.final[s])]);
   r.kids=g.edges[s].map(([x,s2,w])=>id([s2,safe.t[q][x],read(target,p,w)]));
 }
 return starts;
});
A.equal(commonWord(exactPre(query,safe,cap).dfa,safe),null);
A.equal(commonWord(out,target),null);
A.equal(commonWord(seed,target),null);
if(process.argv[2]==="dfa"){console.log(JSON.stringify(target));process.exit(0);}
if(process.argv[2]==="audit"){console.log(JSON.stringify({query:query.t.length,padded:target.t.length,rows:rows.rows.length,edges:rows.rows.reduce((n,r)=>n+r.kids.length,0)}));process.exit(0);}
const list=(xs,f=String)=>"["+xs.map(f).join(",")+"]",array=(xs,f=String)=>"#"+list(xs,f),
 tuple=(...a)=>"⟨"+a.join(",")+"⟩";
const shard=(v,f=String)=>array(Array.from({length:Math.ceil(v.length/32)},(_,i)=>v.slice(32*i,32*i+32)),b=>array(b,f));
const dfa=(d)=>"pack "+d.t.length+" "+shard(d.t,v=>array(v))+" "+shard(d.a);
function dfaDefs(name,d) {
 const rows=Array.from({length:Math.ceil(d.t.length/32)},(_,i)=>d.t.slice(32*i,32*i+32));
 const acc=Array.from({length:Math.ceil(d.a.length/32)},(_,i)=>d.a.slice(32*i,32*i+32));
 const a=rows.map((r,i)=>"private def "+name+"Block"+i+" : Array (Array Nat) := "+array(r,v=>array(v)));
 const b=acc.map((r,i)=>"private def "+name+"Accept"+i+" : Array Bool := "+array(r));
 return [...a,...b,"def "+name+" : CompactDFA := pack "+d.t.length+" "+
  array(rows.map((_,i)=>name+"Block"+i))+" "+array(acc.map((_,i)=>name+"Accept"+i))].join("\n");
}
const row=(r)=>tuple(tuple(...r.v),list(r.kids));
function tableProof(tag,s,check){
 const slices=Array.from({length:Math.ceil(s.rows.length/24)},(_,i)=>[24*i,Math.min(24,s.rows.length-24*i)]);
 const chunks=slices.map(([a,n],i)=>"private theorem "+tag+"Slice"+i+" :\n    (List.range' "+a+" "+n+").all ("+check+" "+tag+"Rows)=true := by decide").join("\n\n");
 const joins=[];
 function merge(lo,hi) {
  if(hi-lo===1)return tag+"Slice"+lo;
  const mid=(lo+hi)>>1, l=merge(lo,mid),r=merge(mid,hi);
  const a=slices[lo][0], split=slices[mid][0], end=slices[hi-1][0]+slices[hi-1][1], name=tag+"Join"+lo+"_"+hi;
  joins.push("private theorem "+name+" : (List.range' "+a+" "+(end-a)+").all ("+check+" "+tag+"Rows)=true := @mergeChecks ("+check+" "+tag+"Rows) "+a+" "+(split-a)+" "+(end-split)+" "+l+" "+r);
  return name;
 }
 const whole=merge(0,slices.length);
 const blocks=Array.from({length:Math.ceil(s.rows.length/64)},(_,i)=>s.rows.slice(i*64,i*64+64));
 function join(v){if(v.length===1)return v[0]; const cut=Math.floor(v.length/2);return "("+join(v.slice(0,cut))+" ++ "+join(v.slice(cut))+")";}
 const data=blocks.map((b,i)=>"private def "+tag+"Data"+i+" : Array Row := "+array(b,row)).join("\n");
 return data+"\n\ndef "+tag+"Rows : Rows := "+tuple(s.rows.length,array(blocks.map((_,i)=>tag+"Data"+i)))+"\n\n"+chunks+
 "\n\n"+joins.join("\n\n")+
 "\n\nprivate theorem "+tag+"Checked : (List.range "+tag+"Rows.size).all ("+check+" "+tag+"Rows)=true := by\n"+
 "  rw [List.range_eq_range']\n  exact "+whole+"\n";
}
const header=[
"import F368CompactProduct","import F368FatalProductCertificate","",
"namespace BB6.F368.RightMarginalCertificate",
"open BB6.F368.FiniteProduct (Row Model Follows)",
"open BB6.F368.CompactProduct",
"open BB6.F368.FatalProductCertificate (allowed model)",
"def safe := asCompact allowed",
"set_option maxHeartbeats 9000000","set_option maxRecDepth 12000","",
"private theorem mergeChecks {p : Nat → Bool} {s m n : Nat}",
"    (L : (List.range' s m).all p = true) (R : (List.range' (s + m) n).all p = true) :",
"    (List.range' s (m+n)).all p = true := by",
"  rw [← List.range'_append_1, List.all_append, L, R]",
"  rfl","",
"def targetSize : Nat := "+target.t.length,dfaDefs("target",target),tableProof("noPK",rows,"prunedRow safe target model"),
"def roots : List Nat := "+list(rows.roots),
"private theorem rootsChecked : zipped noPKRows model.entries roots (start target)=true := by decide",
"private theorem sink (b : Nat) (H : b∈[0,1,2]) : safe.next 1 b=1 := by",
"  simp at H",
"  rcases H with rfl|rfl|rfl <;> rfl",
"theorem noMarginalOutput {s t : Nat} {pre ins outs after : List Nat}",
"    (entry : (s,pre)∈model.entries) (path : Follows model s ins outs t)",
"    (exit : model.exits.getD t none=some after)",
"    (alpha : ∀ b∈ins,b∈[0,1,2]) (root : safe.accept (safe.read 0 ins)=true) :",
"    target.accept (target.read 0 (pre++outs++after))=false :=",
"  prunedModelExclusion (by unfold prunedCheck; rw [rootsChecked,noPKChecked]; rfl) sink rfl",
"    entry path exit alpha root",
"theorem padRoot : target.next 0 0=0 := by decide",
"theorem padEnd : (List.range targetSize).all",
"    (fun q => !target.accept q || target.accept (target.next q 0))=true := by decide",
"theorem targetOutside {q : Nat} (H : ¬q<targetSize) : target.accept q=false := packedReject H",
"#print axioms noMarginalOutput",
"end BB6.F368.RightMarginalCertificate"];
console.log(header.join("\n"));
