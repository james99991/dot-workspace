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
const base=["extended-fatal-guard","framed-connector-guard","late-double-k-framed-guard","trailing-parametric-guard","pure-pair-left10-guard"].reduce(drop,g.allow);
const guard=padded(require("./f368-phase-parser-guard.json"));
const safe=minimize(product(base,guard,(a,b)=>a&&!b));
A.deepEqual(safe.t[1],[1,1,1]);A(!safe.a[1]);
A.equal(guard.t[0][0],0);A(guard.a.every((b,q)=>!b||guard.a[guard.t[q][0]]));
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
const rows=cons((id,rows)=>{
 const starts=g.entries.map(([s,w])=>id([s,0,read(guard,0,w)]));
 for(const r of rows){
   const [s,q,p]=r.v;
   if(q===1){r.kids=[];continue;}
   if(g.final[s]&&safe.a[q])A(!guard.a[read(guard,p,g.final[s])]);
   r.kids=g.edges[s].map(([x,s2,w])=>id([s2,safe.t[q][x],read(guard,p,w)]));
 }
 return starts;
});
const agree=cons((id,rows)=>{
 const starts=[id([0,0,0])];
 for(const r of rows){
  const [q,p,s]=r.v;A.equal(safe.a[q],base.a[p]&&!guard.a[s]);
  r.kids=[0,1,2].map(x=>id([safe.t[q][x],base.t[p][x],guard.t[s][x]]));
 }
 return starts;
});
A.equal(commonWord(image(safe,cap),guard),null);
const B=[1,0,1,0,1,0], K=[1,0,1,1,1,0], P=[1,0,1];
const prefixes=[read(safe,0,[1,0])];
for(const q of prefixes) for(const w of [B,K]) {
 const t=read(safe,q,w); if(!prefixes.includes(t))prefixes.push(t);
}
const ending=[...P,2,0,0,1,1];
const layers=[[...new Set(prefixes.map(q=>read(safe,q,ending)))]];
for(let i=0;i<7;i++)layers.push([...new Set(layers[i].flatMap(q=>[safe.t[q][0],safe.t[q][1]]))]);
const terminal=[read(safe,0,[...K,...K])];
for(const q of terminal){const t=read(safe,q,B);if(!terminal.includes(t))terminal.push(t);}
const termEnd=[1,0,1,0,1,2,0,0,1,1,0,1,0,1];
const zeros=[...new Set([...layers.flat(),...terminal.map(q=>read(safe,q,termEnd))])];
for(const q of zeros){const t=safe.t[q][0];if(!zeros.includes(t))zeros.push(t);}
A(zeros.every(q=>!safe.a[q]));
if(process.argv[2]==="audit"){console.log(JSON.stringify({base:base.t.length,safe:safe.t.length,guard:guard.t.length,agree:agree.rows.length,rows:rows.rows.length,edgeRows:rows.rows.reduce((n,r)=>n+r.kids.length,0),guardSize:guard.t.length}));process.exit(0);}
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
"import F368PurePairLeft10Certificate","import F368AuthenticAllowed","",
"namespace BB6.F368.PhaseParserCertificate",
"open BB6.F368.FiniteProduct (Row Model Follows)",
"open BB6.F368.CompactProduct",
"open BB6.F368.FatalProductCertificate (allowed model)",
"abbrev base := BB6.F368.PurePairLeft10Certificate.safe",
"set_option maxHeartbeats 9000000","set_option maxRecDepth 12000","",
"private theorem mergeChecks {p : Nat → Bool} {s m n : Nat}",
"    (L : (List.range' s m).all p = true) (R : (List.range' (s + m) n).all p = true) :",
"    (List.range' s (m+n)).all p = true := by",
"  rw [← List.range'_append_1, List.all_append, L, R]",
"  rfl","",
"def guardSize : Nat := "+guard.t.length, dfaDefs("guard",guard),dfaDefs("safe",safe),
tableProof("agreement",agree,"agreeRow safe base guard"),
tableProof("noPK",rows,"prunedRow safe guard model"),
"def roots : List Nat := "+list(rows.roots),
"private theorem rootsChecked : zipped noPKRows model.entries roots (start guard)=true := by decide",
"private theorem sink (b : Nat) (H : b∈[0,1,2]) : safe.next 1 b=1 := by",
"  simp at H",
"  rcases H with rfl|rfl|rfl <;> rfl",
"theorem noWordPhase {s t : Nat} {pre ins outs after : List Nat}",
"    (entry : (s,pre)∈model.entries) (path : Follows model s ins outs t)",
"    (exit : model.exits.getD t none=some after)",
"    (alpha : ∀ b∈ins,b∈[0,1,2]) (root : safe.accept (safe.read 0 ins)=true) :",
"    guard.accept (guard.read 0 (pre++outs++after))=false :=",
"  prunedModelExclusion (by unfold prunedCheck; rw [rootsChecked,noPKChecked]; rfl) sink rfl",
"    entry path exit alpha root",
"theorem wordSafeIff (w : List Nat) (A : ∀ b∈w,b∈[0,1,2]) :",
"    safe.accept (safe.read 0 w)=(base.accept (base.read 0 w) && !guard.accept (guard.read 0 w)) :=",
"  agreeRead agreementChecked ⟨0,by decide,by decide⟩ A",
"theorem guardRoot : guard.next 0 0=0 := by decide",
"theorem guardPad : (List.range guardSize).all",
"    (fun q => !guard.accept q || guard.accept (guard.next q 0))=true := by decide",
"theorem guardOutside {q : Nat} (H : ¬q<guardSize) : guard.accept q=false := packedReject H",
"def rayStates : List Nat := "+list(prefixes),
"def rayBlock : List Nat := "+list(B),
"def tagBlock : List Nat := "+list(K),
"theorem tagCycle : rayStates.all (fun q => decide (safe.read q tagBlock ∈ rayStates))=true := by decide",
"def termStates : List Nat := "+list(terminal),
"def termEnd : List Nat := "+list(termEnd),
"theorem termStart : safe.read 0 (tagBlock++tagBlock) ∈ termStates := by decide",
"theorem termCycle : termStates.all (fun q => decide (safe.read q rayBlock ∈ termStates))=true := by decide",
"theorem termEnds : termStates.all (fun q => decide (safe.read q termEnd ∈ "+list(zeros)+"))=true := by decide",
"def rayEnd : List Nat := "+list(ending),
"def layers : Array (List Nat) := "+array(layers,x=>list(x)),
"def rayZeros : List Nat := "+list(zeros),
"theorem rayStart : safe.read 0 [1,0] ∈ rayStates := by decide",
"theorem rayCycle : rayStates.all (fun q => decide (safe.read q rayBlock ∈ rayStates))=true := by decide",
"theorem rayEnds : rayStates.all (fun q => decide (safe.read q rayEnd∈layers.getD 0 []))=true := by decide",
"theorem boundedSteps (i : Nat) (H : i<7) :",
"    (layers.getD i []).all (fun q => decide (safe.next q 0∈layers.getD (i+1) []) &&",
"      decide (safe.next q 1∈layers.getD (i+1) []))=true := by",
"  have E : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega",
"  rcases E with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide",
"theorem layerEnd (i : Nat) (H : i≤7) :",
"    (layers.getD i []).all (fun q => decide (q∈rayZeros))=true := by",
"  have E : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega",
"  rcases E with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide",
"theorem rayZerosClosed : rayZeros.all (fun q => decide (safe.next q 0∈rayZeros))=true := by decide",
"theorem rayZerosReject : rayZeros.all (fun q => !safe.accept q)=true := by decide",
"#print axioms noWordPhase",
"#print axioms wordSafeIff",
"end BB6.F368.PhaseParserCertificate"];
console.log(header.join("\n"));
