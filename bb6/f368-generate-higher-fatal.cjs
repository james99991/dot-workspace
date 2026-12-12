"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const {exactPre}=require("./f368-success-preimage.cjs");
const {image,product,complement,nfa,determinize}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord}=require("./f368-outer-preimage.cjs");
const bad=require("./f368-separator-j6-candidate.json"), cap=35000;
function padded(d,cap){
 const a=nfa(cap*4),s=a.id();d.t.forEach(()=>a.id());a.edge(s,"0",s);a.edge(s,"",1);
 const f=a.id();a.a[f]=true;a.edge(f,"0",f);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>a.edge(p+1,"01#"[b],q+1));if(d.a[p])a.edge(p+1,"",f);});
 return minimize(determinize(a,[s],cap));
}
const b=padded(bad,cap), read=(d,q,w)=>w.reduce((s,v)=>d.t[s][v],q);
const safe=minimize(product(g.allow,b,(a,x)=>a&&!x));
A.deepEqual(safe.t[1],[1,1,1]);A(!safe.a[1]);
A.equal(commonWord(and(g.allow,b),and(g.allow,complement(bad))),null);
A.equal(commonWord(exactPre(bad,g.allow,cap).dfa,complement(bad)),null);
A.equal(commonWord(image(safe,cap),bad),null);
A.equal(b.t[0][0],0);A(b.a.every((v,p)=>!v||b.a[b.t[p][0]]));
function and(d,e){return minimize(product(d,e,(x,y)=>x&&y));}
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
const dual=cons((id,rows)=>{
 const roots=[id([0,0,0])];
 for(const r of rows){
   const [q,p,s]=r.v;A.equal(safe.a[q],g.allow.a[p]&&!b.a[s]);
   r.kids=[0,1,2].map(x=>id([safe.t[q][x],g.allow.t[p][x],b.t[s][x]]));
 }
 return roots;
});
const prove=cons((id,rows)=>{
 const roots=g.entries.map(([s,w])=>id([s,0,read(b,0,w)]));
 for(const r of rows){
   const [s,q,p]=r.v;
   if(q===1){r.kids=[];continue;}
   if(g.final[s]&&safe.a[q])A(!b.a[read(b,p,g.final[s])]);
   r.kids=g.edges[s].map(([x,s2,w])=>id([s2,safe.t[q][x],read(b,p,w)]));
 }
 return roots;
});
const AB=[1,0,1,0,1,0],KB=[1,0,1,1,1,0],PRE=[1,0,1,0,1,1,0,1,0], TOKEN=[1,0,1,2,0,1];
const PRE3=[1,0,1,0,...PRE];
const PRE6=[1,0,1,0,1,0,...PRE3];
// Reverse wire for A, then P, then A² before the full A³ cycles.
A.equal(PRE.join(""),"101011010");
function closed(start,w){const rows=[start];for(const q of rows){const t=read(b,q,w);if(!rows.includes(t))rows.push(t);}return rows;}
const AR=[...new Set([PRE,PRE3,PRE6].flatMap(p=>closed(read(b,0,p),AB)))], KR=[];
for(const u of AR)for(const v of closed(read(b,u,KB),KB))if(!KR.includes(v))KR.push(v);
const FINAL=KR.map(q=>read(b,q,TOKEN));
const LR=[...new Set(FINAL)];
for(const u of LR)for(const x of [0,1])if(!LR.includes(b.t[u][x]))LR.push(b.t[u][x]);
A(LR.every(q=>b.a[q]), JSON.stringify({AR,KR,FINAL,LR}));
if(process.argv[2]==="audit"){console.log(JSON.stringify({banned:bad.t.length,padded:b.t.length,safe:safe.t.length,agreement:dual.rows.length,exclusion:prove.rows.length,AR,KR,LR}));process.exit(0);}
const list=(xs,f=String)=>"["+xs.map(f).join(",")+"]",array=(xs,f=String)=>"#"+list(xs,f),
 tuple=(...a)=>"⟨"+a.join(",")+"⟩";
const dfa=(a)=>tuple(array(a.t,v=>array(v)),array(a.a));
const row=(r)=>tuple(tuple(...r.v),list(r.kids));
function tableProof(tag,s,check){
 const slices=Array.from({length:Math.ceil(s.rows.length/24)},(_,i)=>[24*i,Math.min(24,s.rows.length-24*i)]);
 const chunks=slices.map(([a,n],i)=>"private theorem "+tag+"Slice"+i+" :\n    (List.range' "+a+" "+n+").all ("+check+" "+tag+"Rows)=true := by decide").join("\n\n");
 const ind=slices.map(([a,n])=>"List.range' "+a+" "+n).join(" ++ ");
 const thm=slices.map((_,i)=>tag+"Slice"+i).reverse().join(",");
 const blocks=Array.from({length:Math.ceil(s.rows.length/64)},(_,i)=>s.rows.slice(i*64,i*64+64));
 function join(v){if(v.length===1)return v[0]; const cut=Math.floor(v.length/2);return "("+join(v.slice(0,cut))+" ++ "+join(v.slice(cut))+")";}
 const data=blocks.map((b,i)=>"private def "+tag+"Data"+i+" : Array Row := "+array(b,row)).join("\n");
 return data+"\n\ndef "+tag+"Rows : Rows := "+tuple(s.rows.length,array(blocks.map((_,i)=>tag+"Data"+i)))+"\n\n"+chunks+
 "\n\nprivate theorem "+tag+"Indices : List.range "+tag+"Rows.size = "+ind+" := by decide\n\n"+
 "private theorem "+tag+"Checked : (List.range "+tag+"Rows.size).all ("+check+" "+tag+"Rows)=true := by\n"+
 "  rw ["+tag+"Indices]\n  simp only [List.all_append,"+thm+",Bool.and_true]\n";
}
const header=[
"import F368ShardedProduct","import F368FatalProductCertificate","",
"namespace BB6.F368.HigherFatalCertificate","open BB6.F368.FiniteProduct (DFA Row Model Follows)","open BB6.F368.ShardedProduct",
"open BB6.F368.FatalProductCertificate (allowed model)","","set_option maxHeartbeats 9000000","set_option maxRecDepth 12000","",
"def banned : DFA := "+dfa(b),"def safe : DFA := "+dfa(safe),"",
tableProof("agree",dual,"agreeRow safe allowed banned"),tableProof("guard",prove,"prunedRow safe banned model"),
"def guardRoots : List Nat := "+list(prove.roots)];
const tail=[
"private theorem guardRootsChecked : zipped guardRows model.entries guardRoots (start banned)=true := by decide","",
"theorem wordSafeIff (w : List Nat) (A : ∀ b∈w,b∈[0,1,2]) :",
"    safe.accept (safe.read 0 w)=(allowed.accept (allowed.read 0 w) && !banned.accept (banned.read 0 w)) :=",
"  agreeRead agreeChecked ⟨0,by decide,by decide⟩ A","",
"private theorem guardSink (b : Nat) (H : b∈[0,1,2]) : safe.next 1 b=1 := by",
"  simp at H",
"  rcases H with rfl|rfl|rfl <;> rfl","",
"theorem noWordOutput {s t : Nat} {pre ins outs after : List Nat}",
"    (entry : (s,pre)∈model.entries) (path : Follows model s ins outs t)",
"    (exit : model.exits.getD t none=some after)",
"    (alpha : ∀ b∈ins,b∈[0,1,2]) (root : safe.accept (safe.read 0 ins)=true) :",
"    banned.accept (banned.read 0 (pre++outs++after))=false :=",
"  prunedModelExclusion (by unfold prunedCheck; rw [guardRootsChecked,guardChecked]; rfl) guardSink rfl",
"    entry path exit alpha root","",
...[["preBits",PRE],["preBits3",PRE3],["preBits6",PRE6],["aBits",AB],["kBits",KB],["endBits",TOKEN],["aStates",AR],["kStates",KR],["leftStates",LR]]
  .map(([name,value])=>"def "+name+" : List Nat := "+list(value)),
"",
"theorem startA : banned.read 0 preBits∈aStates := by decide",
"theorem startA3 : banned.read 0 preBits3∈aStates := by decide",
"theorem startA6 : banned.read 0 preBits6∈aStates := by decide",
"theorem loopA : aStates.all (fun q => decide (banned.read q aBits∈aStates))=true := by decide",
"theorem startK : aStates.all (fun q => decide (banned.read q kBits∈kStates))=true := by decide",
"theorem loopK : kStates.all (fun q => decide (banned.read q kBits∈kStates))=true := by decide",
"theorem endK : kStates.all (fun q => decide (banned.read q endBits∈leftStates))=true := by decide",
"theorem loopL0 : leftStates.all (fun q => decide (banned.next q 0∈leftStates))=true := by decide",
"theorem loopL1 : leftStates.all (fun q => decide (banned.next q 1∈leftStates))=true := by decide",
"theorem endL : leftStates.all banned.accept=true := by decide",
"theorem padRoot : banned.next 0 0=0 := by decide",
"theorem padEnd : (List.range banned.table.size).all",
"    (fun q => !banned.accept q || banned.accept (banned.next q 0))=true := by decide",
"theorem sizes : banned.accepting.size=banned.table.size := by decide","","#print axioms wordSafeIff",
"#print axioms noWordOutput","end BB6.F368.HigherFatalCertificate"];
console.log([...header,...tail].join("\n"));
