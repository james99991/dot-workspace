"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const {exactPre}=require("./f368-success-preimage.cjs");
const {image,product,complement,nfa,determinize}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord}=require("./f368-outer-preimage.cjs");
const prior=require("./f368-extended-fatal-guard.json"),
 framed=require("./f368-framed-connector-guard.json"),
 higher=require("./f368-separator-j6-candidate.json"),
 fresh=require("./f368-left101-canonical.json"),cap=35000;
const uni=(a,b)=>minimize(product(a,b,(p,q)=>p||q));
const middle=require("./f368-middle-fatal-guard.json"), seam=require("./f368-seam-fatal-guard.json");
const bad=uni(uni(uni(uni(uni(prior,framed),higher),fresh),middle),seam);
function padded(d,cap){
 const a=nfa(cap*4),s=a.id();d.t.forEach(()=>a.id());a.edge(s,"0",s);a.edge(s,"",1);
 const f=a.id();a.a[f]=true;a.edge(f,"0",f);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>a.edge(p+1,"01#"[b],q+1));if(d.a[p])a.edge(p+1,"",f);});
 return minimize(determinize(a,[s],cap));
}
const b=padded(bad,cap), read=(d,q,w)=>w.reduce((s,v)=>d.t[s][v],q);
const safe=minimize(product(g.allow,b,(a,x)=>a&&!x));
A.deepEqual(safe.t[1],[1,1,1]);A(!safe.a[1]);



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
const rev=s=>[...s].reverse().map(Number);
const T3=rev("01".repeat(3)),T6=rev("01".repeat(6)),T1=rev("01");
const K=rev("011101"),SEP=[1,0,1,...rev("0101")],
once=[...rev("10101101011"),2,0],twice=[...rev("10101011011"),2,0],direct=[1,0,1,2,0,1];
const jump=(qs,w)=>[...new Set(qs.map(q=>read(safe,q,w)))];
function star(qs,w){const o=[...new Set(qs)];for(const q of o){const p=read(safe,q,w);if(!o.includes(p))o.push(p);}return o;}
const Q3=star([0],T3),Q6=star(jump([0],T1),T6);
const M=star(jump([...Q3,...Q6],SEP),T3), G=star(M,K), H=jump(G,K);
const D1=jump(H,[1,0,1,2,0,1,0,1]),D0=star(D1,[0]);
A(D0.every(q=>!safe.a[q]));
const midBits=[...rev("10101110101011"),2,0];
const seamBits=[...K,1,0,1,2,0,1,0,1,0,1];
const baseM=jump([...Q3,...Q6],SEP);
const extra=star(jump(M,midBits).concat(jump(baseM,seamBits)),[0]);
A(extra.every(q=>!safe.a[q]));
if(process.argv[2]==="audit"){console.log(JSON.stringify({banned:bad.t.length,padded:b.t.length,safe:safe.t.length,
 agreement:dual.rows.length,exclusion:prove.rows.length,Q3,Q6,M,G,H,D1,D0}));process.exit(0);}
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
"namespace BB6.F368.Left101Certificate","open BB6.F368.FiniteProduct (Row Model Follows)","open BB6.F368.CompactProduct",
"open BB6.F368.FatalProductCertificate (allowed model)","","set_option maxHeartbeats 9000000","set_option maxRecDepth 12000","",
 "private theorem mergeChecks {p : Nat → Bool} {s m n : Nat}",
 "    (L : (List.range' s m).all p = true) (R : (List.range' (s + m) n).all p = true) :",
 "    (List.range' s (m+n)).all p = true := by",
 "  rw [← List.range'_append_1, List.all_append, L, R]",
 "  rfl","",
"def bannedSize : Nat := "+b.t.length,dfaDefs("banned",b),dfaDefs("safe",safe),"",
tableProof("agree",dual,"agreeRow safe (asCompact allowed) banned"),tableProof("guard",prove,"prunedRow safe banned model"),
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
...[["tail3",T3],["tail6",T6],["tail1",T1],["kBits",K],["sepBits",SEP],["onceBits",once],["twiceBits",twice],
 ["directBits",[1,0,1,2,0,1,0,1]],["midBits",midBits],["seamBits",seamBits],["baseM",baseM],["extra",extra],["stage3",Q3],["stage6",Q6],["stageM",M],["stageK",G],["stageKPlus",H],["stageOnes",D1],["stageZeros",D0]]
  .map(([name,value])=>"def "+name+" : List Nat := "+list(value)),
"def closed (qs : List Nat) (w : List Nat) (to : List Nat) : Bool := qs.all (fun q => decide (safe.read q w∈to))",
"def rejects (qs : List Nat) (w : List Nat) : Bool := qs.all (fun q => !safe.accept (safe.read q w))",
"theorem start3 : 0∈stage3 := by decide",
"theorem start6 : safe.read 0 tail1∈stage6 := by decide",
"theorem loop3 : closed stage3 tail3 stage3=true := by decide",
"theorem loop6 : closed stage6 tail6 stage6=true := by decide",
"theorem toM3 : closed stage3 sepBits stageM=true := by decide",
"theorem toM6 : closed stage6 sepBits stageM=true := by decide",
"theorem loopM : closed stageM tail3 stageM=true := by decide",
"theorem fromM : stageM.all (fun q => decide (q∈stageK))=true := by decide",
"theorem loopK : closed stageK kBits stageK=true := by decide",
"theorem toKPlus : closed stageK kBits stageKPlus=true := by decide",
"theorem fromKPlus : closed stageKPlus directBits stageOnes=true := by decide",

"theorem fromOnes : stageOnes.all (fun q => decide (q∈stageZeros))=true := by decide",
"theorem loopZeros : closed stageZeros [0] stageZeros=true := by decide",
"theorem rejectZeros : rejects stageZeros []=true := by decide",
"theorem toBase3 : closed stage3 sepBits baseM=true := by decide",
"theorem toBase6 : closed stage6 sepBits baseM=true := by decide",
"theorem midClosed : closed stageM midBits extra=true := by decide",
"theorem seamClosed : closed baseM seamBits extra=true := by decide",
"theorem extraZeros : closed extra [0] extra=true := by decide",
"theorem extraReject : rejects extra []=true := by decide",
"theorem padRoot : banned.next 0 0=0 := by decide",
"theorem padEnd : (List.range bannedSize).all",
"    (fun q => !banned.accept q || banned.accept (banned.next q 0))=true := by decide",
"theorem bannedOutside {q : Nat} (H : ¬q<bannedSize) : banned.accept q=false := packedReject H","","#print axioms wordSafeIff",
"#print axioms noWordOutput","end BB6.F368.Left101Certificate"];
console.log([...header,...tail].join("\n"));
