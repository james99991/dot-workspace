"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const {nfa,determinize,product,complement,image}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord}=require("./f368-outer-preimage.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const cap=35000,old=require("./f368-extended-fatal-guard.json");
const and=(a,b)=>minimize(product(a,b,(p,q)=>p&&q));
const read=(d,q,w)=>w.reduce((s,v)=>d.t[s][v],q);
const pad=(()=>{
 const n=nfa(cap),s=n.id();old.t.forEach(()=>n.id());
 n.edge(s,"0",s);n.edge(s,"",1);
 const e=n.id();n.a[e]=true;n.edge(e,"0",e);
 old.t.forEach((v,p)=>{v.forEach((q,b)=>n.edge(p+1,"01#"[b],q+1));if(old.a[p])n.edge(p+1,"",e);});
 return minimize(determinize(n,[s],cap));
})();
const safe=and(g.allow,complement(pad));
const adjacent={t:[[0,0,1],[2,5,5],[2,3,5],[4,5,5],[3,3,5],[5,5,5]],a:[true,true,false,false,false,true]};
const clean=and(safe,complement(adjacent));
A.deepEqual(clean.t[1],[1,1,1]);A(!clean.a[1]);
const stems=["1010110101101","1010101101101"], revs=stems.map(s=>[...s].reverse().map(Number));
const anchors=revs.map(r=>[...r,2,0]);
function target(padding){
 const n=nfa(cap),s=n.id(),e=n.id();
 for(const b of "01")n.edge(s,b,s);
 for(const rev of revs)n.edge(s,rev.join("")+"#0",e);n.a[e]=true;
 if(padding)n.edge(e,"0",e);
 return minimize(determinize(n,[s],cap));
}
const out=target(true),canon=target(false);
A.equal(commonWord(exactPre(canon,clean,cap).dfa,clean),null);
A.equal(commonWord(image(clean,cap),canon),null);
function closes(qs,symbols,step){
 for(const q of qs)for(const b of symbols){const p=step(q,b);if(!qs.includes(p))qs.push(p);}
 return qs;
}
const before=closes([0],[0,1],(q,b)=>out.t[q][b]);
const after=closes([...new Set(before.flatMap(q=>anchors.map(a=>read(out,q,a))))],[0],(q,b)=>out.t[q][b]);
A(after.every(q=>out.a[q]));
function graph(init,next){
 const rows=[],index=new Map();
 function id(v){const k=v.join(",");
  if(!index.has(k)){index.set(k,rows.length);rows.push({v,kids:null});}
  return index.get(k);
 }
 const roots=init(id);
 for(const r of rows)r.kids=next(id,r.v);
 return {rows,roots};
}
const ag=graph(id=>[id([0,0,0])],(id,[p,q,r])=>{
 A.equal(clean.a[p],safe.a[q]&&!adjacent.a[r]);
 return [0,1,2].map(b=>id([clean.t[p][b],safe.t[q][b],adjacent.t[r][b]]));
});
const ss=graph(id=>g.entries.map(([s,w])=>id([s,0,read(out,0,w)])),(id,[s,q,p])=>{
 if(q===1)return [];
 if(g.final[s]&&clean.a[q])A(!out.a[read(out,p,g.final[s])]);
 return g.edges[s].map(([b,t,w])=>id([t,clean.t[q][b],read(out,p,w)]));
});
if(process.argv[2]==="audit"){
 console.log(JSON.stringify({pairedInputStates:clean.t.length,outputStates:out.t.length,agreementRows:ag.rows.length,exclusionRows:ss.rows.length,ordinaryPreimageEmpty:true}));process.exit(0);
}
const list=(x,f=String)=>"["+x.map(f).join(",")+"]",array=(x,f=String)=>"#"+list(x,f),tp=(...xs)=>"⟨"+xs.join(",")+"⟩";
const dfa=d=>tp(array(d.t,arrayRow=>array(arrayRow)),array(d.a));
const row=r=>tp(tp(...r.v),list(r.kids));
function data(tag,v,check){
 const slices=Array.from({length:Math.ceil(v.rows.length/40)},(_,i)=>[40*i,Math.min(40,v.rows.length-40*i)]);
 const ranges=slices.map(([a,n])=>"List.range' "+a+" "+n);
 const parts=slices.map((_,i)=>tag+"Slice"+i);
 return ["def "+tag+"Rows : Array Row := "+array(v.rows,row),
 ...slices.map((_,i)=>"private theorem "+parts[i]+" : ("+ranges[i]+").all ("+check+" "+tag+"Rows)=true := by decide"),
 "private theorem "+tag+"Indices : List.range "+tag+"Rows.size="+ranges.join("++")+" := by decide",
 "private theorem "+tag+"Checked : (List.range "+tag+"Rows.size).all ("+check+" "+tag+"Rows)=true := by",
 "  rw ["+tag+"Indices]",
 "  simp only [List.all_append,"+parts.join(",")+",Bool.and_true]",""].join("\n");
}
console.log([
"import F368ExtendedFatalCertificate","import F368PrunedProduct","","set_option maxHeartbeats 6000000","set_option maxRecDepth 8192",
"namespace BB6.F368.PairedConnectorCertificate","open BB6.F368.FiniteProduct","open BB6.F368.PrunedProduct",
"open BB6.F368.ExtendedFatalSupport","open BB6.F368.ExtendedFatalCertificate (safe)","open BB6.F368.FatalProductCertificate (model)","",
"def adjacent : DFA := "+dfa(adjacent),"def pairedInput : DFA := "+dfa(clean),"def emptySingle : DFA := "+dfa(out),"",
data("ag",ag,"agreeRow pairedInput safe adjacent"),data("guard",ss,"prunedRow pairedInput emptySingle model"),
"def roots : List Nat := "+list(ss.roots),
"private theorem rootCheck : zipped guardRows model.entries roots (start emptySingle)=true := by decide",
"private theorem sink (b : Nat) (H : b∈[0,1,2]) : pairedInput.next 1 b=1 := by",
"  simp at H","  rcases H with rfl|rfl|rfl <;> rfl",
"theorem pairedWordIff (w : List Nat) (alpha : ∀ b∈w,b∈[0,1,2]) :",
"    pairedInput.accept (pairedInput.read 0 w)=(safe.accept (safe.read 0 w) && !adjacent.accept (adjacent.read 0 w)) :=",
"  agreeRead agChecked ⟨0,by decide,by decide⟩ alpha",
"theorem noPairedConnectorWord {s t : Nat} {pre ins outs after : List Nat}",
"    (entry : (s,pre)∈model.entries) (path : Follows model s ins outs t)",
"    (exit : model.exits.getD t none=some after) (alpha : ∀ b∈ins,b∈[0,1,2])",
"    (root : pairedInput.accept (pairedInput.read 0 ins)=true) :",
"    emptySingle.accept (emptySingle.read 0 (pre++outs++after))=false :=",
"  prunedModelExclusion (by unfold prunedCheck; rw [rootCheck,guardChecked]; rfl) sink rfl entry path exit alpha root",
"def beforeStates : List Nat := "+list(before),"def afterStates : List Nat := "+list(after),"def stamp : List Nat := "+list(anchors[0]),"def stampTwo : List Nat := "+list(anchors[1]),
"theorem first : 0∈beforeStates := by decide",
"theorem before0 : beforeStates.all (fun q => decide (emptySingle.next q 0∈beforeStates))=true := by decide",
"theorem before1 : beforeStates.all (fun q => decide (emptySingle.next q 1∈beforeStates))=true := by decide",
"theorem bridge : beforeStates.all (fun q => decide (emptySingle.read q stamp∈afterStates))=true := by decide",
"theorem bridgeTwo : beforeStates.all (fun q => decide (emptySingle.read q stampTwo∈afterStates))=true := by decide",
"theorem after0 : afterStates.all (fun q => decide (emptySingle.next q 0∈afterStates))=true := by decide",
"theorem accepted : afterStates.all emptySingle.accept=true := by decide",
"#print axioms noPairedConnectorWord","#print axioms pairedWordIff","end BB6.F368.PairedConnectorCertificate"
].join("\n"));
