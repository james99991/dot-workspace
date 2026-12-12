"use strict";
const A=require("node:assert/strict");const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
const input=JSON.parse(require("fs").readFileSync(0,"utf8").trim());
const qs="ABCDEF";
const b=x=>x==="1"?"true":"false";
const p=([q,l])=>"⟨."+qs[q]+",["+l.map(([i,x])=>"("+i+","+b(x)+")").join(",")+"]⟩";
const stream=(w,v)=>"("+[...w].map(b).concat([v]).join(" ::: ")+")";
const cfg=([q,l,r])=>"cfg ."+qs[q]+" "+stream(l,"L")+" "+stream(r,"R");
const emit=console.log;
const [ll,rr]=process.argv.slice(2);
const source=input.find(({L,R})=>L===ll&&R===rr);A(source);
const name=source.name ? "BB6.H452.ForkAAStencil."+source.name : "BB6.H452.AtomicStencil."+(source.mode===0?"A":"")+"L"+ll+"R"+rr;
emit("import H452ShortRailSupport\nopen BB6.H452.Backward BB6.H452.ShortRail");
if(source.excluded){
 emit(`namespace ${name}
private def cert : List Pat := [${source.excluded.map(p).join(",\n")}]
private theorem valid : certificateOK cert=true := by decide +kernel
theorem forbid (L R : Stream) : ¬ Reach (${cfg([source.mode??2,ll,rr])}) := by
  intro H
  apply certificateSound cert valid H (${p(source.root)}) (by decide)
  refine ⟨rfl,?_⟩
  intro x h
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with ${source.root[1].map(()=>"rfl").join("|")} <;> rfl
#print axioms forbid
end ${name}`);
 process.exit();
}
const paths=source.tree.map(layer=>new Map(layer.map(x=>[JSON.stringify(x.q),x])));
let id=0;
function tree(q,d){
 const node={idx:id++,q,kids:[]};
 if(source.leaves.some(x=>x.depth===d&&JSON.stringify(x.q)===JSON.stringify(q)))return node;
 const row=paths[d].get(JSON.stringify(q));A(row);
 node.kids=row.arc.map(a=>a.excluded?{cert:a.excluded}:tree(a.z,d+1));
 return node;
}
const root=tree(source.root,0);
function fill(node,trace=[]){
 if(!node.kids.length){
  let x;
  const known=source.leaves.find(a=>JSON.stringify(a.q)===JSON.stringify(node.q));
  if(known?.x)x=known.x;
  else if(ll==="0011")x=[0,"01","1000"];
  else if(node.q[1][0][1]==="0")x=[2,"00","00"+rr.slice(1)];
  else if(rr==="10011")x=[2,"1110"+ll,rr.slice(4)];
  else if(rr==="1011")x=[2,"110"+ll,rr.slice(3)];
  else throw Error(rr);
  const seq=[node,...trace];
  for(let i=0;i<seq.length;i++){
    const n=seq[i];
    if(n.x)A.deepEqual(n.x,x);else n.x=x;
    if(i===seq.length-1)break;
    const [q,l,r]=x, inst=table[2*q+Number(l[0])];A(inst!=="---");
    n.dir=inst[1];const [w,d,Q]=inst;A(l.length>0&&(d==="L"||r.length>0));
    x=d==="R"?[qs.indexOf(Q),r[0]+w+l.slice(1),r.slice(1)]:[qs.indexOf(Q),l.slice(1),w+r];
  }
 }else for(const kid of node.kids)if(!kid.cert)fill(kid,[node,...trace]);
}
fill(root);A.deepEqual(root.x,[source.mode??2,ll,rr]);
emit(`namespace ${name}
set_option maxHeartbeats 0
private theorem rejectBlank {p : Pat} (hb : rejectsBlank p = true) : ¬ patternHolds p blank := by
  intro hp
  have hm : p.mode = .A := hp.1.symm
  have ha : p.cells.any (fun x => x.2)=true := by simpa [rejectsBlank,hm] using hb
  obtain ⟨x,hx,hb⟩ := List.any_eq_true.mp ha
  have hc : false = x.2 := hp.2 x hx
  simp [← hc] at hb
private theorem getPred {p : Pat} {s : Cfg} (r : Reach s) (h : patternHolds p s)
    (b : rejectsBlank p = true) : ∃ t, Reach t ∧ step t=some s := by
  cases r with
  | initial => exact False.elim (rejectBlank b h)
  | next r w => exact ⟨_,r,w⟩`);
function compile(n){
 emit(`private def p${n.idx} : Pat := ${p(n.q)}`);
 emit(`private def x${n.idx} (L R : Stream) : Cfg := ${cfg(n.x)}`);
 const nm="x"+n.idx+" L R";
 if(!n.kids.length){
  n.leaves=[n];
  emit(`private theorem o${n.idx} (L R : Stream) (H : Reach (${nm})) :
    Reach (${cfg(n.x)}) := H`);
  return;
 }
 for(const [i,k] of n.kids.entries()){
  if(k.cert){
   k.nm="d"+n.idx+"_"+i;
   emit(`private def ${k.nm} : List Pat := [${k.cert.map(p).join(",\n")}]
private theorem ${k.nm}OK : certificateOK ${k.nm}=true := by decide +kernel`);
  }else compile(k);
 }
 n.leaves=n.kids.flatMap(a=>a.leaves??[]);
 emit(`private theorem b${n.idx} : back p${n.idx} = [${n.kids.map(x=>x.cert?x.nm+".head (by decide)":"p"+x.idx).join(",")}] := by decide`);
 emit(`${n===root?"":"private "}theorem ${n===root?"reduce":"o"+n.idx} (L R : Stream) (H : Reach (${n===root?cfg(n.x):nm})) :
    ${n.leaves.map(y=>"Reach ("+cfg(y.x)+")").join(" ∨ ")} := by
  have pat : patternHolds p${n.idx} (${nm}) := by
    refine ⟨rfl,?_⟩
    intro x h
    simp only [p${n.idx},List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with ${n.q[1].map(()=>"rfl").join("|")} <;> rfl
  change Reach (${nm}) at H
  obtain ⟨_,H,stepH⟩ := getPred H pat (by decide)
  · obtain ⟨q,hq,pq⟩ := backSound stepH pat
    simp only [b${n.idx},List.mem_cons,List.mem_nil_iff,or_false] at hq`);
 if(n.kids.length===1)emit("    subst q");
 else emit("    rcases hq with "+n.kids.map(()=>"rfl").join("|"));
 const multi=n.kids.length!==1,line=multi?"    · ":"    ",ind=multi?"      ":"    ";
 for(const k of n.kids){
  if(k.cert){emit(line+`exact False.elim (certificateSound _ ${k.nm}OK H _ (by decide) pq)`);continue;}
  const [q,[[i,read]]]=k.q;A(i===0);
  emit(line+`have w : step (x${k.idx} L R) = some (${nm}) := step${k.dir} (by rfl) _ _
${ind}have eq := samePred stepH w (show _ = (x${k.idx} L R).mode from pq.1) (show _ = (x${k.idx} L R).tape 0 from pq.2 (0,${b(read)}) (by decide))
${ind}rw [eq] at H
${ind}have res := o${k.idx} L R H`);
  if(n.leaves.length===k.leaves.length)emit(ind+"exact res");
  else emit(ind+"exact "+(n.leaves[0]===k.leaves[0]?"Or.inl":"Or.inr")+" res");
 }
}
compile(root);
emit(`#print axioms reduce\nend ${name}`);
