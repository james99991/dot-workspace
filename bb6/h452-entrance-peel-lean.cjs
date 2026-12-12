"use strict";
const A=require("node:assert/strict");const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
const input=require("fs").readFileSync(0,"utf8").trim().split("\n").map(JSON.parse);
const qs="ABCDEF";
const b=x=>x==="1"?"true":"false";
const p=([q,l])=>"⟨."+qs[q]+",["+l.map(([i,x])=>"("+i+","+b(x)+")").join(",")+"]⟩";
const stream=(w,v)=>"("+[...w].map(b).concat([v]).join(" ::: ")+")";
const cfg=([q,l,r])=>"cfg ."+qs[q]+" "+stream(l,"L")+" "+stream(r,"R");
const emit=console.log;
const selected=process.argv[2]??"1010000";
emit("import H452ShortRailSupport\nimport H452DeepGateSupport\nopen BB6.H452.Backward BB6.H452.ShortRail");
if(selected==="base"){
 emit("namespace BB6.H452.EntrancePeel.Base\nopen BB6.H452.DeepGate\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192");
 for(const {L,R,cert} of input[1].threeLeadingBases){
  const n=cert.length, pref="d"+L+"R"+R+"_";
  const idx=new Map(cert.map((x,i)=>[JSON.stringify(x),i]));
  const back=([q,l])=>table.flatMap((m,i)=>{
   if(m==="---"||qs.indexOf(m[2])!==q)return [];
   const d=m[1]==="R"?1:-1;
   if(l.some(([j,v])=>j===-d&&v!==m[0]))return [];
   return [[i>>1,[[0,String(i%2)],...l.filter(([j])=>j!==-d).map(([j,v])=>[j+d,v])]]];
  });
  const rows=cert.map(x=>back(x).map(y=>{const i=idx.get(JSON.stringify(y));A(i!==undefined);return i;}));
  function arr(k,a,f,ty){const names=[];for(let i=0;i<n;i+=32){const id=pref+k+i;names.push(id);emit("private def "+id+" : Array "+ty+" := #["+a.slice(i,i+32).map(f).join(",")+"]");}return "#["+names.join(",")+"]";}
  const pat=arr("p",cert,p,"Pat"),ed=arr("e",rows,x=>"["+x.join(",")+"]","(List Nat)");
  emit(`private def ${pref}pats : Pats := ${pat}\nprivate def ${pref}edges : Edges := ${ed}`);
  const check=`checkRow ${pref}pats ${pref}edges ${n}`;
  function merge(i,j){
   const nm=pref+"c"+i+"_"+j;
   let proof="by decide";
   if(j-i>16){
    const m=Math.floor((j-i)/2);
    proof=`mergeChecks (f := ${check}) (i := ${i}) (m := ${m}) (n := ${j-i-m}) ${merge(i,i+m)} ${merge(i+m,j)}`;
   }
   emit(`private theorem ${nm} : (List.range' ${i} ${j-i}).all (${check}) = true := ${proof}`);return nm;
  }
  const ok=merge(0,n);
  emit(`theorem none${L}R${R} (L R : Stream) : ¬ Reach (${cfg([0,"010110"+L,R])}) := by
  intro H
  apply exclusion ${pref}pats ${pref}edges ${n} ${ok} H 0 (by decide)
  change patternHolds (${p(cert[0])}) _
  refine ⟨rfl,?_⟩
  intro x h
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with ${cert[0][1].map(()=>"rfl").join("|")} <;> rfl
#print axioms none${L}R${R}`);
 }
 emit("end BB6.H452.EntrancePeel.Base");process.exit();
}
const {history}=input[0].find(x=>x.R===selected);
const followEscape=selected==="0111";
const paths=history.map(r=>new Map(r.map(x=>[JSON.stringify(x.p),x])));
let id=0;
function tree(q,d){
 const node={idx:id++,q,kids:[]};
 if(d===history.length || (followEscape&&d===5&&q[0]===0))return node;
 const row=paths[d].get(JSON.stringify(q));A(row);
 node.kids=row.arcs.map(a=>a.dead?{cert:a.dead}:tree(a.q,d+1));
 return node;
}
const root=tree(history[0][0].p,0);
function fill(node,trace=[]){
 if(!node.kids.length){
  let x=followEscape?(node.q[0]===0?[0,"0110110","100110111"]:[2,"11111110110","10111"]):node.q[0]===0?[0,"010110","1010100"+selected]:[2,"101101110110","0111"+selected.slice(3)];
  const seq=[node,...trace];
  for(let i=0;i<seq.length;i++){
    const n=seq[i];
    if(n.x)A.deepEqual(n.x,x);else n.x=x;
    if(i===seq.length-1)break;
    const [q,l,r]=x, inst=table[2*q+Number(l[0])];A(inst!=="---");
    n.dir=inst[1];const [w,d,Q]=inst;A(l.length>1&&r.length>1);
    x=d==="R"?[qs.indexOf(Q),r[0]+w+l.slice(1),r.slice(1)]:[qs.indexOf(Q),l.slice(1),w+r];
  }
 }else for(const kid of node.kids)if(!kid.cert)fill(kid,[node,...trace]);
}
fill(root);A.deepEqual(root.x,followEscape?[2,"101101110110",selected]:[0,"0101101110110",selected]);
emit(`namespace BB6.H452.EntrancePeel.R${selected}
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
emit(`#print axioms reduce\nend BB6.H452.EntrancePeel.R${selected}`);
