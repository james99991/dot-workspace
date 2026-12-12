"use strict";
const z=JSON.parse(require("fs").readFileSync(0,"utf8"));
const B=b=>b==="1"?"true":"false";
const M=q=>"."+"ABCDEF"[q];
const P=([q,l])=>"⟨"+M(q)+",["+l.map(([i,b])=>"("+i+","+B(b)+")").join(",")+"]⟩";
console.log("import H452ShortRailSupport\nopen BB6.H452.Backward BB6.H452.ShortRail\n");
for(const {id,x:{rows,earliest}} of z){
 console.log("namespace BB6.H452.ShortRail.Stencil."+id);
 const p=rows.map(r=>r.p).concat([earliest]);
 p.forEach((v,j)=>console.log(`def p${j} : Pat := ${P(v)}`));
 for(const [j,{parents,next,rejected}] of rows.entries()){
   const alt=parents.map((v,k)=>v===next||JSON.stringify(v)===JSON.stringify(next)?null:k); let count=0;
   for(const k of alt.filter(x=>x!==null)){
     const arr=rejected[count++];
     console.log(`private def c${j}_${k} : List Pat := [${arr.map(P).join(",\n")}]\nprivate theorem ok${j}_${k} : certificateOK c${j}_${k} = true := by decide +kernel`);
   }
   console.log(`private theorem back${j} : back p${j} = [${alt.map(k=>k===null?`p${j+1}`:`c${j}_${k}.head (by decide)`).join(",")}] := by decide`);
   console.log(`private theorem go${j} {s} (r : Reach s) (h : patternHolds p${j} s) :
    ∃ u, Reach u ∧ step u = some s ∧ patternHolds p${j+1} u := by
  refine chooseParent (by decide) ?_ r h
  intro v hv u ru hu
  simp only [back${j},List.mem_cons,List.mem_nil_iff,or_false] at hv`);
   if(alt.length===1) console.log("  rwa [← hv]");
   else {
    console.log("  rcases hv with "+alt.map(()=>"rfl").join("|"));
    for(const k of alt) console.log(k===null?"  · exact hu":`  · exact False.elim (certificateSound _ ok${j}_${k} ru _ (by decide) hu)`);
   }
 }
 const n=rows.length;
 console.log(`theorem rewind {x0 ${Array.from({length:n},(_,i)=>"x"+(i+1)).join(" ")} : Cfg}
    (r : Reach x0) (h : patternHolds p0 x0)`);
 for(let j=1;j<=n;j++){
  const [q,[[i,b]]]=p[j]; if(i!==0) throw Error();
  console.log(`    (s${j} : step x${j} = some x${j-1})
    (m${j} : x${j}.mode = ${M(q)} ∧ x${j}.tape 0 = ${B(b)})`);
 }
 console.log(`    : Reach x${n} := by`);
 for(let j=1;j<=n;j++){
  console.log(`  obtain ⟨u,ru,w,pat⟩ := go${j-1} ${j===1?"r h":`r${j-1} h${j-1}`}
  have eq : u = x${j} := samePred w s${j} ((show u.mode = ${M(p[j][0])} from pat.1).trans m${j}.1.symm)
    ((pat.2 (0,${B(p[j][1][0][1])}) (by decide)).trans m${j}.2.symm)
  rw [eq] at ru pat`);
  if(j<n) console.log(`  have r${j} := ru\n  have h${j} := pat\n  clear u ru w pat eq`);
 }
 console.log(`  exact ru\n#print axioms rewind\nend BB6.H452.ShortRail.Stencil.${id}\n`);
}
