"use strict";
const A=require("node:assert/strict");const input=require("fs").readFileSync(0,"utf8").trim().split("\n").map(JSON.parse)[1];
const qs="ABCDEF";
const b=x=>x==="1"?"true":"false";
const p=([q,l])=>"⟨."+qs[q]+",["+l.map(([i,x])=>"("+i+","+b(x)+")").join(",")+"]⟩";
const stream=(w,v)=>"("+[...w].map(b).concat([v]).join(" ::: ")+")";
const cfg=([q,l,r])=>"cfg ."+qs[q]+" "+stream(l,"L")+" "+stream(r,"R");
const ns="BB6.H452.EntrancePeel."+input.namespace;
const emit=console.log;
emit("import H452ShortRailSupport\nimport H452CompressedBackward\nnamespace "+ns+
"\nopen BB6.H452.Backward BB6.H452.ShortRail\nopen BB6.H452.DeepGate (Pats Edges mergeChecks)\nopen BB6.H452.CompressedBackward\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192");
for(const {prefix:pref,cert,edges,targets} of input.groups){
 const n=cert.length;
 function arr(k,a,f,ty){const names=[];for(let i=0;i<n;i+=32){const id=pref+k+i;names.push(id);emit("private def "+id+" : Array "+ty+" := #["+a.slice(i,i+32).map(f).join(",")+"]");}return "#["+names.join(",")+"]";}
 const pat=arr("p",cert,p,"Pat"),ed=arr("e",edges,x=>"["+x.join(",")+"]","(List Nat)");
 emit(`private def ${pref}pats : Pats := ${pat}\nprivate def ${pref}edges : Edges := ${ed}`);
 const check=`checkRow ${pref}pats ${pref}edges ${n}`;
 function merge(i,j){
  const nm=pref+"c"+i+"_"+j;
  let proof="by decide";
  if(j-i>12){
   const m=Math.floor((j-i)/2);
   proof=`mergeChecks (f := ${check}) (i := ${i}) (m := ${m}) (n := ${j-i-m}) ${merge(i,i+m)} ${merge(i+m,j)}`;
  }
  emit(`private theorem ${nm} : (List.range' ${i} ${j-i}).all (${check}) = true := ${proof}`);return nm;
 }
 const ok=merge(0,n);
 for(const {q,L,R,tag,index} of targets){
  A(index>=0&&index<n);
  emit(`theorem none${tag} (L R : Stream) : ¬ Reach (${cfg([q,L,R])}) := by
  intro H
  apply exclusion ${pref}pats ${pref}edges ${n} ${ok} H ${index} (by decide)
  change patternHolds (${p(cert[index])}) _
  refine ⟨rfl,?_⟩
  intro x h
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with ${cert[index][1].map(()=>"rfl").join("|")} <;> rfl
#print axioms none${tag}`);
 }
}
emit("end "+ns);
