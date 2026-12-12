"use strict";
const A=require("node:assert/strict");const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g).flatMap((op,i)=>op==="---"?[]:[{from:i>>1,read:String(i%2),to:op.charCodeAt(2)-65,d:op[1]==="R"?1:-1,w:op[0]}]);
const pat=(q,L,R,word)=>[q,L,R,word];
const key=([q,L,R,w])=>q+";"+L+";"+R+";"+w;
function get([q,L,R,w],x){return x<L||x>R?"?":w[x-L];}
function normalize(q,L,R,w){
 const f=w.search(/[01]/);if(f<0)return [q,0,-1,""];const s=w.length-w.match(/[?]*$/)[0].length;
 return [q,L+f,L+s-1,w.slice(f,s)];
}
function parents(p) {
 const [q,L,R,w]=p;
 return table.flatMap(h=>{
   if(h.to!==q)return [];
   const old=get(p,-h.d);if(old!=="?"&&old!==h.w)return [];
   const a=Math.min(0,L+h.d),b=Math.max(0,R+h.d);let t="";
   for(let j=a;j<=b;j++)t+=j===0?h.read:get(p,j-h.d);
   return [normalize(h.from,a,b,t)];
 });
}
const hitBlank=([q,L,R,w])=>q===0&&!w.includes("1");
function prove(p,max=50,cap=3000){
 const D=new Map(),add=(k,d,w)=>{if(!D.has(k))D.set(k,[d,w]);};
 add(key(p),0,p);
 for(const [k,[d,q]] of D){
  if(hitBlank(q))return null;
  if(D.size>cap)return null;
  for(const s of parents(q)){
    const k=key(s);
    if(D.has(k))continue;
    if(d===max)return null;
    add(k,d+1,s);
  }
 }
 return {size:D.size,depth:Math.max(...Array.from(D.values(),v=>v[0]))};
}

const allClamps=[
 [[0,"0"],[-1,"1"],[3,"0"],[8,"0"]],
 [[0,"0"],[-1,"1"],[4,"0"]],
 [[0,"0"],[-1,"1"],[3,"0"],[6,"1"]],
];
function implies(z,c){return c.every(([j,b])=>get(z,j)===b);}
function clamp(z){return z[0]===2&&allClamps.some(c=>implies(z,c));}
function sparse(p,max=120,cap=16000){
 const D=new Map(),add=(k,d,w)=>{if(!D.has(k))D.set(k,[d,w]);};
 add(key(p),0,p);
 let limit=null,deep=0,dead=0,clamps=0;
 for(const [k,[d,q]] of D){
  deep=Math.max(d,deep);
  if(hitBlank(q))return {closed:false,limit:"blank",z:q,d};
  if(D.size>cap)return {closed:false,limit:"cap",size:D.size,depth:deep};
  if(clamp(q)){clamps++;continue;}
  let pp=parents(q);
  if(pp.length===0)dead++;
  for(const s of pp){
     const k=key(s);
     if(D.has(k))continue;
     if(d===max)return {closed:false,limit:"depth",size:D.size,z:q,depth:deep};
     add(k,d+1,s);
  }
 }
 return {closed:true,size:D.size,depth:deep,dead,clamps};
}
function atGate(l,r){const w=[...l].reverse().join("");return [2,1-w.length,r.length,w+r];}

function orderRoot([q,L,R,w]){return [q,[...w].flatMap((b,i)=>b==="?"?[]:[[i+L,b]])];}
function orderParents([q,ps]){
 return table.flatMap(h=>{
  if(h.to!==q||ps.some(([i,b])=>i===-h.d&&b!==h.w))return [];
  return [[h.from,[[0,h.read],...ps.filter(x=>x[0]!==-h.d).map(([i,b])=>[i+h.d,b])]]];
 });
}
function orderClosed(p,cap=30000){
 const repr=p=>JSON.stringify(p), root=orderRoot(p), seen=new Map([[repr(root),root]]);
 for(const [k,q] of seen){
  if(q[0]===0&&q[1].every(x=>x[1]==="0")||seen.size>cap)return null;
  for(const z of orderParents(q)){
    const k=repr(z);if(!seen.has(k))seen.set(k,z);
  }
 }
 return [...seen.values()];
}
const L=process.argv[2]??"110010", blocks=Number(process.argv[3]??1);
A(blocks===1||blocks===2);
const generic=L==="111", short=L==="00111", depth=generic?4:7*blocks;
const R=generic?"101100":short?"0000":"1011001".repeat(blocks);
A(blocks===1?(generic||short||["110010","1110010","1100111","11100111"].includes(L)):
 ["1110010","11100111"].includes(L));
const namespace="BB6.H452.DeepGate."+(blocks===1?"Origin":"TwoBlockOrigin")+".L"+L;
const leanPat=([q,ps])=>"⟨."+"ABCDEF"[q]+",["+ps.map(([i,b])=>"("+i+","+(b==="1"?"true":"false")+")").join(",")+"]⟩";
function normal([q,ps]){
 const l=Math.min(...ps.map(x=>x[0])),r=Math.max(...ps.map(x=>x[0])),m=new Map(ps);
 return [q,l,r,Array.from({length:1+r-l},(_,j)=>m.get(l+j)??"?").join("")];
}
console.log(`import H452Backward
namespace ${namespace}
open BB6.H452.Backward
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem chooseParent {p q : Pat} {s : Cfg}
    (b : rejectsBlank p = true)
    (choose : ∀ r ∈ back p, ∀ {s : Cfg}, Reach s → patternHolds r s → patternHolds q s)
    (hr : Reach s) (h : patternHolds p s) : ∃ u, Reach u ∧ step u = some s ∧ patternHolds q u := by
  cases hr with
  | initial =>
    have hm : p.mode = .A := h.1.symm
    have ha : p.cells.any (fun x => x.2)=true := by simpa [rejectsBlank,hm] using b
    obtain ⟨x,hx,hb⟩ := List.any_eq_true.mp ha
    have hc : false = x.2 := h.2 x hx
    simp [← hc] at hb
  | next hr hs =>
    obtain ⟨r,rr,hh⟩ := backSound hs h
    exact ⟨_,hr,hs,choose r rr hr hh⟩
`);
let p=orderRoot(atGate(L,R));
console.log("def p0 : Pat := "+leanPat(p));
for(let i=0;i<depth;i++){
 const ps=orderParents(p);
 const main=ps.findIndex(x=>!sparse(normal(x),blocks===1?140:160,blocks===1?2500:12000).closed);
 A(main>=0);A.equal(ps.filter(x=>!sparse(normal(x),blocks===1?140:160,blocks===1?2500:12000).closed).length,1);
 const names=[];
 for(const [j,z] of ps.entries()){
   if(j===main){
     names.push("p"+(i+1));
     console.log("def "+names.at(-1)+" : Pat := "+leanPat(z));continue;
   }
   const name="dead"+i+"_"+j;
   names.push(name);
   const init=JSON.stringify(z), seen=new Map([[init,z]]);
   for(const node of seen.values())for(const w of orderParents(node)){
     const k=JSON.stringify(w);if(!seen.has(k))seen.set(k,w);
     A(seen.size<30001);
   }
   const all=[...seen.values()];
   console.error(JSON.stringify({L,i,j,rows:all.length}));
   console.log("private def "+name+" : Pat := "+leanPat(z));
   console.log("private def "+name+"Rows : List Pat := "+name+" :: ["+all.slice(1).map(leanPat).join(",\n")+"]");
   console.log("private theorem "+name+"OK : certificateOK "+name+"Rows=true := by decide +kernel");
   console.log("private theorem "+name+"Absent {s} (r : Reach s) : ¬ patternHolds "+name+" s := certificateSound _ "+name+"OK r _ (by simp ["+name+"Rows])");
 }
 console.log(`private theorem back${i} : back p${i} = [${names.join(",")}] := by decide
private theorem go${i} {s} (hr : Reach s) (hp : patternHolds p${i} s) :
    ∃ u, Reach u ∧ step u = some s ∧ patternHolds p${i+1} u := by
  refine chooseParent (by decide) ?_ hr hp
  intro r rr u hu h
  simp only [back${i},List.mem_cons,List.mem_nil_iff,or_false] at rr`);
 if(names.length>1)console.log("  rcases rr with "+names.map(()=>"rfl").join("|"));
 else console.log("  subst r");
 for(const [j,name] of names.entries())console.log("  "+(names.length>1?"· ":"")+"exact "+(j===main?"h":"False.elim ("+name+"Absent hu h)"));
 p=ps[main];
}
console.log(`def walk : Nat → Cfg → Option Cfg
  | 0, s => some s
  | n+1, s => (step s).bind (walk n)

theorem earlier${generic?"B":short?"A":"C"} {s} (hr : Reach s) (hp : patternHolds p0 s) :
    ∃ u, Reach u ∧ patternHolds p${depth} u ∧ walk ${depth} u = some s := by`);
for(let i=0;i<depth;i++)console.log("  obtain ⟨s"+(i+1)+",r"+(i+1)+",t"+(i+1)+",h"+(i+1)+"⟩ := go"+i+" "+(i===0?"hr hp":"r"+i+" h"+i));
console.log("  refine ⟨s"+depth+",r"+depth+",h"+depth+",?_⟩");
for(let j=depth;j>=1;j--){
 console.log("  rw [walk,t"+j+"]");
 if(j>1)console.log("  change walk "+(j-1)+" s"+(j-1)+" = some s");
}
console.log("  rfl");
if(generic){
 const fs=orderParents(p);A.deepEqual(fs.map(q=>q[0]),[0,4]);
 console.log(`def forkA : Pat := ${leanPat(fs[0])}
def forkE : Pat := ${leanPat(fs[1])}

theorem exactOriginFork {s} (hr : Reach s) (hp : patternHolds p0 s) :
    ∃ u, Reach u ∧ (patternHolds forkA u ∨ patternHolds forkE u) ∧ walk 5 u = some s := by
  obtain ⟨v,hv,pv,wv⟩ := earlierB hr hp
  have E : back p4=[forkA,forkE] := by decide
  cases hv with
  | initial => cases pv.1
  | next hu ht =>
    obtain ⟨q,hq,pq⟩ := backSound ht pv
    simp only [E,List.mem_cons,List.mem_nil_iff,or_false] at hq
    refine ⟨_,hu,?_,?_⟩
    · rcases hq with rfl|rfl
      · exact Or.inl pq
      · exact Or.inr pq
    · simpa [walk,ht] using wv
#print axioms exactOriginFork`);
 const aa=orderParents(fs[0]), dd=orderParents(fs[1]); A.equal(aa.length,1); A.equal(dd.length,1);
 const ee=orderParents(dd[0]); A.equal(ee.length,1);
 A.deepEqual([aa[0][0],dd[0][0],ee[0][0]],[2,3,2]);
 console.log(`def cShort : Pat := ${leanPat(aa[0])}
def middleD : Pat := ${leanPat(dd[0])}
def cLong : Pat := ${leanPat(ee[0])}`);
 for(const [a,b] of [["forkA","cShort"],["forkE","middleD"],["middleD","cLong"]]){
   console.log(`private theorem go${a} {s} (hr : Reach s) (hp : patternHolds ${a} s) :
      ∃ u, Reach u ∧ step u = some s ∧ patternHolds ${b} u := by
    refine chooseParent (by decide) ?_ hr hp
    intro r rr u hu h
    have H : back ${a} = [${b}] := by decide
    simp only [H,List.mem_cons,List.mem_nil_iff,or_false] at rr
    subst r
    exact h`);
 }
 console.log(`theorem exactCOriginFork {s} (hr : Reach s) (hp : patternHolds p0 s) :
    ∃ u, Reach u ∧ ((patternHolds cShort u ∧ walk 6 u = some s) ∨
                    (patternHolds cLong u ∧ walk 7 u = some s)) := by
  obtain ⟨v,hv,pv | pv,wv⟩ := exactOriginFork hr hp
  · obtain ⟨u,hu,tu,pu⟩ := goforkA hv pv
    exact ⟨u,hu,Or.inl ⟨pu,by simpa [walk,tu] using wv⟩⟩
  · obtain ⟨d,hd,td,pd⟩ := goforkE hv pv
    obtain ⟨u,hu,tu,pu⟩ := gomiddleD hd pd
    refine ⟨u,hu,Or.inr ⟨pu,?_⟩⟩
    rw [walk,tu]
    change walk 6 d = some s
    simpa [walk,td] using wv
#print axioms exactCOriginFork`);
}
console.log("#print axioms earlier"+(generic?"B":short?"A":"C")+"\nend "+namespace);
