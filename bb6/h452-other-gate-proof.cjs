"use strict";
const A=require("node:assert/strict");const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g).flatMap((op,i)=>op==="---"?[]:[{from:i>>1,read:String(i%2),to:op.charCodeAt(2)-65,d:op[1]==="R"?1:-1,w:op[0]}]);
const pat=(q,L,R,word)=>[q,L,R,word];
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

const id=process.argv[2]??"110010", R=process.argv[3]??"1001100";
A(["110010","1110010","1100111","11100111"].includes(id));
A(["1001100","1001101","1011011","1011110"].includes(R));
const namespace="BB6.H452.OtherGate.L"+id+".R"+R;
const P=([q,l])=>"⟨."+"ABCDEF"[q]+",["+l.map(([i,b])=>"("+i+","+(b==="1"?"true":"false")+")").join(",")+"]⟩";
function dead(p,cap=1000){
 const repr=p=>JSON.stringify(p), seen=new Map([[repr(p),p]]);
 for(const [k,q] of seen){
   if(q[0]===0&&q[1].every(x=>x[1]==="0")||seen.size>cap)return null;
   for(const z of orderParents(q)){
     const k=repr(z);if(!seen.has(k))seen.set(k,z);
   }
 }
 return [...seen.values()];
}
const count={nodes:0,lemmas:0}, leaves=[];
function build(p,depth){
 const idx=count.nodes++, node={idx,p,depth,kids:[]};A(depth<=8);
 if(depth>=6&&p[0]===2){leaves.push(node);return node;}
 for(const q of orderParents(p)){
   const cert=dead(q);
   if(cert)node.kids.push({cert});
   else node.kids.push(build(q,depth+1));
 }
 A(node.kids.some(x=>!x.cert),JSON.stringify(node));
 return node;
}
const root=build(orderRoot(atGate(id,R)),0);
console.error(JSON.stringify({id,R,leaves:leaves.map(x=>[x.depth,x.p,x.idx]),nodes:count.nodes}));
const emit=console.log;
emit(`import H452ShortRailSupport
namespace ${namespace}
open BB6.H452.Backward BB6.H452.ShortRail
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private theorem rejectBlank {p : Pat} (hb : rejectsBlank p = true) : ¬ patternHolds p blank := by
  intro hp
  have hm : p.mode = .A := hp.1.symm
  have ha : p.cells.any (fun x => x.2)=true := by simpa [rejectsBlank,hm] using hb
  obtain ⟨x,hx,hb⟩ := List.any_eq_true.mp ha
  have hc : false = x.2 := hp.2 x hx
  simp [← hc] at hb`);
const leafName=x=>"p"+x.idx;
function install(x){
 emit(`def p${x.idx} : Pat := ${P(x.p)}`);
 for(const [i,y] of x.kids.entries()){
   if(!y.cert)install(y);else{
    const c=`d${x.idx}_${i}`;
    emit(`private def ${c} : List Pat := [${y.cert.map(P).join(",\n")}]
private theorem ${c}OK : certificateOK ${c}=true := by decide +kernel`);
   }
 }
 if(!x.kids.length){x.ends=[x];return;}
 x.ends=x.kids.flatMap(y=>y.ends??[]);
 emit(`private theorem back${x.idx} : back p${x.idx} = [${x.kids.map((y,i)=>y.cert?`(d${x.idx}_${i}.head (by decide))`:leafName(y)).join(",")}] := by decide`);
}
install(root);
function form(v,x,n){return `(∃ u, Reach u ∧ patternHolds ${leafName(x)} u ∧ walk ${n} u = some ${v})`;}
const join=(x,v)=>x.ends.map(y=>form(v,y,y.depth-x.depth)).join(" ∨ ");
function lift(x){
 for(const y of x.kids)if(!y.cert)lift(y);
 emit(`${x===root?"":"private "}theorem origins${x.idx} {s : Cfg} (r : Reach s) (h : patternHolds p${x.idx} s) :
  ${join(x,"s")} := by`);
 if(!x.kids.length){emit("  exact ⟨s,r,h,rfl⟩");return;}
 emit(`  cases r with
  | initial =>
    exact False.elim (rejectBlank (p:=p${x.idx}) (by decide) h)
  | next r sStep =>
    obtain ⟨q,hq,pq⟩ := backSound sStep h
    simp only [back${x.idx},List.mem_cons,List.mem_nil_iff,or_false] at hq`);
 if(x.kids.length===1){emit("    subst q");}
 else emit("    rcases hq with "+x.kids.map(()=>"rfl").join("|"));
 for(const [i,y] of x.kids.entries()){
   const line=x.kids.length===1?"    ":"    · ";const indent=x.kids.length===1?"    ":"      ";
   if(y.cert){const d=`d${x.idx}_${i}`;emit(line+`exact False.elim (certificateSound _ ${d}OK r _ (by decide) pq)`);continue;}
   const paths=y.ends.map((_,j)=>`⟨u,ru,has,w⟩`);
   emit(line+`obtain ${paths.join("|")} := origins${y.idx} r pq`);
   for(const z of y.ends){
    let h="⟨u,ru,has,walkJoin (n := 1) w (by simp [walk,sStep])⟩";
    const j=x.ends.indexOf(z);
    if(j!==x.ends.length-1)h="Or.inl "+h;
    for(let k=0;k<j;k++)h="Or.inr ("+h+")";
    emit(indent+(y.ends.length===1?"":"· ")+"exact "+h);
   }
 }
}
lift(root);
emit(`#print axioms origins0
end ${namespace}`);
