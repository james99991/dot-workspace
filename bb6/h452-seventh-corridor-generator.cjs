// Emits the five-piece corridor proof body (preceded by the common list lemma).
// The kernel check, not this affine generator, establishes the transition.
"use strict";
const assert=require("node:assert/strict"),{step}=require("./h452-frontier-big.cjs"),{skip}=require("./h452-fast-counted.cjs");
console.log("private theorem p7CorridorCons {a b : Nat} {U V : List Nat} (h : a=b) (k : U=V) :\n    a::U=b::V := by cases h; cases k; rfl");
const W=x=>["W",BigInt(x)],O=x=>["O",BigInt(x)],Z=x=>["Z",BigInt(x)];
const vars=["v","b0","b1","b2","b3","b4","b5","b6","b7","b8"];
const off=66797774n,TIME=134295524n;
const mark=O(147187);
const minN=1048576n, min=Array.from({length:8},(_,j)=>32n*4n**BigInt(7-j)+2n).concat(2n);
const maxd=3n;
function trace(slack){
  const [v,...B]=slack.map(BigInt),N=minN+4n*v, b=B.map((d,i)=>min[i]+2n*d);
  const a=[32n*N-92784n,10n*N-14812n,N/2n-3648n,b[0]-906n,1n,b[1]-228n,1n,b[2]-58n,b[3]-14n,1n,b[4]-5n,1n,b[5]-2n,b[6]-1n,b[7],b[8]];
  // Separators before each successive left W, including the two still untouched words.
  const tags=[O(2),O(2),O(2),O(2),Z(1),O(2),Z(1),O(2),O(2),Z(1),Z(1),Z(1),O(1),Z(2),Z(2)];
  const L=[O(3),W(a[0]),...a.slice(1).flatMap((w,j)=>[tags[j],W(w)]),mark];
  const R=[O(1),Z(1),O(1),W(256n*N-1113184n),O(2),W(3710986n)];
  let s={q:1,l:L,r:R}, i=0n,h=[];
  while(i<TIME){
    const z=skip(s,TIME-i,false);
    h.push({i,s,hops:z?.ms??0n});
    if(z){s=z;i+=z.ms;}else{s=step(s);assert(s);i++;}
    assert(h.length<2000,"Did not compress expected corridor");
  }
  h.push({i,s,hops:0n});
  const right=Array.from({length:7},(_,i)=>b[6-i]-2n*4n**BigInt(i)).concat(
    [N/2n-32792n,10n*N-131388n,32n*N-559088n,256n*N-2978400n,11171850n]);
  assert.deepEqual([s.q,s.l,s.r],[1,[O(3),W(1),Z(1),W(b[7]-2n),O(1),W(b[8]-1n),mark],
    [O(1),Z(1),O(1),W(right[0]),...right.slice(1).flatMap(w=>[O(2),W(w)])]]);
  return h;
}
const A=trace(vars.map(()=>0)),D=vars.map((_,j)=>trace(vars.map((_,i)=>+(i===j))));
const tt=vars.map((_,i)=>BigInt(3+17*i**2)), held=trace(tt);
assert.equal(A.filter(x=>x.hops).length,15);
assert.equal(A.filter(x=>x.hops).map(x=>x.i+off).join(","),
  "66797774,66798050,66798337,66798907,66800058,66802356,66806963,66816173,66834604,66908331,67203242,67793060,68972724,87847091,125595827");
for(const X of [...D,held]) assert.deepEqual(X.map(x=>[x.i,x.s.q,x.hops]),A.map(x=>[x.i,x.s.q,x.hops]));
function affine(k,side,pos,minus=1n){
  const [tag,a]=A[k].s[side][pos], coeff=D.map(x=>{const [t,b]=x[k].s[side][pos];assert.equal(t,tag);return b-a});
  assert.deepEqual(held[k].s[side][pos],[tag,a+coeff.reduce((h,x,i)=>h+x*tt[i],0n)]);
  return {tag,a:a-minus,coeff,mark:a===mark[1]&&tag==="O"};
}
function expr(a,coeff){
  assert(a>=0n&&coeff.every(n=>n>=0n));
  return [...coeff.flatMap((x,i)=>x?[(x!==1n?x+"*":"")+vars[i]]:[]),String(a)].join("+");
}
function stack(k,side,ofs=0){
  const e=A[k].s[side].slice(ofs).map((_,j)=>{
    const x=affine(k,side,ofs+j);
    return x.mark?"T":"(."+x.tag+","+expr(x.a,x.coeff)+")";
  });
  return [...e,...(e.at(-1)==="T"?[]:["[]"])].join("::");
}
const modes=["mAR","mBR","mCL",null,"mEL","mFL"];
const cfg=k=>"⟨."+modes[A[k].s.q]+","+stack(k,"l")+","+stack(k,"r")+"⟩";
const label=k=>A[k].i.toString();
const Qi=k=>A[k+1].i;
const args=vars.join(" ");
function genericStep(k){
 const row=A[k].s;
 const p=[];
 const G={q:row.q,l:row.l.map(x=>[...x]),r:row.r.map(x=>[...x])};
 for(const side of ["l","r"])for(let i=0;i<row[side].length;i++){
   const [tag,a]=row[side][i];
   if(tag!=="W") continue;
   const x=affine(k,side,i);
   if(a<1000n&&x.coeff.every(c=>c===0n)) continue;
   const val=a<16n?a:16n+a%2n;
   assert(x.coeff.every(c=>c%2n===0n));
   p.push({side,i,value:expr((a-val)/2n,x.coeff.map(c=>c/2n))});
   G[side][i][1]=val;
 }
 if(!p.length)return false;
 const outS=step(G);
 const Z=p.map(({side,i})=>{
    const f={q:G.q,l:G.l.map(x=>[...x]),r:G.r.map(x=>[...x])};
    f[side][i][1]+=2n;
    return f;
 });
 const out=Z.map(step);
 const vv=p.map((_,j)=>"z"+j);
 function cfg2(s,o){
   function ls(side){
    const e=s[side].map(([tag,a],i)=>{
      if(tag==="O"&&a===mark[1])return "T";
      const cc=o.map(g=>{const [t,b]=g[side][i];assert.equal(t,tag);return b-a});
      assert(cc.every(c=>c>=0n));
      const ex=cc.flatMap((c,j)=>c?[(c===1n?"":c+"*")+vv[j]]:[]);
      return "(."+tag+","+[...ex,String(a-1n)].join("+")+")";
    });
    return [...e,...(e.at(-1)==="T"?[]:["[]"])].join("::");
   }
   return "⟨."+modes[s.q]+","+ls("l")+","+ls("r")+"⟩";
 }
 const at=label(k),to=label(k+1);
 const exceptional=[2174946n,58798049n].includes(Qi(k));
 const w=to==="2174946"?"z2":"z1";
 const term=exceptional ?
     " := by\n    have HM : (2*"+w+"+16)%2=0 := by omega\n    have HQ : (2*"+w+"+16)/2="+w+"+8 := by omega\n    have HH : 2*("+w+"+8)=(2*"+w+"+15)+1 := by omega\n    simp [stepMacro,HM,HQ,HH,pushZ1L,pushOL,pushWL,pushOR,Nat.add_assoc] <;> omega" :
     " := by core_step";
 console.log("  have s"+to+" ("+vv.join(" ")+" : Nat) : stepMacro "+cfg2(G,Z)+"=some "+cfg2(outS,out)+term);
 console.log("  have h"+to+" : MacroAt (n+"+to+") "+cfg(k+1)+" := .next h"+at+" (by");
 console.log("    simpa only [Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc,Nat.add_zero,Nat.reduceAdd,Nat.reduceMul] using");
 console.log("      (s"+to+" "+p.map(x=>"("+x.value+")").join(" ")+"))");
 return true;
}
let cut=[0,...A.flatMap((x,i)=>x.hops&&i!==0?[i]:[]),A.length-1];
for(let part=0;part<cut.length-1;part++){
 const start=cut[part],end=cut[part+1];
 console.log("set_option maxRecDepth 8192 in\nset_option maxHeartbeats 5000000 in\nset_option linter.unusedSimpArgs false in");
 console.log("private theorem p7Corridor"+part+" {n : Nat} ("+args+" : Nat) (T : List (TokL × Nat))\n    (h"+label(start)+" : MacroAt (n+"+label(start)+") "+cfg(start)+") :\n    MacroAt (n+"+label(end)+") "+cfg(end)+" := by");
 for(let k=start;k<end;k++){
  const P=A[k],Q=A[k+1],at=label(k),to=label(k+1);
  if(!P.hops){if(genericStep(k))continue;console.log("  have h"+to+" : MacroAt (n+"+to+") "+cfg(k+1)+" := .next h"+at+" (by core_step)");continue;}
  const tall=P.s.l[1][1]>1n,j=tall?4n:2n;
  const wid=P.s.r.flatMap((_,i)=>i>=3&&i%2===1?[affine(k,"r",i)]:[]);
  const val=(w)=>expr(w.a,w.coeff);
  const str=wid.map(val);
  const rhs=wid.map((w,i)=>val({...w,a:w.a+(i===wid.length-1?1n:-1n)*j*4n**BigInt(i)}));
  console.log("  have B : ClockBudget "+j+" ["+str+"] := by");
  const indent="    ";
  for(let i=0;i<wid.length-1;i++){
   const w=wid[i],charge=j*4n**BigInt(i),v=expr(0n,w.coeff.map(x=>{assert.equal(x%2n,0n);return x/2n}));
   assert(w.a>=charge+1n&&w.a%2n===1n);
   // Normalize the affine clock head into twice an even slack plus its constant.
   console.log(indent+"have H"+i+" : "+str[i]+"=2*("+v+")+"+w.a+" := by omega");
  }
  console.log(indent+"simp only ["+wid.slice(0,-1).map((_,i)=>"H"+i)+"]");
  for(let i=0;i<wid.length-1;i++){
    const w=wid[i],charge=j*4n**BigInt(i),v=expr(0n,w.coeff.map(x=>x/2n));
    console.log(indent+"apply p7AddBudgetWord "+charge+" "+w.a+" ("+v+") <;> try decide");
  }
  console.log(indent+"change ("+str.at(-1)+") % 2 = 1");
  console.log(indent+"omega");
  console.log("  have E : clockSweep "+j+" ["+str+"]=["+rhs+"] := by");
  const paid=wid.map((w,i)=>"("+val(w)+")"+(i===wid.length-1?"+":"-")+j*4n**BigInt(i));
  console.log(indent+"change ["+paid+"]=["+rhs+"]");
  // Chain explicit head equalities; no unfolding arithmetic simp or constructor loops.
  let proof="rfl";
  for(let i=wid.length-1;i>=0;i--) proof="p7CorridorCons (show "+paid[i]+"="+rhs[i]+" by first | decide | omega) ("+proof+")";
  console.log(indent+"exact "+proof);
  console.log("  obtain ⟨z,S,E0,P⟩ := "+(tall?"corePlanOfBudget":"shortCorePlanOfBudget")+" ("+str[0]+") ["+str.slice(1)+"] B");
  console.log("  rw [E] at E0\n  obtain ⟨rfl,rfl⟩ := List.cons.inj E0");
  const l=affine(k,"l",tall?1:3,tall?3n:1n);
  console.log("  have H := (P."+(tall?"runWithNoEThree":"run")+" ("+val(l)+") (n+"+at+") ("+stack(k,"l",tall?2:4)+") h"+at+").1");
  console.log("  have h"+to+" : MacroAt (n+"+to+") "+cfg(k+1)+" := by");
  console.log("    simpa only [corePack,List.length_cons,List.length_nil, Nat.add_assoc,");
  console.log("      show "+(tall?"coreCount":"shortCount")+" "+(wid.length-1)+"="+P.hops+" by decide] using H");
 }
 console.log("  exact h"+label(end)+"\n");
}
console.log("set_option maxRecDepth 8192 in\n/-- The guarded fifteen-core corridor of sweep seven. The arbitrary suffix is preserved. -/\ntheorem bP7FixedCorridor {n : Nat} ("+args+" : Nat) (T : List (TokL × Nat))\n    (H : MacroAt n "+cfg(0)+") :\n    MacroAt (n+"+TIME+") "+cfg(A.length-1)+" := by");
console.log("  have h0 : MacroAt (n+0) "+cfg(0)+" := H");
for(let j=0;j<cut.length-1;j++){
  console.log("  have h"+label(cut[j+1])+" := p7Corridor"+j+" "+args+" T h"+label(cut[j]));
}
console.log("  exact h"+TIME+"\n\n#print axioms bP7FixedCorridor");
