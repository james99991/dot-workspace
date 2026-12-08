"use strict";
/*
 * Build a Lean certificate for H452's fixed mixed band. The counted
 * interpreter proposes concrete affine stencils; Lean rechecks every
 * literal transition and every paid core over arbitrary natural
 * parameters and an arbitrary nonempty protected tail.
 *
 * The seed numbers are lower bounds, not reachable-tape claims.
 * Each named width is the indicated physical width plus 2*x.
 * Optional --audit takes JSON arrays of 265 exact counted snapshots.
 */
const A = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const root = process.env.H452_ROOT || __dirname;
const {step} = require(path.resolve(root,"h452-frontier-big.cjs"));
const {skipCountOnly:skip} = require(path.resolve(root,"h452-fast-counted.cjs"));
const B=2n**40n, P=44;
const sentinelL=[["Z",1n],["W",1n],["Z",1n],["W",B+832n],["O",73n],["W",48n]];
const suffixArgs = process.argv.slice(2);
const vars = [{"name":"l3","side":"l","i":3,"base":"76250534"},{"name":"l7","side":"l","i":7,"base":"19062634"},{"name":"l11","side":"l","i":11,"base":"4765659"},{"name":"l13","side":"l","i":13,"base":"1191417"},{"name":"l15","side":"l","i":15,"base":"297856"},{"name":"l19","side":"l","i":19,"base":"74464"},{"name":"l21","side":"l","i":21,"base":"18618"},{"name":"l23","side":"l","i":23,"base":"4656"},{"name":"l27","side":"l","i":27,"base":"1164"},{"name":"l29","side":"l","i":29,"base":"293"},{"name":"l31","side":"l","i":31,"base":"75"},{"name":"l35","side":"l","i":35,"base":"19"},{"name":"l37","side":"l","i":37,"base":"7"},{"name":"l41","side":"l","i":41,"base":"2"},{"name":"r3","side":"r","i":3,"base":"305002136"}].map(v=>({...v,base:BigInt(v.base)}));
const L0 = [["O","3",-1],["W","1",-1],["Z","1",-1],["W","76250534",0],["O","2",-1],["W","1",-1],["Z","1",-1],["W","19062634",1],["O","2",-1],["W","1",-1],["Z","1",-1],["W","4765659",2],["Z","1",-1],["W","1191417",3],["Z","1",-1],["W","297856",4],["O","2",-1],["W","1",-1],["Z","1",-1],["W","74464",5],["O","2",-1],["W","18618",6],["O","2",-1],["W","4656",7],["O","2",-1],["W","1",-1],["Z","1",-1],["W","1164",8],["O","2",-1],["W","293",9],["Z","1",-1],["W","75",10],["Z","1",-1],["W","1",-1],["Z","1",-1],["W","19",11],["Z","1",-1],["W","7",12],["Z","1",-1],["W","1",-1],["Z","1",-1],["W","2",13],["O","2",-1],["W","1",-1]].map(([t,w,i])=>[t,BigInt(w),i]);
const right0 = [["O","1",-1],["Z","1",-1],["O","1",-1],["W","305002136",14]].map(([t,w,i])=>[t,BigInt(w),i]);
const ends=[B+2n,B+1002n,B+96002n]; // three protected physical even widths
const ser=x=>JSON.stringify(x,(_,x)=>typeof x==="bigint"?String(x):x);
const readPoint=(xs)=>R=>xs.map(([t,v,j])=>[t,v+(j<0?0n:R[j])]);
const corePack=V=>V.flatMap(w=>[["O",2n],["W",w]]);
const cap=BigInt(264);
function replay(args,suffix=ends,sentinel=sentinelL){
 let s={q:1,l:[...readPoint(L0)(args),...sentinel],r:[...readPoint(right0)(args),...corePack(suffix)]};
 let spent=0n, out=[];
 for(let i=0;i<=264;i++){
  const j=skip(s), kind=j?(s.l[1][1]>1n?"T":"S"):"L";
  const expected=suffix.map((v,k)=>v+(k===suffix.length-1?1n:-1n)*spent*4n**BigInt(k));
  A.deepEqual(s.r.slice(-2*suffix.length),corePack(expected),ser({i,kind,spent}));
  A.deepEqual(s.l.slice(-sentinel.length),sentinel,ser({i,kind}));
  const L=s.l.slice(0,-sentinel.length),R=s.r.slice(0,-2*suffix.length), coreLen=kind==="L"?undefined:(R.length-2)/2;
  out.push({q:s.q,L,R,spent,kind,coreLen});
  if(i<264){
   if(kind!=="L"){
    A(s.q===1&&R[0][0]==="O"&&R[1][0]==="Z"&&R[2][0]==="O");
    spent+=(kind==="T"?4n:2n)*4n**BigInt(coreLen);
   }
   s=j??step(s); A(s,ser({i,kind}));
  }
 }
 return out;
}
const zero=vars.map(()=>0n), g=replay(zero);
const basis=vars.map((_,j)=>replay(zero.map((_,i)=>i===j?2n:0n)));
const exact=g.map((s,i)=>{
 let out={...s},count=0;
 for(const k of ["L","R"])out[k]=s[k].map(([t,v],pos)=>{
  let w=-1;
  for(let j=0;j<vars.length;j++){
    const u=basis[j][i];A.equal(u[k][pos][0],t);
    const d=u[k][pos][1]-v;if(d!==0n){A(d===2n&&w===-1);w=j}
  }
  return [t,v,w];
 });
 return out;
});
function verify(base,source){
 for(let i=0;i<=264;i++){
  const s=source[i], x=exact[i]; A.equal(s.q,x.q); A.equal(s.kind,x.kind); A.equal(s.spent,x.spent);
  for(const k of ["L","R"])A.deepEqual(s[k],readPoint(x[k])(base),ser([i,k]));
 }
}
for(const v of [3n,48n,330n]){let test=vars.map((_,i)=>2n*(v+BigInt(i*i)));verify(test,replay(test,[B+1002n,B+52222n,B+351550n,B+363662n]));}
for(const f of suffixArgs.filter(a=>a!=="--summary"&&a!=="--audit")){
 const raw=JSON.parse(fs.readFileSync(f,"utf8"));
 const a=vars.map(x=>BigInt(raw[0][x.side][x.i][1])-x.base);A(a.every(x=>x>=0n&&x%2n===0n));
 const L=raw[0].l.slice(P), R=raw[0].r.slice(right0.length);
 for(let i=0;i<=264;i++){
  const x=exact[i], s=raw[i];A(s.kind===x.kind&&s.q===x.q);
  A.deepEqual(s.l.slice(x.L.length),L);
  A.deepEqual(s.l.slice(0,x.L.length).map(([z,w])=>[z,BigInt(w)]),readPoint(x.L)(a));
  A.deepEqual(s.r.slice(0,x.R.length).map(([z,w])=>[z,BigInt(w)]),readPoint(x.R)(a));
  const tail=s.r.slice(x.R.length);
  A.equal(tail.length,R.length);
  for(let p=0;p<R.length;p++){
   A.equal(tail[p][0],R[p][0]);A.equal(BigInt(tail[p][1]),BigInt(R[p][1])+(p%2===0?0n:(p+1===R.length?1n:-1n)*x.spent*4n**BigInt((p-1)/2)));
  }
 }
}
const expectedCores = [[0,"S"],[8,"T"],[27,"T"],[57,"S"],[76,"S"],[84,"T"],[103,"T"],[122,"S"],[130,"T"],[149,"S"],[157,"T"],[176,"T"],[195,"S"],[214,"S"],[244,"S"],[263,"T"]];
A.deepEqual(exact.flatMap((s,i)=>s.kind==="L"?[]:[[i,s.kind]]), expectedCores);
A.equal(exact[264].spent,1220008536n);
if (suffixArgs.includes("--summary")) {
 console.log(ser({variables:vars, cores:expectedCores,protectedSuffixBill:exact[264].spent,
                 literal:264-expectedCores.length}));
} else {
 emitLean({vars,rows:exact});
}

function emitLean(d) {
const s=d.rows, vs=d.vars.map(v=>v.name), names=vs.join(" ");
const mode=["mAR","mBR","mCL","_","mEL","mFL"];
const spent=x=>BigInt(x.spent);
const wt=([t,v,i],shift=0n)=>{
 v=BigInt(v)-1n+BigInt(shift);A(v>=0n,JSON.stringify([t,''+v,i]));
 return i<0?""+v:`2*${vs[i]}+${v}`;
};
const fmt=a=>`(.${a[0]},${wt(a)})`;
const chain=(a,t)=>a.map(fmt).concat([t]).join("::");
const rtail=x=>`(corePack (clockSweep ${x.spent} R))`;
const st=(x,q=rtail(x))=>`⟨.${mode[x.q]},${chain(x.L,"T")},${chain(x.R,q)}⟩`;
const basic=(x,a,b,t)=>`⟨.${mode[x.q]},${chain(a,"T")},${b?t:chain(x.R,t)}⟩`;
const width=x=>x.R.filter(t=>t[0]==="W");
const natlist=a=>"["+a.map(x=>typeof x==="string"?x:wt(x)).join(",")+"]";
const litTac="by (simp [stepMacro,pushOL,pushWL,pushZ1L,pushZL,pushOR,pushZ1R,pushWR,push01PairsR,repZOR,tailOL,tailWL,tailZL,tailOR,tailZR,tailWR,Nat.add_mod,Nat.mul_mod,Nat.add_assoc] <;> first | omega | (split <;> simp only [List.cons.injEq,Prod.mk.injEq,and_true,true_and,Nat.reduceAdd] <;> omega))";
const cix=s.map((x,i)=>x.kind==="L"?-1:i).filter(j=>j>=0);
A.equal(cix.length,16);
const budget=s.at(-1).spent;
const time=[];
for(let i=0;i<264;i++){
 let x=s[i]; if(x.kind==="L"){if(typeof time.at(-1)==="number")time[time.length-1]++;else time.push(1);}
 else time.push(`${x.kind==="T"?"coreCount":"shortCount"} (R.length+${x.coreLen-1})`);
}
const recipe=[];
const stencils=new Map();
const dataFmt=(x,vec,z)=>vec.map(x).concat([z]).join("::");
function literal(i){
 const a=s[i],b=s[i+1];
 let ls=[], rs=[], keep={}, tail={};
 for(const k of ["L","R"]){
  const F=a[k], G=b[k];let count=0;
  while(count<F.length&&count<G.length&&ser(F[F.length-1-count])===ser(G[G.length-1-count]))count++;
  // A bounded amount of unchanged look-ahead is kept explicit.
  count=Math.max(0,count-4);
  keep[k]=[F.slice(0,F.length-count),G.slice(0,G.length-count)];
  tail[k]=F.slice(F.length-count);
 }
 const min=new Map();
 for(const X of Object.values(keep))for(const Y of X)for(const e of Y)if(e[2]>=0){
  const v=BigInt(e[1])-1n;
  if(!min.has(e[2])||min.get(e[2])>v)min.set(e[2],v);
 }
 const nn=[...min.keys()].sort((a,b)=>a-b);
 const shift=new Map(nn.map(j=>{
   const m=min.get(j), low=m<2n?m:2n+(m%2n);
   return [j,(m-low)/2n];
 }));
 const stx=([t,v,k])=>`(.${t},${k<0?"":`2*u${nn.indexOf(k)}+`}${BigInt(v)-1n-(k<0?0n:2n*shift.get(k))})`;
 
 const empty=tail.R.length===0;
 const cfg=(mode0,t)=>`⟨.${mode[mode0]},${dataFmt(stx,keep.L[t],"LT")},${dataFmt(stx,keep.R[t],empty?"(.O,1)::(.W,p)::RT":"RT")}⟩`;

 const pattern=`stepMacro ${cfg(a.q,0)} = some ${cfg(b.q,1)}`;
 if(!stencils.has(pattern))stencils.set(pattern,{nm:`h452MixedLiteral${stencils.size}`,len:nn.length,empty});
 const {nm}=stencils.get(pattern);
 const app=[...nn.map(j=>shift.get(j)?`(${vs[j]}+${shift.get(j)})`:vs[j]),
   `(${chain(tail.L,"T")})`,`(${chain(tail.R,"(corePack P)")})`];
 recipe[i]={nm,app,empty,tail:tail.R};
}
for(let i=0;i<264;i++)if(s[i].kind==="L")literal(i);
console.log("section\nset_option maxRecDepth 65536\nset_option maxHeartbeats 1500000\nset_option linter.unusedSimpArgs false");
for(const [ty,{nm,len,empty}] of stencils){const p=Array.from({length:len},(_,j)=>`u${j}`).concat(empty?["p"]:[]);
 console.log(`theorem ${nm} ${p.length?`(${p.join(" ")} : Nat)`:""} (LT : List (TokL × Nat)) (RT : List (TokR × Nat)) :
    ${ty} := ${litTac}`);
}
console.log("def h452PostBandMixedTime (R : List Nat) : Nat :=\n  "+time.join("+"));
console.log(`theorem dTwoPostBandMixedTimeExact (R : List Nat) :
    h452PostBandMixedTime R+8=1372509603*4^(R.length+1) := by`);
for(const [i,K] of cix.entries()){
  const x=s[K], op=x.kind==="T"?"coreCount":"shortCount";
  console.log(`  have E${i} := ${op}_formula (R.length+${x.coreLen-1})`);
}
console.log(`  simp only [Nat.pow_add,Nat.reducePow] at ${cix.map((_,i)=>"E"+i).join(" ")}
  simp only [h452PostBandMixedTime,Nat.pow_succ]
  omega
#print axioms dTwoPostBandMixedTimeExact`);
console.log(`def h452PostBandMixedResult (${names} : Nat) (T : List (TokL × Nat)) (R : List Nat) : Config :=
  ${st(s[264])}`);
const parts=[];
const ops=[], circuitClock=[];
for(let j=0;j<cix.length;j++){
  const start=cix[j],end=cix[j+1]??264;
  ops.push([start,start+1]);
  // Small theorems keep the kernel's proof terms shallow even
  // when many weighted lookups use large literal byte counts.
  for(let k=start+1;k<end;k+=4)ops.push([k,Math.min(end,k+4)]);
}
for(let j=0;j<ops.length;j++){
  const [start,end]=ops[j], hName=`bH452PostBandMixedPart${j}`;
  const c=s[start].kind==="T"?"coreCount":"shortCount";
  const dt=end-start;
  const item=s[start].kind==="L"?String(dt):`${c} (R.length+${s[start].coreLen-1})`;
  const finalTime=`n+${item}`;
  circuitClock.push(item);
  parts.push(hName);
  console.log(`theorem ${hName} {n : Nat} (${names} : Nat) (T : List (TokL × Nat)) (R : List Nat)
    (B : ClockBudget ${budget} R)
    (H : MacroAt n ${st(s[start])}) :
    MacroAt (${finalTime}) ${st(s[end])} := by`);
  console.log("  have NR : R≠[] := by intro Z; subst R; exact B");
  let count=0,timeExpr="n";
  for(let i=start;i<end;i++){
 const x=s[i],y=s[i+1];let old=i!==start?"h"+i:"H";
 if(x.kind==="L"){
  ++count;
  const o=recipe[i];
  const sub=o.empty?`
    cases E : clockSweep ${x.spent} R with
    | nil =>
      have Z := clockSweep_length ${x.spent} R
      rw [E] at Z
      exact (NR (List.length_eq_zero_iff.mp Z.symm)).elim
    | cons p P =>
      simpa only [E,corePack,Nat.mul_add,Nat.add_assoc,Nat.reduceAdd] using
        ${o.nm} ${o.app.slice(0,-2).join(" ")} p ${o.app.at(-2)} (corePack P)`:`
    simpa only [Nat.mul_add,Nat.add_assoc,Nat.reduceAdd] using
      ${o.nm} ${o.app.slice(0,-1).join(" ")} (${chain(o.tail,`(corePack (clockSweep ${x.spent} R))`)})`;
  console.log(`  have h${i+1} : MacroAt (${timeExpr}+${count}) ${st(y)} := .next ${old} (by${sub})`);

 }else{
  const P=width(x), q=x.kind==="T"?4:2;
  A.equal(P.length,x.coreLen);
  const post=width(y);
  A.equal(post.length,P.length);
  const D=natlist(P);
  const rhs=`(clockSweep ${x.spent} R)`;
  const cap=BigInt(q)*4n**BigInt(P.length);
  A.equal(spent(x)+cap,spent(y));
  if(count){timeExpr+="+"+count;count=0;}
  const dep=P.map((v,j)=>{
    A(v[2]>=0);
    const qj=BigInt(q)*4n**BigInt(j), c=BigInt(v[1])-1n;
    return [qj,`(h452MixedDepositRail ${qj} ${c} ${vs[v[2]]} rfl (Nat.le_of_ble_eq_true rfl))`];
  });
  const pr0=P.reduceRight((f,v,j)=>{
    const [qj,d]=dep[j];
    return `(h452MixedDepositBudgetCons ${qj} ${4n*qj} (${wt(v)}) ${natlist(P.slice(j+1))} rfl ${d} ${f})`;
  },"trivial");
  console.log(`  have s${i} : ${x.spent}+${q}*4^${D}.length=${y.spent} := by
    have Hlen : ${D}.length=${P.length} := rfl
    have H := congrArg (fun z : Nat => (${x.spent} : Nat)+${q}*(4 : Nat)^z) Hlen
    exact H.trans (show (${x.spent} : Nat)+${q}*4^${P.length}=${y.spent} from rfl)
  have b${i} : ClockBudget ${q} (${D}++${rhs}) := by
    apply (dTwoFloorCoreBudgetPullback ${x.spent} ${q} ${D} R NR rfl).2
    exact ⟨${pr0},s${i}.symm ▸ (clockBudgetMono (Nat.le_of_ble_eq_true rfl : ${y.spent}≤${budget}) R B)⟩`);
  let a,side;
  if(x.kind==="T"){
   a=wt(x.L[1],-2n);
   side=x.L.slice(2);
  }else{
   a=wt(x.L[3]);side=x.L.slice(4);
  }
  const op=x.kind==="T"?"coreCount":"shortCount";
  const dOut=natlist(post.map((v,j)=>wt(v,j===0?-1n:0n)));
  const rightOut=natlist(post.slice(1));
  const tail=natlist(P.slice(1));
  const target=post.map((v,j)=>wt(v,j===0?-1n:0n));
  const pr1=P.reduceRight((f,v,j)=>{
    const w=post[j],cost=BigInt(q)*4n**BigInt(j);
    A(v[2]>=0&&v[2]===w[2]);
    const dd=`(h452MixedAffineSub ${vs[v[2]]} ${BigInt(v[1])-1n} ${cost} ${BigInt(w[1])-1n-(j===0?1n:0n)} rfl)`;
    return `(h452MixedDepositSweepCons ${cost} ${4n*cost} (${wt(v)}) (${target[j]}) ${natlist(P.slice(j+1))} ${natlist(target.slice(j+1))} rfl ${dd} ${f})`;
  },"rfl");
  console.log(`  have d${i} : dTwoFloorDepositSweep ${q} ${D} = ${dOut} := ${pr1}`);
  const clockterm=`${op} (R.length+${P.length-1})`;
  console.log(`  have c${i} := bH452Mixed${x.kind==="T"?"Tall":"Short"}Prefix (${a}) (${wt(P[0])}) (${wt(post[0],-1n)})
    ${x.spent} ${y.spent} ${P.length-1} ${tail} ${rightOut} R (${chain(side,"T")})
    NR b${i} d${i} s${i} rfl
    (by simpa only [corePack,List.cons_append,List.nil_append,Nat.add_assoc,Nat.reduceAdd] using ${old})
  have h${i+1} : MacroAt (${timeExpr}+${clockterm}) ${st(y)} := by
    simpa only [corePack,List.cons_append,List.nil_append,Nat.add_assoc,Nat.reduceAdd] using c${i}`);
  timeExpr+="+"+clockterm;
 }
}
  console.log(`  exact h${end}
`);
}
console.log(`theorem bH452PostBandMixed {n : Nat} (${names} : Nat) (T : List (TokL × Nat)) (R : List Nat)
    (B : ClockBudget ${budget} R)
    (H : MacroAt n ${st(s[0])}) :
    MacroAt (n+h452PostBandMixedTime R) ${st(s[264])} := by`);
for(let j=0;j<parts.length;j++)console.log(`  have m${j} := ${parts[j]} ${names} T R B ${j?"m"+(j-1):"H"}`);
console.log(`  have E : n+${circuitClock.join("+")}=n+h452PostBandMixedTime R := by
    simp only [h452PostBandMixedTime]
    omega
  exact E ▸ m${parts.length-1}`);
console.log("\n#print axioms bH452PostBandMixed\nend");

}
