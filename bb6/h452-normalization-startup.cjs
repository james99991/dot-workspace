"use strict";
// H452 normalization startup from the first paid post-fork tall entrance.
// The fixed calls and width coefficients are proposals; emitted Lean proves
// each transition through the checked literal and paid-tall interfaces.
const A=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const root=process.env.H452_ROOT||__dirname;
const {step}=require(path.resolve(root,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.resolve(root,"h452-fast-counted.cjs"));
const ser=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
const conv=T=>T.map(([k,v])=>[k,BigInt(v)]);
const corePack=V=>V.flatMap(w=>[["O",2n],["W",w]]);
const N=427, bill=2340267456n;
const C=new Set([0, 8, 48, 56, 89, 97, 123, 138, 153, 161, 187, 202, 210, 236, 251, 266, 274, 307, 315, 348, 363, 378, 386, 412]);
const vars=[{"name": "l1", "side": "l", "i": 1, "base": "4294967296"}, {"name": "l3", "side": "l", "i": 3, "base": "4294967296"}, {"name": "l5", "side": "l", "i": 5, "base": "4294967297"}, {"name": "l7", "side": "l", "i": 7, "base": "4294967296"}, {"name": "l9", "side": "l", "i": 9, "base": "4294967297"}, {"name": "r3", "side": "r", "i": 3, "base": "4294967296"}, {"name": "r5", "side": "r", "i": 5, "base": "4294967296"}, {"name": "r7", "side": "r", "i": 7, "base": "4294967296"}, {"name": "r9", "side": "r", "i": 9, "base": "4294967296"}, {"name": "r11", "side": "r", "i": 11, "base": "4294967296"}, {"name": "r13", "side": "r", "i": 13, "base": "4294967296"}, {"name": "r15", "side": "r", "i": 15, "base": "4294967296"}, {"name": "r17", "side": "r", "i": 17, "base": "4294967296"}, {"name": "r19", "side": "r", "i": 19, "base": "4294967296"}, {"name": "r21", "side": "r", "i": 21, "base": "4294967296"}, {"name": "r23", "side": "r", "i": 23, "base": "4294967296"}, {"name": "r25", "side": "r", "i": 25, "base": "4294967296"}, {"name": "r27", "side": "r", "i": 27, "base": "4294967296"}, {"name":"r29","side":"r","i":29,"base":"4294967296"}].map(v=>({...v,base:BigInt(v.base)}));
const L0=[["O", "3", -1], ["W", "4294967296", 0], ["O", "2", -1], ["W", "4294967296", 1], ["O", "2", -1], ["W", "4294967297", 2], ["Z", "1", -1], ["W", "4294967296", 3], ["O", "1", -1], ["W", "4294967297", 4]].map(([k,v,i])=>[k,BigInt(v),i]);
const R0=[["O", "1", -1], ["Z", "1", -1], ["O", "1", -1], ["W", "4294967296", 5], ["O", "2", -1], ["W", "4294967296", 6], ["O", "2", -1], ["W", "4294967296", 7], ["O", "2", -1], ["W", "4294967296", 8], ["O", "2", -1], ["W", "4294967296", 9], ["O", "2", -1], ["W", "4294967296", 10], ["O", "2", -1], ["W", "4294967296", 11], ["O", "2", -1], ["W", "4294967296", 12], ["O", "2", -1], ["W", "4294967296", 13], ["O", "2", -1], ["W", "4294967296", 14], ["O", "2", -1], ["W", "4294967296", 15], ["O", "2", -1], ["W", "4294967296", 16], ["O", "2", -1], ["W", "4294967296", 17], ["O","2",-1],["W","4294967296",18]].map(([k,v,i])=>[k,BigInt(v),i]);
const read=(X,B)=>X.map(([k,v,i])=>[k,v+(i<0?0n:B[i])]);
const sentinel=[["Z",2n],["W",122321819894n],["Z",2n],["W",44551488292n],["O",1n],["W",3n]];
const end0=[2n**40n+4n,2n**40n+1008n,2n**41n+2n];
function replay(s,T,R){
 let spent=0n;const ans=[];
 A(R.length&&R.length%2===0);
 for(let i=0;i<=N;i++){
  const right=R.map(([k,v],j)=>[k,v+(j%2===0?0n:(j===R.length-1?1n:-1n)*spent*4n**BigInt((j-1)/2))]);
  A.deepEqual(s.r.slice(-R.length),right,ser({i,spent}));
  A.deepEqual(s.l.slice(-T.length),T,i);
  const L=s.l.slice(0,-T.length), U=s.r.slice(0,-R.length);
  const kind=C.has(i)?"T":"L", coreLen=kind==="T"?(U.length-3+1)/2:undefined;
  ans.push({q:s.q,L,R:U,spent,kind,coreLen});
  if(i===N)break;
  if(kind==="T"){
   A.equal(s.q,1);A(L[1][1]>2n);A(Number.isInteger(coreLen));
   spent+=4n*4n**BigInt(coreLen);s=skip(s);A(s,["paid",i]);
  }else{s=step(s);A(s,["literal",i]);}
 }
 A.equal(spent,bill);
 return ans;
}
const synth=(X,T=sentinel,R=corePack(end0))=>replay({q:1,l:read(L0,X).concat(T),r:read(R0,X).concat(R)},T,R);
const zero=vars.map(()=>0n), g=synth(zero), probes=vars.map((_,j)=>synth(zero.map((_,i)=>i===j?2n:0n)));
const exact=g.map((s,i)=>{
 const r={...s};
 for(const k of ["L","R"])r[k]=s[k].map(([z,v],p)=>{
  let w=-1;
  for(let j=0;j<vars.length;j++){
   const h=probes[j][i];A.equal(h[k].length,s[k].length);A.equal(h.kind,s.kind);
   const [q,D]=h[k][p];A.equal(q,z);const x=D-v;
   if(x){A(x===2n&&w===-1);w=j}
  }return [z,v,w];
 });
 return r;
});
function verify(a,points){
 for(let i=0;i<=N;i++){const x=exact[i], y=points[i];
  A.equal(x.q,y.q,i);A.equal(x.kind,y.kind,i);A.equal(x.spent,y.spent,i);
  for(const k of ["L","R"])A.deepEqual(read(x[k],a),y[k],[i,k]);
 }
}
for(const v of [3n,48n,330n]){const a=vars.map((_,i)=>2n*(v+BigInt(i*i)));verify(a,synth(a,sentinel,corePack([...end0,2n**43n+2n])));}
const args=process.argv.slice(2);
for(const f of args.filter(x=>!x.startsWith("--"))){
 let g=JSON.parse(fs.readFileSync(f,"utf8"));g=g.before??g;
 const a=vars.map(({side,i,base})=>BigInt(g[side][i][1])-base);
 A(a.every(x=>x>=0n&&x%2n===0n));
 const s={q:g.q,l:conv(g.l),r:conv(g.r)};
 verify(a,replay(s,s.l.slice(L0.length),s.r.slice(R0.length)));
}
if(args.includes("--summary"))console.log(ser({variables:vars.length,leftPrefix:L0.length,rightPrefix:R0.length,paid:C.size,literal:N-C.size,protectedBill:bill}));
else emitLean({vars,rows:exact});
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
A.equal(cix.length,24);
const budget=s.at(-1).spent;
const time=[];
for(let i=0;i<427;i++){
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
 if(!stencils.has(pattern))stencils.set(pattern,{nm:`h452StartupLiteral${stencils.size}`,len:nn.length,empty});
 const {nm}=stencils.get(pattern);
 const app=[...nn.map(j=>shift.get(j)?`(${vs[j]}+${shift.get(j)})`:vs[j]),
   `(${chain(tail.L,"T")})`,`(${chain(tail.R,"(corePack P)")})`];
 recipe[i]={nm,app,empty,tail:tail.R};
}
for(let i=0;i<427;i++)if(s[i].kind==="L")literal(i);
console.log("section\nset_option maxRecDepth 65536\nset_option maxHeartbeats 1500000\nset_option linter.unusedSimpArgs false");
for(const [ty,{nm,len,empty}] of stencils){const p=Array.from({length:len},(_,j)=>`u${j}`).concat(empty?["p"]:[]);
 console.log(`theorem ${nm} ${p.length?`(${p.join(" ")} : Nat)`:""} (LT : List (TokL × Nat)) (RT : List (TokR × Nat)) :
    ${ty} := ${litTac}`);
}
console.log("def h452NormalizeStartupTime (R : List Nat) : Nat :=\n  "+time.join("+"));
console.log(`theorem h452NormalizeStartupTimeExact (R : List Nat) :
    h452NormalizeStartupTime R+53=2632800888*4^(R.length+1) := by`);
for(const [i,K] of cix.entries()){
  const x=s[K], op=x.kind==="T"?"coreCount":"shortCount";
  console.log(`  have E${i} := ${op}_formula (R.length+${x.coreLen-1})`);
}
console.log(`  simp only [Nat.pow_add,Nat.reducePow] at ${cix.map((_,i)=>"E"+i).join(" ")}
  simp only [h452NormalizeStartupTime,Nat.pow_succ]
  omega
#print axioms h452NormalizeStartupTimeExact`);
console.log(`def h452NormalizeStartupResult (${names} : Nat) (T : List (TokL × Nat)) (R : List Nat) : Config :=
  ${st(s[427])}`);
const parts=[];
const ops=[], circuitClock=[];
for(let j=0;j<cix.length;j++){
  const start=cix[j],end=cix[j+1]??427;
  ops.push([start,start+1]);
  // Small theorems keep the kernel's proof terms shallow even
  // when many weighted lookups use large literal byte counts.
  for(let k=start+1;k<end;k+=4)ops.push([k,Math.min(end,k+4)]);
}
for(let j=0;j<ops.length;j++){
  const [start,end]=ops[j], hName=`bH452NormalizeStartupPart${j}`;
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
console.log(`theorem bH452NormalizeStartup {n : Nat} (${names} : Nat) (T : List (TokL × Nat)) (R : List Nat)
    (B : ClockBudget ${budget} R)
    (H : MacroAt n ${st(s[0])}) :
    MacroAt (n+h452NormalizeStartupTime R) ${st(s[427])} := by`);
for(let j=0;j<parts.length;j++)console.log(`  have m${j} := ${parts[j]} ${names} T R B ${j?"m"+(j-1):"H"}`);
console.log(`  have E : n+${circuitClock.join("+")}=n+h452NormalizeStartupTime R := by
    simp only [h452NormalizeStartupTime]
    omega
  exact E ▸ m${parts.length-1}`);
console.log("\n#print axioms bH452NormalizeStartup\nend");

}
