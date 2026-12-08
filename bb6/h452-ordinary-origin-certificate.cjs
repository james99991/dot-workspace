"use strict";
// Produce guarded, kernel-checkable D2 ordinary return certificates.
// Input JSONL comes from the independent counted model; neither its
// counts nor its arithmetic substitutions are trusted by the proof.
const A=require("node:assert/strict"),fs=require("node:fs");
const nums=xs=>"["+xs.join(",")+"]";
const pow=k=>4n**BigInt(k);
function fromTenth(){
 let N=67108864n,i=5987798184869n;
 let w=[188839971545n,21505104108n,334986432n,1197798492n,9392214334n,424212870n,
   8485634n,209768n,191898n,6980n,12168n,2n];
 return project({N,i,w},30);
}
function project({N,i,w},count){
 const R=[];
 // Every proposed step is rechecked in Lean, including the guard.
 for(let k=0;k<=count;k++){
  const h=w.length,ser=v=>["W",String(v)];
  const l=[["O","3"],...w.slice(0,-1).flatMap(v=>[ser(v),["Z","2"]]),
     ser(w.at(-1)),["O","2"]];
  R.push({i:String(i),s:{q:4,l,r:[ser(2n),["O","2"],ser(N),["O","2"],ser(10n)]}});
  if(k===count)break;
  const D=j=>N/pow(j+1),n1=4n*N;
  w=[2303n*n1/8n+4824759n,...w.map((z,j)=>j===0?
    z+2n-D(0)-(1039n*N/8n-775823n)/3n:j===h-1?z:z-7n*D(j)/2n)];
  i+=29988n*N+84n*BigInt(h)+137250930n;
  N=n1;
 }
 return R;
}
const file=process.argv[2], projected=file==="--from-counted";
let data,first,end,come;
if(projected){
 const source=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
 const count=Number(process.argv[4]);
 A(Number.isSafeInteger(count)&&count>=0);
 data=project(vals(source),count);first=0;end=count;come=process.argv[5]??"--seed";
}else{
 data=file?fs.readFileSync(file,"utf8").trim().split("\n").map(JSON.parse):fromTenth();
 first=Number(process.argv[3]??(file?2:0));end=Number(process.argv[4]??data.length-1);
 come=process.argv[5]??"dTwoTenthDonorMacroAt";
}
const h0=i=>"ordinaryOrigin_"+i;
function vals(x){
 const {q,l,r}=x.s;
 A.equal(q,4);
 A.deepEqual(r.map(([k,a],i)=>i===2?k:k+a),["W2","O2","W","O2","W10"]);
 const w=l.filter(([t])=>t==="W").map(x=>BigInt(x[1])),N=BigInt(r[2][1]);
 A.deepEqual(l,[["O","3"],...w.flatMap((v,i)=>i===w.length-1?[["W",String(v)]]:[["W",String(v)],["Z","2"]]),["O","2"]]);
 A.equal(w.at(-1),2n);A.equal(N,pow(w.length+1));A(w.length>=10);
 return {N,w,i:BigInt(x.i)};
}
const fmt=xs=>xs.map((v,i)=>`(.W,${v-1n})`+(i+1<xs.length?",(.Z,1)":"")).join(",");
const conf=({N,w})=>`⟨.mEL,[(.O,2),${fmt(w)},(.O,1)],[(.W,1),(.O,1),(.W,${N-1n}),(.O,1),(.W,9)]⟩`;
const half=v=>{A(v>=0n && v%2n===0n);return v/2n;};
console.log("section\nset_option maxHeartbeats 0\nset_option maxRecDepth 65536");
for(let j=first;j<=end;j++)console.log(`def ${h0(j)} : Config := ${conf(vals(data[j]))}\n`);
console.log(`local instance : DecidableEq Config := by
  letI : ∀ (M L R : Type) [DecidableEq M] [DecidableEq L] [DecidableEq R],
      DecidableEq (GLCState M L R) := @fun _ _ _ _ _ _ a b =>
    decidable_of_iff (a.mode=b.mode ∧ a.L=b.L ∧ a.R=b.R) (by cases a; cases b; simp)
  infer_instance
private theorem ordinaryCast {i j : Nat} {s t : Config} (h : MacroAt i s)
    (hi : i=j) (hs : s=t) : MacroAt j t := hi ▸ hs ▸ h
`);
for(let j=first;j<end;j++){
 const p=vals(data[j]),q=vals(data[j+1]),{N,w,i}=p,h=w.length,P=pow(h-3);
 const f=28n,x=half(w[0]-64n*P-1n);
 const Y=w.slice(1,-1).map((w,k)=>half(w-16n*pow(h-3-k)-2n));
 const [y,z,...xs]=Y;
 const P1=4n**BigInt(h-5),x1=half(2n*x+2n-256n*P1-2n*f*pow(h-2));
 const Y1=w.slice(1,-1).map((w,k)=>half(w-(16n+4n+2n*f)*pow(h-3-k)-2n));
 const [y1,z1,u,v,t,a,b,c,...U]=Y1;
 const [t0,s0]=Y1,[g,l]=Y1.slice(-2),Ast=Y1.slice(2,-2).reverse();
 const Q=pow(Ast.length+2),m=16n*(f-12n)-32n;
 A.equal(N,1024n*Q);
 A(64n*Q+(122n*N-767210n)/6n+N<=m*Q+x1+1n+1434n);
 const X=m*Q+x1+1435n-(122n*N-767210n)/6n-N-64n*Q;
 const out=[1179136n*Q+4824759n,2n*X+2n,...Y1.map((v,k)=>(2n*(f-18n))*pow(h-3-k)+2n*v+2n),2n];
 A.deepEqual(q.w,out);
 A.equal(q.N,4n*N);
 const t1=115200n*P+24n*BigInt(xs.length+1)+4510n;
 const mid=`⟨.mEL,[(.O,2),${fmt(w.map((v,j)=>j===w.length-1?v:v-N/pow(j+1)+(j===0?2n:0n)))},(.O,1)],
      [(.W,1),(.O,1),(.W,${2n*N-27n}),(.O,1),(.W,97),(.O,1),(.W,${16n*N-31n}),(.O,1),(.W,129)]⟩`;
 const mIdx=i+t1;
 const t2=29538n*N+60n*BigInt(U.length)+137247092n;
 A.equal(q.i,i+t1+t2);
 console.log(`private theorem ${h0(j)}_to_next (H : MacroAt ${i} ${h0(j)}) :
    MacroAt ${q.i} ${h0(j+1)} := by
  have F := dTwoToDFourGeometric (n:=${i}) ${x} ${y} ${z} ${nums(xs)}
    (ordinaryCast H rfl (by decide +kernel))
  have K : MacroAt ${mIdx} ${mid} := ordinaryCast F (by decide +kernel) (by decide +kernel)
  have G := dFourDeepOrdinaryToD2 (n:=${mIdx}) ${f} ${x1} ${y1} ${z1} ${u} ${v} ${t} ${a} ${b} ${c} ${g} ${l} ${s0} ${t0} ${nums(U)} ${nums(Ast)}
    (by decide) (by decide +kernel)
    (by decide +kernel) (ordinaryCast K rfl (by decide +kernel))
  exact ordinaryCast G (by decide +kernel) (by decide +kernel)
`);
}
const binder=come==="--seed"?` (seed : MacroAt ${vals(data[first]).i} ${h0(first)})`:"";
console.log(`theorem h452OrdinaryOriginThrough${binder} : MacroAt ${vals(data[end]).i} ${h0(end)} := by`);
console.log(`  have H${first} : MacroAt ${vals(data[first]).i} ${h0(first)} := ${binder?"seed":come}`);
for(let j=first;j<end;j++) console.log(`  have H${j+1} := ${h0(j)}_to_next H${j}`);
console.log(`  exact H${end}\n#print axioms h452OrdinaryOriginThrough\nend`);
