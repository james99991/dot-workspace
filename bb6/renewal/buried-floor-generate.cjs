"use strict";
const A=require("assert/strict"), fs=require("fs");
const root=process.argv[2],{step}=require(root+"/h452-frontier-big.cjs"),{skipCountOnly:skip}=require(root+"/h452-fast-counted.cjs");
const seed=JSON.parse(fs.readFileSync(process.argv[3],"utf8"));
const big=x=>({q:x.q,l:x.l.map(([k,v])=>[k,BigInt(v)]),r:x.r.map(([k,v])=>[k,BigInt(v)])});
const M=[111113n,222229n], tails=[[["O",M[0]],["W",62n]],[["O",M[1]],["W",86n]]], keys=["l","r"];
const samples=x=>x.map((_,j)=>BigInt(3+2*j));
const ser=s=>JSON.stringify(s,(_,v)=>typeof v==="bigint"?String(v):v);
function synth(src,d,ls,rs){
 const ns=[ls,rs], defs=[];
 const template=keys.map((k,P)=>src[k].slice(0,ns[P]).map(([t,v])=>{
   if(t!=="W"||v<16n)return {t,b:v,no:-1};
   let b=4n+v%2n;
   if(P===1)return {t,b:v%2n?3n:4n,no:defs.push((v-(v%2n?3n:4n))/2n)-1};
   return {t,b,no:defs.push((v-b)/2n)-1};
 }));
 function run(vals){
   const f=P=>template[P].map(({t,b,no})=>[t,no<0?b:b+2n*vals[no]]).concat(tails[P]);
   let s={q:src.q,l:f(0),r:f(1)},out=[s];
   for(let j=0;j<d;j++){s=step(s);if(!s)return null;out.push(s);}
   return out;
 }
 const U=defs.map(()=>0n), Z=run(U), columns=defs.map((_,j)=>run(U.map((_,k)=>BigInt(k===j))));
 const probes=[samples(defs),defs], py=probes.map(run);
 if(!Z||columns.some(x=>!x)||py.some(x=>!x))return null;
 const all=[Z,...columns,...py], stack=(st,P)=>{let l=st[keys[P]], i=l.findIndex(([t,v])=>v===M[P]&&t==="O"); if(i<0||ser(l.slice(i))!==ser(tails[P]))return null;return l.slice(0,i);};
 let st=[];
 let actual=src;
 for(let j=0;j<=d;j++){
   if(all.some(x=>x[j].q!==actual.q))return null;
   const layers=keys.map((k,P)=>all.map(a=>stack(a[j],P)));
   if(layers.some(l=>l.some(s=>!s||s.length!==l[0].length)))return null;
   let oo=[];
   for(let P=0;P<2;P++){
     const l=layers[P], aff=[];
     for(let q=0;q<l[0].length;q++){
       let [t,w]=l[0][q];if(l.some(a=>a[q][0]!==t))return null;
       let cs=defs.map((_,x)=>l[x+1][q][1]-w);
       if(cs.some(c=>c<0n))return null;
       if(actual[keys[P]][q]?.[0]!==t)return null;
       if(probes.some((pr,i)=>w+cs.reduce((s,c,k)=>s+c*pr[k],0n)!==l[defs.length+1+i][q][1]))return null;
       if(ser(l.at(-1)[q])!==ser(actual[keys[P]][q]))return null;
       aff.push({t,b:w-1n,cs});
     }
     if(ser(actual[keys[P]].slice(aff.length))!==ser(src[keys[P]].slice(ns[P])))return null;
     oo.push(aff);
   }
   st.push({q:actual.q,z:oo}); if(j<d)actual=step(actual);
 }
 return {st,N:defs.length};
}
let s=big(seed.s), prior=null, found=new Map(), mapping=[];
const limit=298;
for(let j=0;j<=limit;j++){
 const z=skip(s),y=z??step(s);A(y);
 if(z){
   if(prior){
     let best=null,params=null;
     for(let a=1;a<16;a++){
       const opts=[2,4,6].map(b=>[a,b]); 
       for(const [a,b] of opts){best=synth(prior.s,j-prior.k,a,b); if(best){params=[a,b];break;}}
       if(best)break;
     }
     A(best,`at ${j} from ${prior.k}`);
     const key=ser(best);
     if(!found.has(key))found.set(key,{name:`bBuriedFloorLink${found.size}`, ...best,params});
     mapping.push([prior.k-1,j,found.get(key).name]);
   }
   prior={s:y,k:j+1};
 }
 s=y;
}
function print({name,st,N,params}){
 const vars=Array.from({length:N},(_,i)=>`a${i}`);
 const mode=q=>".m"+["AR","BR","CL",null,"EL","FL"][q];
 const tape=(xs,T)=>xs.map(({t,b,cs})=> {
   const ns=cs.map((x,j)=>x>0n?((x===1n?"":x+"*")+vars[j]):null).filter(Boolean);
   if(b||!ns.length)ns.push(String(b));
   return "(."+t+","+ns.join("+")+")";
 }).concat(T).join("::");
 const at=i=>`MacroAt ${i?`(n+${i})`:"n"} ⟨${mode(st[i].q)},${tape(st[i].z[0],"T")},${tape(st[i].z[1],"Q")}⟩`;
 const d=st.length-1;
 console.log(`theorem ${name} {n : Nat} (${vars.join(" ")} : Nat)
    (T : List (TokL × Nat)) (Q : List (TokR × Nat))
    (h0 : ${at(0)}) :
    ${at(d)} := by`);
 for(let i=1;i<=d;i++)console.log(`  have h${i} : ${at(i)} := .next h${i-1} (by core_step)`);
 console.log(`  exact h${d}\n#print axioms ${name}\n`);
}
console.error(JSON.stringify(mapping));
for(const item of found.values())print(item);
