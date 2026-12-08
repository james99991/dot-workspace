"use strict";
// Read depletion-calendar packet ledgers passed as arguments. This is a finite counted audit.
const A=require("node:assert/strict"), fs=require("node:fs");
const root=__dirname,{step}=require(root+"/h452-frontier-big.cjs"),{skipCountOnly:skip}=require(root+"/h452-fast-counted.cjs");
const files=process.argv.slice(2), rows=new Map();
for(const f of files)for(const l of fs.readFileSync(f,"utf8").trim().split("\n")){const r=JSON.parse(l);rows.set(r.index,r)}
const show=x=>console.log(JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v));
const d=15250102n*4n**280n+22n;
const make=(xs,N)=>({q:4,l:[["O",3n],...xs.flatMap((v,i)=>i===xs.length-1?[["W",v]]:[["W",v],["Z",2n]]),["O",2n]],r:[["W",2n],["O",2n],["W",N],["O",2n],["W",10n]]});
function frame(s){return [s.q,s.l.slice(0,5),s.r.slice(0,5),s.l.length,s.r.length]}
function oneDiff(a,b,off){
 if(a.q!==b.q||a.l.length!==b.l.length||a.r.length!==b.r.length)return null;
 let diff=null;
 for(const side of ["l","r"])for(let i=0;i<a[side].length;i++){
  const [k,v]=a[side][i],[k2,v2]=b[side][i];if(k!==k2)return null;
  if(v!==v2){if(diff||v2-v!==off)return null;diff=[side,i];}
 }
 return diff;
}
function scale(x,N){if(x===undefined)return;return [x/N,x%N]}
function fits(x,N,k,c){return x===BigInt(k)*N+BigInt(c)}
let matched=0;
for(const [idx,p] of [...rows].sort(([i],[j])=>i-j)){
 const N=BigInt(p.beforeScale),D=N/256n,xs=p.before.map(BigInt),exp=N.toString(2).length-1;
 if(xs[3]!==D/2n-d){show({idx,exp,skip:"not phase"});continue}
 for(const off of [D+2n-xs[3], 2n]){
  if(off===2n && idx!==1)continue;
  matched++;
  let a=make(xs,N),b=make(xs.map((x,j)=>j===3?x+off:x),N),t=0n,k=0,p0=null, budget=[];
  for(;k<1000000;k++){
   const ja=skip(a),jb=skip(b);
   if((ja?.ms??1n)!==(jb?.ms??1n)){
    const [side,j]=p0,tag=a[side][j][0],x=a[side][j][1],y=b[side][j][1],
      bound=side==="r"&&j>=3&&j%2===1?(a.l[1]?.[1]>=3n?4n:2n)*4n**BigInt((j-3)/2)+2n:null;
    const ex={idx,exp,offset:off===2n?"plusTwo":"paying",calls:k,cut:scale(t,N),durationA:scale(ja?.ms??1n,N),durationB:scale(jb?.ms??1n,N),mark:[side,j,tag],frame:frame(a),boundMatches:bound===D/16n+2n, widthMatches:x===D/16n-d,gap:bound===null?null:bound-x};
    if(off!==2n){
     const n=xs.length;
     A(fits(t,N,72,5*n+60)); A(fits(jb?.ms??1n,N,18,-19));
     A.equal(j,2*n-9); A.equal(a.r.length,2*n+4);
     A.equal(y,9n*D/16n+2n); A(ex.boundMatches && ex.widthMatches);
     const virtual={...a,r:a.r.map((v,i)=>i===j?[v[0],bound]:v)};
     A.equal(skip(virtual)?.ms,jb.ms);
     const frameR=widths=>[["O",1n],["Z",1n],["O",1n],
       ...widths.flatMap((w,i)=>i===0?[["W",w]]:[["O",2n],["W",w]])];
     const rail=a.r.filter(([kind])=>kind==="W").map(([,v])=>v);
     let index=(j-3)/2,left=a.l,descent=0n, digits=[];
     while(index>0){
      const pow=4n**BigInt(index), debt=rail[index],
        k=Number((debt-2n)/pow), offset=[7n,14n,39n,46n][k];
      A(k>=0&&k<=3); digits.push(k);
      const old=left[1][1],suffix=left.slice(2), [h,...remaining]=rail;
      left=[["O",3n],["W",h-BigInt(k)],...(k<2?
        [[k===0?"O":"Z",k===0?2n:1n],["W",old]]:
        [[k===2?"O":"Z",k===2?2n:1n],["W",1n],["Z",1n],["W",old-2n]]),...suffix];
      descent+=BigInt(k)*(72n*4n**BigInt(remaining.length-1)-19n)+offset;
      let c=4n*BigInt(k);
      for(let z=0;z<remaining.length;z++,c*=4n){
        rail[z]=remaining[z]+(z===remaining.length-1?c:-c);
        A(rail[z]>=2n);
      }
      rail.pop(); index--;
     }
     A.equal(rail[0],2n); A.equal(digits.at(-1),2);
     A.equal(left[1][1]%2n,0n);
     let counted=a, rem=descent, kc=0;
     while(rem>0n){
      const x=skip(counted,rem);
      counted=x??step(counted); A(counted);
      rem-=x?.ms??1n; A(rem>=0n); kc++;
     }
     A.deepEqual([counted.q,counted.l,counted.r],[1,left,frameR(rail)]);
     for(let q=0;q<14;q++)counted=step(counted);
     const reentryL=[["O",3n],["W",rail[1]],["O",2n],["W",2n],["O",2n],...left.slice(1)];
     A.deepEqual([counted.q,counted.l,counted.r],[1,reentryL,frameR(rail.slice(2))]);
     ex.audit={descent:scale(descent,N),descCalls:kc,digits:digits.length,terminalDigit:digits.at(-1),
       leafWidth:rail[0],reentryTall:!!skip(counted)};

    }
    if(off===2n)A.equal(k,39297);
    show(ex);break;
   }
   const an=ja??step(a),bn=jb??step(b);
   A(an&&bn,`unexpected stop at specimen ${idx}, call ${k}`);
   const diff=oneDiff(an,bn,off);
   A(diff,`one-mark coupling failed at specimen ${idx}, call ${k}`);
   t+=ja?.ms??1n;a=an;b=bn;p0=diff;
  }
  A(k<1000000,`no split found at specimen ${idx}`);
 }
}
A(matched>0,"no shallow-phase input in the given ledgers");
