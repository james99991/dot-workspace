"use strict";
// Prepared perturbations around two certified input tapes.
// Checks outputs in the counted model; no perturbed tape has blank ancestry.
const assert=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
const repo=path.resolve(process.argv[2]);
const {step}=require(path.join(repo,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(repo,"h452-fast-counted.cjs"));
const rows=fs.readFileSync(process.argv[3],"utf8").trim().split("\n").map(JSON.parse);
const phase=Number(process.argv[4]);
assert([1,2].includes(phase));
const depth=800;
const [src,dest]=rows.slice(2*phase,2*phase+2);
const adapt=s=>({q:s.q,l:s.l.map(([k,v])=>[k,BigInt(v)]),r:s.r.map(([k,v])=>[k,BigInt(v)])});
const widths=s=>s.l.filter(([k])=>k==="W").map(([,v])=>v);
const expected=adapt(dest.s);
function donor({q,l,r}){
  return q===4&&r.length===5&&r[0][0]==="W"&&r[0][1]===2n&&r[1][0]==="O"&&r[1][1]===2n&&
    r[2][0]==="W"&&r[3][0]==="O"&&r[3][1]===2n&&r[4][0]==="W"&&r[4][1]===10n&&
    l.length>=5&&l.length%2===1&&l[0][0]==="O"&&l[0][1]===3n&&l[1][0]==="W"&&l[1][1]>=3n&&
    l.at(-1)[0]==="O"&&l.at(-1)[1]===2n&&l.at(-2)[1]===2n&&
    l.slice(2,-1).every(([k,v],i)=>i%2===0?k==="Z"&&v===2n:k==="W"&&v%2n===0n&&v>=2n);
}
const e=4n**BigInt(depth)/2n;
const delta=process.argv[5]==="near"?2n:e/4096n;
const pow = v=>v<0n?-((-v).toString(2).length-1):v.toString(2).length-1;
function scaleRatio(a,b){const q=b&&a%b===0n?a/b:null;return q!==null&&q>=-1000000n&&q<=1000000n?String(q):null;}
for (const change of [-delta,delta]){
  let s=adapt(src.s);
  const a=s.l.map(([k],i)=>k==="W"?i:-1).filter(j=>j>=0).at(-depth);
  s.l[a][1]+=change;
  let t=BigInt(src.i);
  const MAX=4200000;
  let k=0;
  let done=false;
  for (;k<MAX;k++){
    const g=skip(s),y=g??step(s);
    if(!y){console.log(JSON.stringify({phase,k,host:"literal-macro-stop",changeBit:pow(change)}));break;}
    s={q:y.q,l:y.l,r:y.r};t+=g?g.ms:1n;
    if(donor(s)){
      done=true;
      const out=widths(s), want=widths(expected);
      const old=out.at(-depth)-want.at(-depth);
      const clock=t-BigInt(dest.i);
      const affected=out.length===want.length?out.flatMap((w,i)=>w===want[i]?[]:[out.length-i]):null;
      console.log(JSON.stringify({phase,direction:change<0n?"decrease":"increase",change:String(change<0n?-change:change).length<14?String(change):null,changeBit:pow(change),calls:k+1,
        scale:s.r[2][1].toString(2).length-1,leftWidths:out.length,markedOutputSlope:scaleRatio(old,change),
        changedWidths:affected?.length??null,changedDepths:affected?.slice(0,12)??null,
        clockSlope:scaleRatio(clock,change),exactClockUnchanged:clock===0n}));
      break;
    }
  }
  if(k===MAX&&!done)console.log(JSON.stringify({phase,changeBit:pow(change),host:"call-cap"}));
}
