"use strict";
// Compare a lower prepared tape with an encoded positive even surplus.
// For the listed operations the schedule's guards depend only on tags,
// parity, positive lower bounds and these audited exact-W tests.
// Not a Lean proof or an assertion that the prepared family contains the blank orbit.
const fs=require("node:fs"),path=require("node:path"),A=require("node:assert/strict");
function literalExactSites(s){
  const sites=[];
  const side=s.q===0||s.q===1?"r":"l",x=s[side];
  const W=(i)=>x[i]?.[0]==="W";
  // A/B top W, B second W with O on top and nonempty left,
  // C top W, and odd-O F second W subtract one and drop a zero.
  if((s.q===0||s.q===1||s.q===2)&&W(0)&&x[0][1]===1n)sites.push([side,0]);
  if(s.q===1&&x[0]?.[0]==="O"&&W(1)&&x[1][1]===1n&&s.l.length)sites.push([side,1]);
  if(s.q===5&&x[0]?.[0]==="O"&&x[0][1]%2n===1n&&W(1)&&x[1][1]===1n)sites.push([side,1]);
  return sites;
}

function main(){
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const rows=fs.readFileSync(process.argv[3],"utf8").trim().split("\n").map(JSON.parse);
const low=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
const read=({q,l,r})=>({q,l:l.map(([k,w])=>[k,BigInt(w)]),r:r.map(([k,w])=>[k,BigInt(w)])});
const last=Number(process.argv[5]??2);
A(Number.isSafeInteger(last)&&last>=2&&last<rows.length);
let s=read(rows[1].s),v=read(rows[1].s);
const ix=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
const ds=Object.keys(low).map(Number);
const bits=ds.map((_,j)=>1n<<BigInt(j));
for(let j=0;j<ds.length;j++){
  const d=ds[j],i=ix.at(-1-d);
  s.l[i][1]=BigInt(low[d]);v.l[i][1]=s.l[i][1]+2n*bits[j];
}
const all=bits.reduce((a,b)=>a|b,0n);
const active=(side,i)=>s[side][i]?.[1]!==v[side][i]?.[1];
const noTag=(side,i,label)=>A(!active(side,i),label+" exact or disappearing width at "+side+":"+i);
const explicitKind=h=>h.ffour?"ffour":h.apacket?"apacket":h.aodd?"aodd":h.along?"along":"bcore";
function coreKind(h){
  if(h.ffour){noTag("l",1,"F-four");return "ffour";}
  if(h.apacket){noTag("l",2,"A-packet");noTag("l",4,"A-packet");return "apacket";}
  if(h.aodd){noTag("l",1,"A-odd");noTag("l",3,"A-odd");return "aodd";}
  if(h.along){noTag("l",2,"A-long");noTag("l",4,"A-long");return "along";}
  A.equal(s.q,1);
  if(s.l[1][1]===1n){noTag("l",1,"short core");return "short";}
  A(s.l[1][1]>=3n);return "tall";
}
function prefixes(a,b){
  A.equal(a.q,b.q);
  let live=0n,occupied=[];
  for(const z of ["l","r"]){
    A.equal(a[z].length,b[z].length);
    for(let i=0;i<a[z].length;i++){
      const [x,p]=a[z][i], [y,q]=b[z][i];
      if(p!==q){
        const gap=q-p;
        A.equal(x,"W");A.equal(y,"W");
        A(gap>0n&&gap%2n===0n);
        const mask=gap/2n;
        A.equal(mask&(~all),0n);A.equal(mask&live,0n);live|=mask;
        occupied.push([z,i,mask]);
      }else A.equal(x,y);
    }
  }
  A.equal(live,all,"payload loss");
  return occupied;
}
const bins={}, occurrences={};
let macro=0n;
const want=read(rows[last].s),elapsed=BigInt(rows[last].i)-BigInt(rows[1].i);
let tags=prefixes(s,v);
for(let call=0;macro<elapsed;call++){
  const h=skip(s), kind=h?coreKind(h):"literal";
  if(!h)for(const [z,j] of literalExactSites(s))noTag(z,j,"literal "+s.q);
  const a=h??step(s), b=h?skip(v,h.ms):step(v);
  A(a&&b,"frontier missing at "+call);
  if(h){A.equal(b.ms,h.ms);A.equal(explicitKind(b),explicitKind(h));}
  for(const [z,j,mask] of tags)if(z===(s.q===0||s.q===1?"r":"l")&&j<=1){
    const tag=kind+":"+s.q+":"+z+":"+j;
    occurrences[tag]=(occurrences[tag]??0)+1;
  }
  tags=prefixes(a,b);
  bins[kind]=(bins[kind]??0)+1;macro+=h?h.ms:1n;
  s=a;v=b;
}
A.equal(macro,elapsed);A.equal(s.q,want.q);
A.deepEqual(s.r,want.r);
const loEnd=s.l.flatMap(([k],j)=>k==="W"?[j]:[]);
const actual={};
const wn=want.l.flatMap(([k],j)=>k==="W"?[j]:[]);
A.equal(loEnd.length,wn.length);
A.deepEqual(s.l.map(x=>x[0]),want.l.map(x=>x[0]));
for(const [z,j,bits] of tags){
  A.equal(z,"l");
  const ix=loEnd.indexOf(j);A(ix!==-1);
  for(let k=0;k<ds.length;k++)if((bits>>BigInt(k))&1n)actual[ds[k]]=loEnd.length-1-ix;
}
if(last===2)for(const d of ds)A.equal(actual[d],d===1148?1147:d);
const deltas={};
for(const d of ds){const n=actual[d];deltas[n]=(deltas[n]??0n)+BigInt(rows[1].s.l[ix.at(-1-d)][1])-BigInt(low[d]);}
for(let i=0;i<loEnd.length;i++)A.equal(s.l[loEnd[i]][1]+(deltas[loEnd.length-1-i]??0n),want.l[wn[i]][1]);
console.log(JSON.stringify({macro:String(macro),bins,occurrences,actual}));
}
if(require.main===module)main();
module.exports={literalExactSites};
