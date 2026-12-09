"use strict";
const A=require("node:assert/strict"), fs=require("node:fs");
const f=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const D=4n**817n, fixture=f.storedWidths.map(BigInt);
const epoch=String(f.clock);
A.equal(fixture.length,821);
function budget(k,rs){
  return rs.length!==0&&rs.every((w,i)=>w%2n===1n&&(i+1===rs.length||w>=k*4n**BigInt(i)+1n));
}
function sweep(k,rs){
  A(budget(k,rs),"unpaid right budget");
  return rs.map((w,i)=>w+(i+1===rs.length?1n:-1n)*k*4n**BigInt(i));
}
const j=556n, initial=sweep(6n*j,fixture);
A(!budget(4n,initial));
A.equal(initial[817],4n*D+1n-3864n);
const coreCount=n=>72n*4n**BigInt(n)-19n;
let widths=initial,n=BigInt(epoch)+j*(27n*4n**821n)+1n;
let a=0n; const spine=[];
function enter(which,r){
  const [b,...tail]=r;
  A(b>=5n&&b%2n===1n&&tail.length);
  const x=(b-5n)/2n;
  // Exactly one of the checked successor-entry stencils applies.
  const offsets=[7n,14n,39n,46n], marks=[2n*x+3n,2n*x+2n,2n*x+1n,2n*x];
  n+=offsets[which]+BigInt(which)*coreCount(tail.length-1);
  spine.push([which,String(a)]);
  a=marks[which];
  return sweep(4n*BigInt(which),tail);
}
for(let depth=0;depth<812;depth++) widths=enter(3,widths);
A.equal(widths.length,9); A.equal(widths[5],233n);
A(!budget(12n,widths.slice(1)));
const beforeLast=n;
for(const i of [0,0,3,2,2]) widths=enter(i,widths);
A.equal(widths.length,4); A.equal(widths[0],1n);
A(!budget(4n,widths));
console.log(JSON.stringify({fourthEntries:812,subsequentChildren:[0,0,3,2,2],atDepth812:{time:String(beforeLast),marked:"233"},atDepth817:{time:String(n),firstStoredWidth:String(widths[0]),rightRails:widths.length},leftSpineLength:spine.length},null,2));
