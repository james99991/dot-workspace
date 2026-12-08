"use strict";
// Classify counted replay segments, not a proof of their guards
// or of blank-tape behavior. Row numbers are zero-based.
const fs=require("node:fs"),A=require("node:assert/strict");
const ser=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
const rows=fs.readFileSync(process.argv[2],"utf8").trim().split("\n").map(JSON.parse);
const first=Number(process.argv[3]??0),out=[];
A(first>=0&&first<rows.length-1);
for(let i=first;i<rows.length-1;i++){
 const a=rows[i],b=rows[i+1],N=BigInt(a.s.r[2][1]),M=BigInt(b.s.r[2][1]);
 const widths=s=>s.l.filter(([k])=>k==="W").map(([,v])=>BigInt(v));
 const w=widths(a.s),v=widths(b.s),h=w.length,D=j=>N/4n**BigInt(j+1);
 const cut=(1039n*N/8n-775823n)/3n;
 const want=[2303n*(4n*N)/8n+4824759n,...w.map((z,j)=>j===0?
  z+2n-D(0)-cut:j===h-1?z:z-7n*D(j)/2n)];
 const ordinary=M===4n*N&&ser(want)===ser(v)&&BigInt(b.i)-BigInt(a.i)===29988n*N+84n*BigInt(h)+137250930n;
 const good=h>=10&&w[0]>=D(0)+cut&&w.slice(1,-1).every((z,j)=>4n*z>=19n*D(j+1)+8n);
 const tag=!ordinary?"exception":!good?"thin-tail":"guarded";
 if(out.at(-1)?.[0]===tag)out.at(-1)[2]=i;
 else out.push([tag,i,i]);
}
console.log(ser(out));
