"use strict";
// Diagnostic for the recurrent blank-run donor packet. Passing this check
// is evidence for an identity to prove, not a certificate of any skipped arc.
const fs=require("node:fs");
const D=process.argv.slice(2).flatMap(f=>fs.readFileSync(f,"utf8").trim().split("\n").filter(Boolean).map(JSON.parse))
 .filter(d=>d.event==="donor");
const words=d=>d.l.filter(([t])=>t==="W").map(x=>BigInt(x[1]));
const powerOf2=n=>n>0n&&(n&(n-1n))===0n;
const two=d=>d.r.length===5&&d.r[0][1]==="2"&&d.r[4][1]==="10"&&powerOf2(BigInt(d.r[2][1]));
const four=(d,N)=>d.r.length===9&&d.r[0][1]==="2"&&BigInt(d.r[2][1])+26n===2n*N&&
 d.r[4][1]==="98"&&BigInt(d.r[6][1])+30n===16n*N&&d.r[8][1]==="130";
const stats={donors:D.length,standard12:0,standard24:0,normalCycles:0,ordinaryFirstArc:0,headOnlyChanges:0};
const exceptions=[];
for(const [i,d] of D.entries()){
 if(two(d))stats.standard12++;
 else if(d.r.length===9&&powerOf2((BigInt(d.r[2][1])+26n)/2n)&&four(d,(BigInt(d.r[2][1])+26n)/2n))stats.standard24++;
 if(!two(d)||!D[i+1])continue;
 const N=BigInt(d.r[2][1]),a=words(d),h=BigInt(a.length),m=D[i+1],b=words(m),z=D[i+2];
 if(!four(m,N))continue;
 const debit=j=>N/4n**BigInt(j+1), dt=(x,y)=>BigInt(y.i)-BigInt(x.i);
 const first=a.length===b.length&&a.every((w,j)=>b[j]===w+(j===0?2n:0n)-(j===a.length-1?0n:debit(j)))&&
   dt(d,m)===450n*N+24n*h+4438n;
 if(first)stats.ordinaryFirstArc++;
 if(!z)continue;
 const c=words(z),oldHeadOnLine=8n*(a[0]-4824759n)===2303n*N;
 const second=two(z)&&BigInt(z.r[2][1])===4n*N&&c.length===a.length+1&&8n*(c[0]-4824759n)===2303n*(4n*N)&&
   b.every((w,j)=>c[j+1]===w-(j===0?(1039n*N/8n-775823n)/3n:j===b.length-1?0n:5n*debit(j)/2n))&&
   dt(m,z)===29538n*N+60n*h+137246492n;
 if(first&&second){stats.normalCycles++;if(!oldHeadOnLine)stats.headOnlyChanges++;}
 else exceptions.push({first:d.i,second:m.i,next:z.i,exponent:N.toString(2).length-1,firstArc:first});
}
console.log(JSON.stringify({stats,exceptions}));
