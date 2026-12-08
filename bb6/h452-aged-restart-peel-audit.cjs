const root=__dirname,{step}=require(root+"/h452-frontier-big.cjs"),{skipCountOnly:skip}=require(root+"/h452-fast-counted.cjs"),A=require("node:assert/strict"),fs=require("fs");
const raw=JSON.parse(fs.readFileSync(process.argv[2],"utf8")), L=a=>a.map(([k,v])=>[k,BigInt(v)]);
let s={q:raw.s.q,l:L(raw.s.l),r:L(raw.s.r)},t=0n,k=0; const w=[s.l[1][1],s.l[3][1],s.l[5][1]];
const W=x=>["W",x],O=x=>["O",x],Z=x=>["Z",x], tail=s.l.slice(6);
for(;t<137n;k++){const a=skip(s,137n-t)??step(s);A(a);t+=a.ms??1n;s=a;}
A.equal(t,137n);
A.deepEqual([s.q,s.l,s.r],[1,[O(3n),W(1n),Z(1n),W(w[1]-1n),O(1n),W(w[2]-1n),...tail],[O(1n),Z(1n),O(1n),W(w[0]-2n),O(2n),W(10n)]]);
const left=s.l.filter(x=>x[0]==="W").map(x=>x[1]).slice(1,-1), P=[(left[0]-2n)/2n,(left[1]-3n)/2n,...left.slice(2).map(w=>(w-4n)/2n)];
A.equal(left[0],2n*P[0]+2n);A(left[1]===2n*P[1]+3n&&left.slice(2).every((w,i)=>w===2n*P[i+2]+4n));
const oldW=s.r.filter(x=>x[0]==="W").map(x=>x[1]-1n), m=P.length-2, initNeed=16n*4n**BigInt(m+1)-2n;
const failures=P.flatMap((p,i)=>{const need=i===P.length-1?2n:i===P.length-2?14n:16n*4n**BigInt(P.length-i-2)-2n;return 2n*p<need?[{i,ratio64:2n*p*64n/need,needBits:need.toString(2).length,realBits:p.toString(2).length+1}]:[]});
console.log(JSON.stringify({m,initRatio64:String(oldW[0]*64n/initNeed),failures},(_,v)=>typeof v==="bigint"?String(v):v));
A(failures.length===0);A(oldW[0]>=initNeed+1n);
const big=4n**BigInt(m),pay=64n*big-2n;
const elapsed=4608n*big+6n*BigInt(m)-110n;
const output=[oldW[1]+4n*pay,oldW[0]-pay,...P.map((p,i)=>2n*p+(i+1===P.length?-1n:3n-16n*4n**BigInt(P.length-i-2)))];
const outputTape=output.flatMap(w=>[W(w+1n),Z(2n)]).concat([W(2n),O(2n)]);
let dt=0n,k2=0;
for(;dt<elapsed;k2++){const q=skip(s,elapsed-dt)??step(s);A(q);s=q;dt+=q.ms??1n;}
A.equal(dt,elapsed);A.deepEqual([s.q,s.l,s.r],[1,outputTape,[O(1n)]]);
console.log("Full peel settles at exact B frame",k2,"proposed calls;",output.length,"left width words;");
const out=process.argv[3]; if(out)fs.writeFileSync(out,JSON.stringify({s,t:dt,output,m},(_,v)=>typeof v==="bigint"?String(v):v));
