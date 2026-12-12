'use strict';
// Exact finite diagnostic for the modular-period argument.
// A complete proof is in F321-HF-PERIODIC-BARRIER.md, with
// the kernel-checked interface in F321HFPeriodicBarrier.lean.
const assert=require('node:assert/strict');
const gcd=(x,y)=>y===0n?x:gcd(y,x%y);
const counts={primitiveWords:0,evenWidth:0,oddWidth:0,integralSlopeCandidates:[],
  preparedTranslationsTested:0,lowSecondGapChecks:0,blankReachabilityEstablished:false};
function literal(a,d) {
  if(a>=d+2n)return ['0',a-d-2n,2n*d+3n];
  if(a===d+1n)return null;
  if(a===d)return ['E',2n*a+4n,1n];
  if(d>=3n*a+1n)return ['1',4n*a+6n,d-3n*a];
  return ['M',4n*a+6n, (d-a)%2n===0n?2n:1n];
}
for(let n=2;n<=17;n++){
  for(let i=1;i<2**(n-1);i++){
    const word='0'+i.toString(2).padStart(n-1,'0');
    // Keep exactly one rotation of each primitive mixed word.
    if([...word].some((_,j)=>j>0 && word>=word.slice(j)+word.slice(0,j)))continue;
    const digits=word.replaceAll('1','11'), w=digits.length;
    const p=(1n<<BigInt(w))-1n, alpha=BigInt('0b'+digits), q=p/gcd(p,alpha);
    const sigma=BigInt(w+2*digits.replaceAll('0','').length);
    assert.ok(q>BigInt(w));
    let r=1n,j=0;
    do { r=2n*r%q;j++; } while (r!==1n && j<=w);
    assert.equal(j,w);
    counts.primitiveWords++;
    if(w%2===0){counts.evenWidth++;assert.notEqual(sigma%q,0n);}
    else counts.oddWidth++;
    if(sigma%q===0n)counts.integralSlopeCandidates.push({word,bitWidth:w,q:String(q)});
  }
}
assert.deepEqual(counts.integralSlopeCandidates,[{word:'01',bitWidth:3,q:'7'}]);
for(let n=1n;n<=512n;n++){
  const [H,a,d]=literal(4n*n-2n,3n*n-3n);
  const [F,x,y]=literal(a,d);
  assert.equal(H+F,'01');
  assert.equal(x,4n*(n+1n)-2n);
  assert.equal(y,3n*(n+1n)-3n);
  assert.equal((3n*n-3n)%3n,0n);
  counts.preparedTranslationsTested++;
}
// Independently exercise the exact sufficient High-gap bound.
for(let cap=1n;cap<=64n;cap++)for(let d0=0n;d0<=2n;d0++){
  let a=10n*2n**cap,d=d0;
  for(let n=0n;n<cap;n++){
    const [branch,nextA,nextD]=literal(a,d);
    assert.equal(branch,'0');a=nextA;d=nextD;
    assert.ok(d>2n);
    counts.lowSecondGapChecks++;
  }
}
console.log(JSON.stringify(counts));
