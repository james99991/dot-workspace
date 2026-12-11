'use strict';
const assert=require('node:assert/strict');

function next([a,d]) {
  if(d+2n<=a) return ['H',[a-d-2n,2n*d+3n]];
  if(a===d+1n) return ['STOP',null];
  if(a===d) return ['E',[2n*a+4n,1n]];
  if(3n*a+1n<=d) return ['F',[4n*a+6n,d-3n*a]];
  return ['M',[4n*a+6n,(d-a)%2n===0n?2n:1n]];
}
const mass=([a,d])=>a+d+5n, right=s=>s[1]+3n;
function push(l,{kind,n}) {
  if(kind==='H') return {a:l.a,b:l.b,d:2n**n*l.d,s:l.s+n};
  const f=4n**n;
  return {a:l.a+l.d*(f-1n),b:l.b+l.d*((f-1n)*l.s+6n*n*f),d:f*l.d,s:l.s+6n*n};
}
const seed=()=>({a:0n,b:0n,d:1n,s:0n});
const same=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const mod=(a,m)=>(a%m+m)%m;
function pm(a,n,m) {
  let x=1n;
  for(a=mod(a,m);n;n>>=1n,a=a*a%m) if(n&1n) x=x*a%m;
  return x;
}
const checks={rootResets:0,rootedCounterSteps:0,intervals:0,blocks:0,
  oneFar:0,twoFar:0,threeOrMore:0,maxFar:0,firstGap:0,secondFar:0,
  generatedLedgers:0,phaseWeights:0,olderMiddleWeights:0,terminalFarResidues:0};
function checkInterval(word,end) {
  if(word.length<2 || word[0].kind!=='H' || word[1].kind!=='F') return;
  const suffix=word.slice(1),T=mass(end),X=right(end);
  let l=seed(),cur=end;
  for(const block of suffix.slice().reverse()) {
    assert.ok(same(block.out,cur));
    l=push(l,block);cur=block.src;
    assert.equal(mass(cur)+l.s,T);
    assert.equal(l.d*right(cur)+l.b,X+l.a*T);
    assert.ok(l.a+1n<=l.d && l.b<=l.s*l.d);
    const centered=l.b-l.a*l.s;
    assert.ok(-l.d<=centered && centered<=2n*l.d);
    assert.ok(X+l.a*mass(cur)<=l.d*(right(cur)+2n));
    assert.ok(l.d*right(cur)<=X+l.a*mass(cur)+l.d);
    assert.equal(l.a%3n,0n);
    assert.equal(l.b%3n,0n);
    checks.blocks++;
  }
  const start=suffix[0].src,D=right(start),Far=suffix.reduce((n,b)=>n+(b.kind==='F'?b.n:0n),0n);
  assert.ok(same(cur,start));
  let binary=0n,bits=0n;
  for(const block of suffix) {
    const n=block.kind==='H'?block.n:2n*block.n;
    binary=(binary<<n)+(block.kind==='H'?0n:(1n<<n)-1n);
    bits+=n;
  }
  assert.equal(l.a,binary);
  assert.equal(l.d,1n<<bits);
  checks.intervals++;
  checks[Far===1n?'oneFar':Far===2n?'twoFar':'threeOrMore']++;
  checks.maxFar=Math.max(checks.maxFar,Number(Far));
  const f=4n**suffix[0].n;
  assert.ok((f-1n)*T<=f*(D+l.s));
  if(suffix[1]?.kind==='H') {
    const q=2n**suffix[1].n;
    checks.firstGap++;
    assert.ok(f*q*D<=((f-1n)*q+1n)*T);
    assert.ok(f*q*D+(f-1n)*q*l.s+6n*suffix[0].n*q<=((f-1n)*q+1n)*T);
    if(suffix[2]?.kind==='F') {
      checks.secondFar++;
      assert.ok((4n*(f-1n)*q+3n)*T<=4n*f*q*(D+l.s));
    }
  }
  const final=suffix.at(-1),g=final.kind==='H'?final.n:0n,s=2n**g;
  const totalHigh=word.reduce((n,b)=>n+(b.kind==='H'?b.n:0n),0n);
  const c=word[0].src[1];
  assert.equal(X%3n,pm(2n,totalHigh,3n)*((c+3n)%3n)%3n);
  checks.phaseWeights++;
  if(g>=3n && end[0]%24n===6n && X%3n===1n) {
    const weight=word[0].n+l.s;
    assert.ok(c===1n || c===2n);
    if(c===1n) assert.ok(totalHigh%2n===0n && (weight%8n===4n||weight%24n===10n));
    else assert.ok(totalHigh%2n===1n && weight%4n===3n);
    checks.olderMiddleWeights++;
  }
  const inner=g?suffix.slice(0,-1).reverse():suffix.slice().reverse();
  const I=inner.reduce(push,seed());
  assert.equal(l.a,s*I.a);assert.equal(l.d,s*I.d);
  assert.equal(l.b,s*(I.b+I.a*g));assert.equal(l.s,I.s+g);
  assert.equal(X%s,0n);
  const Z=X/s, V=end[0]+2n;
  assert.equal((I.a*s+1n)*Z+I.a*V,I.d*D+I.a*g+I.b);
  assert.ok(I.a>0n && I.a%3n===0n && I.b%3n===0n && I.d%4n===0n);
  if(final.kind==='F' && V%16n===8n){
    assert.equal(final.n,1n);
    checks.terminalFarResidues++;
  }
  for(const prime of [1009n,10007n,65537n]) {
    const inv=x=>{
      const r=pm(x,prime-2n,prime);assert.equal(x*r%prime,1n);return r;
    };
    const h=20892n+32256n*BigInt(checks.intervals%17);
    const P=pm(2n,h,prime),u=mod((327680n*P-64513n*h-304160n)*inv(258052n),prime);
    const W=mod((8n*P+60n-3n*u)*inv(12289n),prime);
    const vm=mod((8n*P-W-3n*h-3n)*inv(12n),prime);
    const S=12684804112n,ell=I.a/3n;
    for(const q of [4n,5n,8n,10n]) {
      const C=S*(I.d/4n)*q-25368526848n*ell;
      const J=ell*(9513796623n*h+9529998684n)+S*(I.a*g+I.b);
      assert.ok(C>0n && C%3n!==0n && J%3n===0n);
      const old=S*((I.d/4n)*q*P+I.a*g+I.b-I.a*vm);
      assert.equal(mod(old,prime),mod(C*P+J,prime));
      checks.generatedLedgers++;
    }
  }
}
let cur=[1n,1n],word=[];
while(checks.rootResets<1800 && checks.rootedCounterSteps<1_000_000) {
  const [kind,to]=next(cur);
  assert.ok(to, 'unexpected counter halt in the audit prefix');
  if(kind==='H'||kind==='F') {
    const prev=word.at(-1);
    if(prev?.kind===kind){ prev.n++;prev.out=to; }
    else word.push({kind,n:1n,src:cur,out:to});
  } else {
    checkInterval(word,cur);
    word=[];
    checks.rootResets++;
  }
  checks.rootedCounterSteps++;
  cur=to;
}
assert.equal(checks.rootResets,1800);
assert.ok(checks.threeOrMore>0);
console.log(JSON.stringify(checks));
