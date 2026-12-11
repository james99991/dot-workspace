'use strict';
const assert=require('node:assert/strict');
const S=12684804112n, VL=8456175616n, Vh=3171265541n, Vc=3176666228n;
const mod=(a,m)=>(a%m+m)%m;
function powMod(a,n,m) {
  let x=1n;
  for(a=mod(a,m);n;n>>=1n,a=a*a%m) if(n&1n) x=x*a%m;
  return x;
}
function next([a,d]) {
  if(d+2n<=a) return ['H',[a-d-2n,2n*d+3n]];
  if(a===d+1n) return ['STOP',null];
  if(a===d) return ['E',[2n*a+4n,1n]];
  if(3n*a+1n<=d) return ['F',[4n*a+6n,d-3n*a]];
  return ['M',[4n*a+6n,(d-a)%2n===0n?2n:1n]];
}
// Independent forward affine state: mass=M+cost; second=delta*D-alpha*M+e.
// append incorporates the step's effect on the existing affine coefficients.
function forward(word) {
  let a=0n,e=0n,d=1n,s=0n,n=0n;
  for(const kind of word) {
    if(kind==='H'){a*=2n;e*=2n;d*=2n;s++;n++;}
    else {a=4n*a+3n;e=4n*e-3n*s+6n;d*=4n;s+=6n;n+=2n;}
  }
  return {a,e,d,s,n,C:d-a-1n};
}
const sum=([a,d])=>a+d+5n, right=s=>s[1]+3n;
function auditPrefix() {
  let cur=[1n,1n], word=[], moves=0, resets=0, ledgers=0, eligible=0, laterMixed=0;
  let maxBurst=0;
  function verify(w,end){
    for(let i=0;i<w.length;i++){
      if(w[i].kind!=='F'||(i&&w[i-1].kind==='F')) continue;
      let j=i;
      while(j<w.length&&w[j].kind==='F') j++;
      const src=w[i].src, m=BigInt(j-i), post=w.slice(j).map(x=>x.kind);
      const l=forward(post), full=forward(w.slice(i).map(x=>x.kind));
      assert.equal(right(end),full.d*right(src)-full.a*sum(src)+full.e);
      // beta=e+alpha*s; beta-delta*s=e-(C+1)*s.
      const K=(1n<<(l.n+2n*m))-l.C;
      const J=l.C*(right(src)+l.s+6n*m)+l.e-(l.C+1n)*l.s;
      assert.equal(K*(src[0]+2n),end[0]+2n+J);
      assert.equal(K,full.a+1n);
      ledgers++; if(post.includes('F')) laterMixed++;
      maxBurst=Math.max(maxBurst,Number(m));
      if(l.n%2n===0n){
        assert.equal(mod(l.C,3n),0n);
        for(const h of [20892n,53148n]){
          const W=S*(l.C*(l.s+6n*m)+l.e-(l.C+1n)*l.s)-Vh*h-Vc;
          assert.equal(mod(W,3n),mod(1n-l.s,3n));
        }
        if(l.s%3n!==1n) eligible++;
      }
    }
  }
  while(resets<1800){
    const [kind,to]=next(cur);
    assert.ok(to,'unexpected counter halt in checked prefix');
    if(kind==='F'||kind==='H') word.push({kind,src:cur});
    else { verify(word,cur); word=[]; resets++; }
    cur=to;moves++;
  }
  return {resets,moves,ledgers,eligible,laterMixed,maxBurst};
}
function satPow(a,n,cap) {
  let u=1n;
  while(n){
    if(n&1n){u*=a;if(u>cap)return cap+1n;}
    n>>=1n;
    if(n){a*=a;if(a>cap)a=cap+1n;}
  }
  return u;
}
// For the last partial residue use 2^w = C, so all products are
// reduced using shifts and small multipliers rather than division.
function nearPower(C,q,w,k,mask) {
  function reduce(x){
    while(x>mask) x=(x&mask)+C*(x>>w);
    return x>=k?x-k:x;
  }
  let x=1n,a=C;
  for(;q;q>>=1n,a=reduce(a*a))if(q&1n)x=reduce(x*a);
  return x;
}
function auditOne(j,tag){
  assert.ok([4456n,24219n,30454n,35269n].includes(j%49156n));
  const pure=/^[0-9]+$/.test(tag);
  const post=pure?'H'.repeat(Number(tag)):tag;
  assert.ok(/^[HF]+$/.test(post) && post[0]==='H');
  const h=20892n+32256n*j, q=10n, l=forward(post);
  const width=l.n, nH=BigInt([...post].filter(c=>c==='H').length);
  assert.ok(l.s<=h);
  assert.equal(l.n%2n,0n);
  const four=pure&&tag==='4';
  assert.ok(four || l.s%3n!==1n);
  // Even suffix width means an even number of High moves.
  // High phase one therefore gives second counter 2 mod 3, not G12's 1.
  assert.equal(mod(h-1n+nH,2n),1n);
  const C=l.C,D=VL+3171201028n*C*q;
  const W0=S*(l.C*l.s+l.e-(l.C+1n)*l.s)-Vh*h-Vc;
  const mCoeff=6n*S*C;
  if(four) {
    assert.equal(C,15n);
    assert.equal(mod(W0,9n),6n);
    assert.equal(mCoeff%9n,0n);
  }
  const Bmax=(W0<0n?-W0:W0)+mCoeff*(h/2n);
  function cutoff(m) {
    const w=2n*m+width,K=(1n<<w)-C;
    const A=D*satPow(C,h/w,K);
    return K>C&&K>2n*Bmax&&K>2n*A*C&&K>8n*A*Bmax;
  }
  let lo=2n,hi=4n;
  while(!cutoff(hi))hi*=2n;
  while(hi-lo>1n){const mid=(hi+lo)/2n;if(cutoff(mid))hi=mid;else lo=mid;}
  assert.ok(cutoff(hi));
  assert.ok(!cutoff(hi-1n));
  let modularTests=0, exactTests=0;
  const survivors=[];
  for(let m=3n;m<hi;m++){
    const w=2n*m+width, P=1n<<w, K=P-C, W=W0+mCoeff*m;
    const Q=h/w,r=h%w;
    const b=nearPower(C,Q,w,K,P-1n);
    modularTests++;
    if(m===3n || m===hi/3n || m===hi-1n) {
      assert.equal(mod(b<<r,K),powMod(2n,h,K));
    }
    if(mod((D*b<<r)+W,K)!==0n) continue;
    exactTests++;
    // The true quotient is S times the actual first counter.
    const km=K*S;
    if(mod(D*powMod(2n,h,km)+W,km)===0n) survivors.push(Number(m));
  }
  return {j:Number(j),h:Number(h),...(pure?{g:Number(tag)}:{post}),firstUniformlyExcluded:Number(hi),modularTests,exactTests,survivors};
}
console.log(JSON.stringify({kind:'independent-counter-audit',...auditPrefix()}));
for(const arg of process.argv.slice(2)){
  const [j,post]=arg.split(':');
  console.log(JSON.stringify({kind:'finite-index-cut',...auditOne(BigInt(j),post)}));
}
