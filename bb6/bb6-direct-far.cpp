// Fixed-DFA direct FAR saturation (Coq-BB5 paper, Thm. 4.5).
// A search miss is not a verdict. A hit is a candidate for independent verification.
#include <array>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U=uint64_t;
struct Move { int w, dir,t; };
using TM=std::vector<std::array<Move,2>>;
TM parse(std::string s){
 TM t; for(size_t i=0;i<s.size();i+=7){
  if(i+6>s.size())throw std::runtime_error("bad transition table");
  std::array<Move,2> x{};
  for(int b=0;b<2;b++){size_t j=i+3*b;
   if(s.substr(j,3)=="---")x[b]={0,0,-1};
   else {
    if((s[j]!='0'&&s[j]!='1')||(s[j+1]!='R'&&s[j+1]!='L')||s[j+2]<'A')
      throw std::runtime_error("bad transition");
    x[b]={s[j]-'0',s[j+1]=='R'?1:-1,s[j+2]-'A'};
   }}
  if(i+6<s.size()&&s[i+6]!='_')throw std::runtime_error("missing row separator");
  t.push_back(x);
 }
 for(auto row:t)for(auto x:row)if(x.t>=int(t.size()))throw std::runtime_error("bad state");
 return t;
}
U bit(int i){return U(1)<<i;}
struct FAR {
 const TM &tm; int n,m,k,sink; bool reflected;
 std::vector<int> d; std::array<std::array<U,64>,2> N{};
 FAR(const TM &tm,int n,bool r):tm(tm),n(n),m(int(tm.size())),k(n*(m+1)+1),sink(k-1),reflected(r),d(2*n){
  if(k>64)throw std::runtime_error("too many states for bitset");
 }
 int at(int p,int q){return n+p*m+q;}
 U follow(int b,U x){
  U y=0; for(;x;x&=x-1)y|=N[b][std::countr_zero(x)];
  return y;
 }
 bool solve(){
  N={};N[0][sink]=N[1][sink]=bit(sink);
  for(int p=0;p<n;p++)for(int b=0;b<2;b++)N[b][p]=bit(d[2*p+b]);
  bool grew;
  do{
   grew=false;
   for(int p=0;p<n;p++)for(int f=0;f<m;f++)for(int a=0;a<2;a++){
    auto [w,dir,t]=tm[f][a];
    auto add=[&](int i,U z){U &v=N[a][i];if(z&~v){grew=true;v|=z;}};
    if(t<0)add(at(p,f),bit(sink));
    else if((dir>0)!=reflected)add(at(p,f),bit(at(d[2*p+w],t)));
    else for(int b=0;b<2;b++)add(at(d[2*p+b],f),follow(w,N[b][at(p,t)]));
   }
   U z=bit(at(0,0)),seen=0;
   while(z&~seen){seen|=z; z=follow(0,z);}
   if(seen&bit(sink))return false;
  }while(grew);
  return true;
 }
 bool enumDFA(int i,int next,uint64_t &count){
  if(i==2*n){if(next==n){count++;return solve();}return false;}
  if(i/2>=next)return false; // reachable canonical numbering by BFS, 0 before 1
  for(int j=0;j<=next&&j<n;j++){d[i]=j;
   if(enumDFA(i+1,next+(j==next),count))return true;
  }
  return false;
 }
 void certificate(){
  std::cout<<" dfa";
  for(int x:d)std::cout<<" "<<x;
  std::cout<<" nfa0";for(int i=0;i<k;i++)std::cout<<" "<<N[0][i];
  std::cout<<" nfa1";for(int i=0;i<k;i++)std::cout<<" "<<N[1][i];
 }
};
// This product abstraction stores one DFA state for each half-tape,
// read outward end first, then the actual scanned symbol. Popping
// enumerates all inverse DFA edges, so a safe closed set is inductive.
bool closedPair(const TM &tm,const std::vector<int>& L,const std::vector<int>& R){
 int l=L.size()/2,r=R.size()/2,m=tm.size();
 auto id=[=](int a,int b,int q,int s){return (((a*r+b)*m+q)*2+s);};
 std::vector<bool> seen(l*r*m*2);
 std::vector<std::array<int,4>> todo;
 auto add=[&](int a,int b,int q,int s){
  const int k=id(a,b,q,s); if(!seen[k]){seen[k]=true;todo.push_back({a,b,q,s});}
 };
 add(0,0,0,0);
 for(size_t i=0;i<todo.size();i++){
  auto [a,b,q,s]=todo[i];auto [w,d,t]=tm[q][s];
  if(t<0)return false;
  if(d>0){
   int aa=L[2*a+w];
   for(int bb=0;bb<r;bb++)for(int x=0;x<2;x++)if(R[2*bb+x]==b)add(aa,bb,t,x);
  }else{
   int bb=R[2*b+w];
   for(int aa=0;aa<l;aa++)for(int x=0;x<2;x++)if(L[2*aa+x]==a)add(aa,bb,t,x);
  }
 }
 return true;
}
void dfaList(int n,std::vector<std::vector<int>>& out){
 std::vector<int> d(2*n);
 auto rec=[&](auto &self,int i,int next)->void{
  if(i==2*n){if(next==n)out.push_back(d);return;}
  if(i/2>=next)return;
  for(int j=0;j<=next&&j<n;j++){d[i]=j;self(self,i+1,next+(j==next));}
 };
 rec(rec,1,1);
}
int tryPair(const TM& tm,int max){
 std::vector<std::vector<int>> d;
 for(int n=1;n<=max;n++)dfaList(n,d);
 uint64_t count=0;
 for(auto &l:d)for(auto &r:d){ count++;
  if(!closedPair(tm,l,r))continue;
  std::cout<<"product tested="<<count<<" hit=1 left";
  for(int x:l)std::cout<<" "<<x;
  std::cout<<" right"; for(int x:r)std::cout<<" "<<x;
  std::cout<<std::endl;
  return 0;
 }
 std::cout<<"product tested="<<count<<" hit=0"<<std::endl;
 return 1;
}
int main(int argc,char **argv){
 if(argc!=3){std::cerr<<"usage: bb6-direct-far MAX_STATES TABLE\n";return 2;}
 auto tm=parse(argv[2]);int max=std::stoi(argv[1]);
 if(max<0)return tryPair(tm,-max);
 for(int n=1;n<=max;n++)for(bool r:{false,true}){
  uint64_t count=0;FAR f(tm,n,r);
  bool ok=f.enumDFA(1,1,count); // implicit DFA edge delta(0,0)=0
  std::cout<<"n="<<n<<" reflected="<<r<<" tested="<<count<<" hit="<<ok;
  if(ok){f.certificate();std::cout<<std::endl;return 0;}
  std::cout<<std::endl;
 }
 return 1;
}
