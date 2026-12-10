#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <openssl/evp.h>
using U=std::uint32_t;
using L=std::uint64_t;
constexpr L B=10000000000ULL, S=100000ULL;
constexpr U MAX=1023, EVEN=0x15555, FULL=0x3ffff;
std::array<U,S> small;
std::array<U,512> spread;
std::array<U,1<<21> tab;
std::vector<L> addends;
std::vector<U> pool;
std::vector<unsigned char> checked_addend;
std::array<U,18> last{},nextlast{};
U numlast=1;
L num=0,cases=0,lookups=0,fallback=0,max_per=0,cur=0;
std::array<unsigned char,65536> transcript;
size_t off=0;
EVP_MD_CTX* md;
int target=0;
int smallest=0,largest=9;
L power10(int n){L t=1;while(n-->0)t*=10;return t;}
[[noreturn]] void failure(const char*why,L r=0,U d=0){std::cerr<<why<<" "<<r<<" "<<d<<"\n";std::exit(2);}
U baseline(L n){U m=0;for(int i=0;i<10;i++){const auto q=n/10;m|=1U<<(n-10*q);n=q;}return m;}
void flush(){if(off && EVP_DigestUpdate(md,transcript.data(),off)!=1)failure("digest update");off=0;}
void push(U i,U c){
 for(int j=0;j<4;j++)transcript[off++]=static_cast<unsigned char>(i>>(8*j));
 for(int j=0;j<4;j++)transcript[off++]=static_cast<unsigned char>(c>>(8*j));
 if(off==transcript.size())flush();
}
std::string snapshot_hash(){
 flush(); auto* cp=EVP_MD_CTX_new();
 if(!cp || EVP_MD_CTX_copy_ex(cp,md)!=1)failure("digest copy");
 std::array<unsigned char,EVP_MAX_MD_SIZE> sum{};unsigned len=0;
 if(EVP_DigestFinal_ex(cp,sum.data(),&len)!=1)failure("digest final");
 EVP_MD_CTX_free(cp);std::ostringstream o;o<<std::hex<<std::setfill('0');
 for(unsigned i=0;i<len;i++)o<<std::setw(2)<<static_cast<unsigned>(sum[i]);
 return o.str();
}
void setup(){
 for(U a=0;a<512;a++)for(U d=0;d<9;d++)if(a&(1U<<d))spread[a]|=1U<<(2*d);
 for(U i=1;i<S;i++)small[i]=(i<10?0:small[i/10])|(1U<<(i%10));
 for(U i=0;i<10000;i++)small[i]|=1;
 std::array<U,10>d{0,1,2,3,4,5,6,7,8,9};
 do {if(d[0]){L n=0;for(U x:d)n=n*10+x;addends.push_back(n);}}while(std::next_permutation(d.begin(),d.end()));
 if(addends.size()!=3265920)failure("addend count");
 checked_addend.resize(addends.size());
 U x=292569;for(int p=0;p<65536;p++){x^=x<<13;x^=x>>17;x^=x<<5;pool.push_back(x%addends.size());}
 for(U r=0;r<=MAX;r++)for(U c=0;c<2;c++)for(U s=0;s<=MAX;s++)
  for(U d=0;d<9;d++)for(U t=0;t<2;t++){
   if(t&&(r&512))continue;
   const U req=c?((r|(1U<<d)|(t?512:0))&~(1U<<(d+1))&~(t?1U:0)):((r&512)?r:r&~(1U<<(t?9:d)));
   if((req&s)==req)tab[(r<<11)|(c<<10)|s]|=1U<<(2*d+t);
  }
 md=EVP_MD_CTX_new(); if(!md||EVP_DigestInit_ex(md,EVP_sha256(),nullptr)!=1)failure("digest init");
}
void record_case(L r,U rr){
 ++cur;++num;
 if(baseline(r)!=rr)failure("input generator",r);
 U todo=(rr&512)?EVEN:FULL;cases+=std::popcount(todo);
 U held=0,pi=0,qi=0,ei=0;
 const U* table=tab.data()+(rr<<11);
 while(todo){
  U i;
  if(pi<numlast)i=last[pi++];
  else if(qi<pool.size())i=pool[qi++];
  else {if(ei==addends.size())failure("no witness",r,todo);if(!ei)++fallback;i=ei++;}
  const L m=addends[i],total=r+m;
  const bool c=total>=B;
  const L out=c?total-B:total, high=out/S;
  const U cover=table[(c?1024:0)|small[high]|small[out-high*S]]&todo;
  if(!cover)continue;
  if(!checked_addend[i]) {if(m<1000000000||m>=B||baseline(m)!=MAX)failure("bad addend",r);checked_addend[i]=1;}
  const U out2=baseline(out);
  U proven=0;
  const U miss=rr&~out2, a=out2&511;
  if(!c){
    if(!miss)proven=(rr&512)?EVEN:FULL;
    else if(!(rr&512)&&std::has_single_bit(miss))proven=1U<<(2*std::countr_zero(miss));
  }else{
    if(!miss)proven|=spread[a];
    else if(std::has_single_bit(miss))proven|=spread[a&(miss>>1)];
    if(!(rr&512)){
      const U misses=miss&~1U; U avail=(a|1U);
      if(!(out2&512))avail&=256;
      if(!misses)proven|=spread[avail]<<1;
      else if(std::has_single_bit(misses))proven|=spread[avail&(misses>>1)]<<1;
    }
  }
  if((proven&cover)!=cover)failure("independent missing-set recheck",r,cover^proven);
  push(i,cover);nextlast[held++]=i;todo^=cover;
 }
 lookups+=pi+qi+ei;max_per=std::max(max_per,L(pi+qi+ei));
 std::copy_n(nextlast.begin(),held,last.begin());numlast=held;
}
void walk(int p,L r,U rr,int n){
 if(p==10){if(n==target)record_case(r,rr);return;}
 if(n+10-p<target)return;
 for(U d=0;d<10;d++){const U b=1U<<d;const int nn=n+!(rr&b);if(nn<=target)walk(p+1,10*r+d,rr|b,nn);}
}
L binom(int n,int k){if(!k)return 1;return binom(n,k-1)*(n-k+1)/k;}
L stir(int n,int k){if(n==0)return k==0;if(k<=0)return 0;return k*stir(n-1,k)+stir(n-1,k-1);}
int main(int argc,char**argv){
 if(argc!=4)return 1;
 target=std::stoi(argv[1]);smallest=std::stoi(argv[2]);largest=std::stoi(argv[3]);
 if(target<1||target>10||smallest<0||largest>9||smallest>largest)return 1;
 L fac=1;for(int k=2;k<=target;k++)fac*=k;
 const L expected=binom(10,target)*fac*stir(10,target)/10;
 setup();
 for(int d=smallest;d<=largest;d++){
  const auto start=std::chrono::steady_clock::now();
  const auto oldcases=cases,oldlookup=lookups,oldfallback=fallback;cur=0;walk(1,d,1U<<d,1);
  if(cur!=expected)failure("incorrect coverage");
  const auto t=std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now()-start).count();
  std::ostringstream o;o<<"{\"digit_count\":"<<target<<",\"first_digit\":"<<d<<",\"suffixes\":"<<cur<<",\"tests\":"<<cases-oldcases<<",\"lookups\":"<<lookups-oldlookup<<",\"fallback\":"<<fallback-oldfallback<<",\"elapsed_ms\":"<<t<<",\"sha256_through_digit\":\""<<snapshot_hash()<<"\"}\n";
  std::ofstream f("A292569_cxx_fast_"+std::to_string(target)+"_"+std::to_string(d)+".json");f<<o.str();if(!f)failure("checkpoint write");
  std::cout<<o.str()<<std::flush;
 }
 std::cout<<"no failures; suffixes="<<num<<" tests="<<cases<<" lookups="<<lookups<<" max="<<max_per<<std::endl;
 EVP_MD_CTX_free(md);
}
