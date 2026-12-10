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

std::vector<L> words;
void enumerate(U digits_set,U used,int pos,L n){
 if(pos==10){if(used==digits_set)words.push_back(n);return;}
 if(std::popcount(digits_set&~used)>10-pos)return;
 for(U b=digits_set;b;b&=b-1){U d=std::countr_zero(b);enumerate(digits_set,used|(1U<<d),pos+1,n*10+d);}
}
U truth_mask(U rr,U out,bool c){
 U proven=0,miss=rr&~out,a=out&511;
 if(!c){if(!miss)proven=(rr&512)?EVEN:FULL;else if(!(rr&512)&&std::has_single_bit(miss))proven=1U<<(2*std::countr_zero(miss));}
 else {
   if(!miss)proven|=spread[a];else if(std::has_single_bit(miss))proven|=spread[a&(miss>>1)];
   if(!(rr&512)){const auto misses=miss&~1U;U avail=a|1U;if(!(out&512))avail&=256;
    if(!misses)proven|=spread[avail]<<1;else if(std::has_single_bit(misses))proven|=spread[avail&(misses>>1)]<<1;}
 }
 return proven;
}
int main(){
 setup();
 std::vector<U> pool0{0};
 for(U j=0;j<149;j++)if(std::find(pool0.begin(),pool0.end(),pool[j])==pool0.end())pool0.push_back(pool[j]);
 L cases_total=0,words_total=0,rows=0;
 U maxsize=0;
 std::ofstream out("A292569_small_mask_addend_panels.tsv");
 if(!out)failure("cannot save");
 out<<"digit_mask\twords\ttests\taddend_panel\n";
 std::array<U,151> panel_hist{};
 for(U D=1;D<=1023;D++){
  if(std::popcount(D)>3)continue;
  words.clear();enumerate(D,0,0,0);
  const auto n=words.size();const U allmask=(D&512)?EVEN:FULL;
  for(auto r:words)if(baseline(r)!=D)failure("bad r");
  std::vector<U> table(pool0.size()*n),remain(n,allmask);
  for(U i=0;i<pool0.size();i++){const auto M=addends[pool0[i]];
   if(M>=B||M<1000000000||baseline(M)!=1023)failure("bad M");
   for(size_t j=0;j<n;j++){const L sum=words[j]+M,actual=sum>=B?sum-B:sum,hi=actual/S;
    table[i*n+j]=tab[(D<<11)|(sum>=B?1024:0)|small[hi]|small[actual-hi*S]];
   }
  }
  L remain_count=n*std::popcount(allmask);std::vector<L> panel;
  while(remain_count){
    L best=0;U pick=0;
    for(U i=0;i<pool0.size();i++){
      L z=0;const U* row=table.data()+i*n;
      for(size_t j=0;j<n;j++)z+=std::popcount(row[j]&remain[j]);
      if(z>best){best=z;pick=i;}
    }
    if(best==0)failure("fixed pool incomplete",D);
    const L M=addends[pool0[pick]];panel.push_back(M);const U* row=table.data()+pick*n;
    for(size_t j=0;j<n;j++)if(const U claimed=row[j]&remain[j]){
      const L s=words[j]+M;const U have=truth_mask(D,baseline(s>=B?s-B:s),s>=B);
      if((have&claimed)!=claimed)failure("invalid independent replay",words[j]);
      remain[j]&=~claimed;
    }
    remain_count-=best;
  }
  words_total+=n;cases_total+=n*std::popcount(allmask);rows+=panel.size();
  maxsize=std::max(maxsize,static_cast<U>(panel.size()));panel_hist[panel.size()]++;
  out<<D<<'\t'<<n<<'\t'<<n*std::popcount(allmask)<<'\t';
  for(auto a:panel)out<<a<<',';
  out<<'\n'<<std::flush;
 }
 if(words_total!=6763600||cases_total!=103524489)failure("bad coverage cardinalities");
 std::cout<<"suffixes "<<words_total<<", tests "<<cases_total<<", aggregate panel size "<<rows<<", largest panel "<<maxsize<<"\n";
 for(U j=0;j<151;j++)if(panel_hist[j])std::cout<<j<<" candidates: "<<panel_hist[j]<<" digit sets\n";
 EVP_MD_CTX_free(md);
}
