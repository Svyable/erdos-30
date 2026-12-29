// Exact punctured Singer scan. Integer arithmetic only.
// For large M scan a deterministic evenly spaced subset of the half-orbit.
#include <algorithm>
#include <iostream>
#include <numeric>
#include <vector>
#include <cstdint>
using I=std::int64_t;
int main(){
  I M; int k; I budget;
  if(!(std::cin>>M>>k>>budget) || k<8 || M<1 || budget<1) return 2;
  std::vector<I> D(k), a(k+7);
  for(auto& x:D) if(!(std::cin>>x)) return 2;
  const I half=M/2;
  const I count=std::min(half,budget);
  std::vector<I> best(7,-1), unit(7), index(7);
  I checked=0;
  for(I i=0;i<count;++i){
    const I u=1+(i*half)/count;
    if(std::gcd(M,u)!=1) continue;
    ++checked;
    for(int j=0;j<k;++j) a[j]=(u*D[j])%M;
    std::sort(a.begin(),a.begin()+k);
    for(int j=0;j<7;++j) a[k+j]=M+a[j];
    for(int r=0;r<7;++r){
      for(int j=0;j<k;++j){
        const I gap=a[j+r+1]-a[j];
        if(gap>best[r]) {best[r]=gap;unit[r]=u;index[r]=j;}
      }
    }
  }
  std::cout<<"checked "<<checked<<" of "<<half<<" half-orbit positions\n";
  for(int r=0;r<7;++r)
    std::cout<<r<<" "<<best[r]<<" "<<unit[r]<<" "<<index[r]<<" "
             <<M-best[r]+1<<" "<<k-r<<"\n";
}
