#include <bit>
#include <algorithm>
#include <iostream>
#include <vector>
using namespace std;
int R[20],deg[13],lim;
long long nodes[20];
vector<int> sets[6];
bool rec(int h,int cells,const vector<int>&cand,int size,int need3,int need4,int need5){
 nodes[h]++;
 if(!need3&&!need4&&!need5){
  cout<<"SAT ";for(int i=0;i<h;i++)cout<<R[i]<<" ";cout<<endl;
  return true;
 }
 int need=size==3?need3:size==4?need4:need5;
 if(cand.size()<need)return false;
 for(int a=0;a<=(int)cand.size()-need;a++){
  int x=cand[a];
  if(((x>>1)&~x&cells))continue;
  R[h]=x;
  int next=need>1?size:need4&&size==3?4:5;
  const auto &base=need>1?cand:sets[next];
  vector<int> out;
  int sat=0;
  if(size==3)for(int i=x;i;i&=i-1){int j=countr_zero((unsigned)i);if(++deg[j]==lim)sat|=1<<j;}
  for(int j=need>1?a+1:0;j<base.size();j++){
   int y=base[j];
   if(next==3&&(y&sat))continue;
   if(popcount((unsigned)(x&y))>1)continue;
   bool ok=true;
   if(need==1){
    for(int i=0;i<h;i++)if(popcount((unsigned)(R[i]&y))>1){ok=false;break;}
   }
   if(!ok)continue;
   // Only four triples or three triples and a 4-set can violate union >=8.
   // Two 4-sets and two triples have union >= 14-6 = 8.
   if(next==3){
    for(int i=0;i<h&&ok;i++)for(int k=0;k<i;k++)if(popcount((unsigned)(x|y|R[i]|R[k]))<8){ok=false;break;}
   }
   if(next==4&&size==3){
    for(int i=2;i<=h&&ok;i++)for(int k=1;k<i&&ok;k++)for(int l=0;l<k;l++)
     if(popcount((unsigned)(y|R[i]|R[k]|R[l]))<8){ok=false;break;}
   }
   if(ok)out.push_back(y);
  }
  if(rec(h+1,cells&~(x^(x>>1)),out,next,need3-(size==3),need4-(size==4),need5-(size==5)))return true;
  if(size==3)for(int i=x;i;i&=i-1)deg[countr_zero((unsigned)i)]--;
 }
 return false;
}
int main(){
 for(int i=0;i<8192;i++)if(popcount((unsigned)i)<=5)sets[popcount((unsigned)i)].push_back(i);
 for(int e=59;e<=61;e++)for(int f=0;f<=3;f++){
  int q=e-54-2*f,t=18-q-f;
  if(q<0||10*f+6*q+3*t>78)continue;
  cout<<"case "<<e<<" f="<<f<<" q="<<q<<endl;
  for(lim=(3*t+12)/13;lim<=6;lim++){
   fill(deg,deg+13,0);fill(nodes,nodes+20,0);
   int cells=4095;
   for(int i=0;i<lim;i++){
    int x=R[i]=1|(6<<(2*i));
    cells&=~(x^(x>>1));
    for(int j=0;j<13;j++)deg[j]+=x>>j&1;
   }
   vector<int> cand;
   for(int y:sets[3]){
    if(y&1)continue;
    bool ok=true;
    for(int i=0;i<lim;i++)if(popcount((unsigned)(R[i]&y))>1)ok=false;
    if(ok)cand.push_back(y);
   }
   // Initial triples all contain 0, so three together already have union 7
   // and a fourth within that union must be filtered.
   erase_if(cand,[](int y){
    for(int i=2;i<lim;i++)for(int j=1;j<i;j++)for(int k=0;k<j;k++)
      if(popcount((unsigned)(R[i]|R[j]|R[k]|y))<8)return true;
    return false;
   });
   cout<<t<<" "<<lim<<" "<<flush;
   bool ok=rec(lim,cells,cand,3,t-lim,q,f);
   cout<<ok<<" ";for(int i=0;i<=18;i++)cout<<nodes[i]<<" ";cout<<endl;
  }
 }
}
