#include <bit>
#include <vector>
#include <iostream>
using namespace std;
int R[18]={3};
long long visits=0;
vector<int> opts[5];
bool rec(int h,int cells,const vector<int>&cand,int fours){
 visits++;
 if(h==18){
  for(int i=0;i<18;i++)cout<<R[i]<<" ";
  cout<<endl;return true;
 }
 if(cand.size()<(fours?fours:18-h))return false;
 for(int i=0;i<cand.size();i++){
  int x=cand[i];
  if((x>>1)&~x&cells)continue;
  R[h]=x;
  const auto &base=fours==1?opts[3]:cand;
  vector<int> out;
  for(int j=fours==1?0:i+1;j<base.size();j++){
   int y=base[j];bool ok=true;
   for(int a=fours==1?0:h;a<=h&&ok;a++){
    if(popcount((unsigned)(R[a]&y))>1)ok=false;
    for(int b=0;b<a&&ok;b++)for(int c=0;c<b;c++)
      if(popcount((unsigned)(R[a]|R[b]|R[c]|y))<8){ok=false;break;}
   }
   if(ok)out.push_back(y);
  }
  if(rec(h+1,cells&~(x^(x>>1)),out,max(0,fours-1)))return true;
 }
 return false;
}
int main(){
 for(int i=0;i<8192;i++)if(popcount((unsigned)(i>>2))==3&&((i&3)!=3))opts[popcount((unsigned)i)].push_back(i);
 for(int f=6;f<=8;f++){visits=0;cout<<f<<" "<<rec(1,4093,opts[4],f)<<" "<<visits<<endl;}
}
