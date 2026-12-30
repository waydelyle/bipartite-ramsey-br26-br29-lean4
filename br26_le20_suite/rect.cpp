#include <algorithm>
#include <bit>
#include <iostream>
#include <vector>
#include <array>
using namespace std;
int m=18,n=13;
int cells[22],deg[22],R[22];
long long nodes[22];
array<vector<int>,6> choices;
bool rec(int h,const vector<int>&cand){
 nodes[h]++;
 if(h==m){
  for(int i=0;i<m;i++)cout<<R[i]<<' ';
  cout<<endl;return true;
 }
 int size=deg[h];
 int same=1;while(h+same<m&&deg[h+same]==size)same++;
 if(cand.size()<same)return false;
 for(int p=0;p<=(int)cand.size()-same;p++){
  int x=cand[p];
  // Choose initial elements within each cell of indistinguishable columns.
  if(((x>>1)&~x&cells[h]))continue;
  R[h]=x;
  cells[h+1]=cells[h]&~(x^(x>>1));
  const auto &base=(same>1?cand:choices[deg[h+1]]);
  vector<int> out;
  for(int j=(same>1?p+1:0);j<base.size();j++){
   int y=base[j];bool ok=true;
   for(int i=(same>1?h:0);i<=h;i++)if(popcount((unsigned)(R[i]&y))>=2){ok=false;break;}
   if(!ok)continue;
   if(size<=4){
    for(int i=(same>1?h:2);i<=h&&ok;i++)for(int b=1;b<i&&ok;b++)for(int c=0;c<b;c++)
     if(popcount((unsigned)(R[i]|R[b]|R[c]|y))<8){ok=false;break;}
   }
   if(ok)out.push_back(y);
  }
  if(rec(h+1,out))return true;
 }
 return false;
}
int main(){
 cells[0]=(1<<(n-1))-1;
 for(int i=1;i<1<<n;i++)if(popcount((unsigned)i)<=5)choices[popcount((unsigned)i)].push_back(i);
 for(int e=61;e>=59;e--)for(int a=0;a<=1;a++)for(int f=0;f<=3;f++){
  int b=e-54+a-2*f,c=m-a-b-f;
  if(b<0||6*b+10*f+3*c+a>78)continue;
  int i=0;
  for(int z:{5,4,3,2})for(int q=0;q<(z==5?f:z==4?b:z==3?c:a);q++)deg[i++]=z;
  fill(nodes,nodes+22,0);
  cout<<"case "<<e<<" "<<f<<" "<<b<<" "<<c<<" "<<a<<endl;
  bool res=rec(0,choices[deg[0]]);
  cout<<res<<" nodes ";for(int j=0;j<=m;j++)cout<<nodes[j]<<" ";cout<<endl;
 }
}
