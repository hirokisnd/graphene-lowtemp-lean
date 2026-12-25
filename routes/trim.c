/* Etching of an armchair graphene edge, one edge dimer at a time.
   Dimers of neighbouring rows interlock like bricks, so the edge is a chain of steps +-1 (row spacing 0.123 nm,
   column spacing 0.213 nm). A dimer can leave where the edge has a local maximum. Leaving a straight stretch opens
   a new notch (rate 1); widening a notch or removing a leftover is `s` times faster.
   usage: trim columns s runs seed rows...   prints: rows removed, rms roughness (rows), then optional profiles */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
static uint64_t x;static double U(void){x^=x>>12;x^=x<<25;x^=x>>27;return ((x*2685821657736338717ULL)>>11)*(1.0/9007199254740992.0);}
static int n,*h,*list[2],cnt[2],*pos,*cls;
static int H(int i){return h[(i+n)%n];}
static int kind(int i){ /* -1 no event, 0 nucleation, 1 kink */
  if(!(H(i)>H(i-1)&&H(i)>H(i+1)))return -1;
  int a=H(i-1)-H(i-2),b=H(i+2)-H(i+1); /* flat: a=-1, b=+1 */
  return (a==-1&&b==1)?0:1;}
static void upd(int i){i=(i+n)%n;int k=kind(i),c=cls[i];if(k==c)return;
  if(c>=0){int l=list[c][--cnt[c]];list[c][pos[i]]=l;pos[l]=pos[i];}
  if(k>=0){list[k][cnt[k]]=i;pos[i]=cnt[k]++;}cls[i]=k;}
int main(int c,char**v){
  n=atoi(v[1]);double s=atof(v[2]);int runs=atoi(v[3]);x=atoll(v[4])*0x9E3779B97F4A7C15ULL+1;int dump=!strcmp(v[5],"dump"),bytime=!strcmp(v[5],"time");int a0=(dump||bytime)?6:5;
  h=malloc(n*4);pos=malloc(n*4);cls=malloc(n*4);list[0]=malloc(n*4);list[1]=malloc(n*4);
  for(int r=0;r<20;r++)U();
  for(int r=0;r<runs;r++){double t=0,sum=0;cnt[0]=cnt[1]=0;for(int i=0;i<n;i++){h[i]=i&1;cls[i]=-1;}for(int i=0;i<n;i++)upd(i);
    for(int a=a0;a<c;a++){double goal=atof(v[a]);
      while(bytime?1:sum/n<goal){double R=cnt[0]+s*cnt[1],dt=-log(1-U())/R;if(bytime&&t+dt>goal){t=goal;break;}t+=dt;
        int k=U()*R<cnt[0]?0:1;if(!cnt[k])k=!k;int i=list[k][(int)(U()*cnt[k])];h[i]-=2;sum+=2;for(int d=-2;d<=2;d++)upd(i+d);}
      double m=0,q=0;for(int i=0;i<n;i++)m+=h[i];m/=n;for(int i=0;i<n;i++)q+=(h[i]-m)*(h[i]-m);
      printf("%g %g %g",goal,sqrt(q/n),t);if(dump)for(int i=0;i<n;i++)printf(" %d",h[i]);printf("\n");}}
}
