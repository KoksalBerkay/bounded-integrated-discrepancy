// Direct period averages via the original knot sweep, without cubic moments.
#define main lya1_reference_program
#include "lya1_sim.cpp"
#undef main

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    if (std::string(argv[1])=="canonical") {
        std::cout << std::setprecision(17) << "p,avg,peak\n";
        for (int p=64;p<=1024;p*=2) {
            Vec x;
            double sum=0, high=0;
            for (int i=0;i<p;++i) {
                double value=0, h=.5;
                for (int j=i;j;j/=2,h/=2) value+=h*(j&1);
                insert(x,value);
                double d=Field(x,1./p,false).v-Field(x,2./p,false).v/4;
                sum+=d;
                high=std::max(high,d);
            }
            std::cout << p << ',' << sum/p << ',' << high << '\n';
        }
        return 0;
    }
    std::ifstream in(argv[1],std::ios::binary);
    Vec whole;
    double x;
    while (in.read(reinterpret_cast<char*>(&x),sizeof x)) whole.push_back(x);
    int n,p;
    std::cout << std::setprecision(17) << "n,p,avg,delta,period_point_max\n";
    while (std::cin>>n>>p) {
        if (n>int(whole.size()) || n<p || p<1) return 2;
        int begin=n-p+1;
        Vec x(whole.begin(),whole.begin()+begin);
        x.reserve(n);
        std::sort(x.begin(),x.end());
        long double sum=0;
        double d=0,best=-1;
        for (int t=begin;t<=n;++t) {
            d=Field(x,1./p,false).v-Field(x,2./p,false).v/4;
            sum+=d;
            best=std::max(best,d);
            if (t<n) insert(x,whole[t]);
        }
        std::cout << n << ',' << p << ',' << double(sum/p) << ',' << d << ',' << best << '\n';
    }
}
