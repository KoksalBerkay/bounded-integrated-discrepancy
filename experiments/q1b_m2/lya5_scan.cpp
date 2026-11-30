// Ordered matched lengths and instantaneous bands. Build with C++17 -O3.
#define main lya1_reference_program
#include "lya1_sim.cpp"
#undef main

#include <cstdint>
#include <set>

constexpr int horizon = 1 << 17;

int log2nat(int n) {
    int out = 0;
    while (n > 1) { n >>= 1; ++out; }
    return out;
}

int depth(int n) {
    const int j = log2nat(n);
    int d = 0;
    while ((d+1)*(d+1) <= j) ++d;
    return d;
}

struct Match {
    // -1, 0, +1 mean rejected, within the precision guard, and certified.
    int status;
    long double scaled_error;
};

// The oldest coordinate supplies a temporary origin. If a match exists,
// each coordinate difference is within <1/(2H) of its true grid label.
Match block(const Vec& x, int from, int k, int H) {
    if (k <= 1) return {1,0};
    int q = 1;
    while (q < k) q *= 2;
    std::vector<int> labels(k);
    long double low = 0, high = 0;
    const long double origin = x[from];
    // Guard in H-scaled units. Bounds errors of subtraction, multiplication,
    // residual formation and span even on platforms with 64-bit long double.
    const long double guard = 16*std::numeric_limits<long double>::epsilon()*H;
    for (int i = 1; i < k; ++i) {
        const long double relative = ((long double)x[from+i]-origin)*q;
        const int nearest = int(std::lround(relative));
        labels[i] = nearest & (q-1);
        const long double error = (relative-nearest)*(H/q);
        low = std::min(low,error);
        high = std::max(high,error);
        if (high-low > .5L+guard) return {-1,(high-low)/2};
    }
    // Every consecutive completed pair must be antipodal. The next level
    // checks their doubled first coordinates; an unpaired last entry survives.
    for (int stride = 1, modulus = q; modulus > 1; stride *= 2, modulus /= 2)
        for (int i = 0; i+stride < k; i += 2*stride)
            if (((labels[i+stride]-labels[i]) & (modulus-1)) != modulus/2)
                return {-1,(high-low)/2};
    return {high-low < .5L-guard ? 1 : 0,(high-low)/2};
}

struct Matched {
    int H=0, upper=0, guarded=0;
    long double error=0;
};
Matched matched(const Vec& x, int m, int n) {
    Matched out;
    for (int H = 1 << log2nat(n); H >= 1; H /= 2) {
        const int r = n%H, first=n-r-H;
        if (first < m) continue;
        const auto a = block(x,first,H,H);
        if (a.status < 0) continue;
        const auto b = block(x,n-r,r,H);
        if (b.status < 0) continue;
        if (out.upper==0) out.upper=H;
        if (a.status==0 || b.status==0) { ++out.guarded; continue; }
        out.H=H;
        out.error=std::max(a.scaled_error,b.scaled_error);
        break;
    }
    return out;
}

int main(int argc,char** argv) {
    if (argc==2 && std::string(argv[1])=="probe") {
        int k,H;
        while (std::cin>>k>>H) {
            Vec x(k);
            for (double& a:x) std::cin>>a;
            const auto out=block(x,0,k,H);
            std::cout<<std::setprecision(18)<<out.status<<','<<out.scaled_error<<'\n';
        }
        return 0;
    }
    if (argc!=4) return 2;
    const auto start=std::chrono::steady_clock::now();
    int m;
    if(!(std::cin>>m) || m<1 || m>horizon) return 2;
    Vec points(m);
    for(double& a:points) if(!(std::cin>>a)) return 2;
    Vec x=points;
    points.reserve(horizon);
    x.reserve(horizon);
    std::sort(x.begin(),x.end());
    std::ifstream prior(argv[1],std::ios::binary);
    std::ofstream times(std::string(argv[2])+"_states.csv"), bands(std::string(argv[2])+"_bands.csv");
    if(!prior || !times || !bands) return 2;
    for(double a:points) {
        double expected;
        if(!prior.read(reinterpret_cast<char*>(&expected),sizeof expected) || a!=expected)
            throw std::runtime_error("initial coordinates differ");
    }
    times<<"n,J,depth,pairs,H,H_upper,guarded,delta_fit,u,first_uncovered\n";
    bands<<"n,j,relative,depth_pair,depth_detail,Vj,Vj1,pair,detail,lean_pair,R_max\n";
    times<<std::setprecision(17);
    bands<<std::setprecision(17);
    std::set<int> schedule{m,horizon};
    const int rate=std::stoi(argv[3]);
    for(int k=0;k<=17*rate;++k) {
        const int n=int(std::lround(std::exp2(double(k)/rate)));
        if(n>=m && n<=horizon) schedule.insert(n);
    }
    for(int j=1;j<=17;++j)
        for(int d:{-1,0,1}) {
            const int n=(1<<j)+d;
            if(n>=m && n<=horizon) schedule.insert(n);
        }
    // Add known fine/coarse witness times from the prior experiments.
    for(int n:{9280,17484,89872,96075,105492,131032})
        if(n>=m) schedule.insert(n);
    double greedy_wall=0,measure_wall=0;
    for(int n=m;n<=horizon;++n) {
        if(schedule.count(n)) {
            const auto started=std::chrono::steady_clock::now();
            const int J=log2nat(n), L=depth(n), a=std::max(0,J-2*L)/2;
            const auto mh=matched(points,m,n);
            const int h=log2nat(mh.H), u=std::min(a,std::max(0,h-L)/2);
            const int lo=L+2*u,hi=J-L;
            times<<n<<','<<J<<','<<L<<','<<a<<','<<mh.H<<','<<mh.upper<<','<<mh.guarded
                 <<','<<mh.error<<','<<u<<','<<lo<<'\n';
            if(lo<=hi) {
                double prev=Field(x,std::ldexp(1.,-lo-1),false).v;
                for(int j=lo;j<=hi;++j) {
                    const double now=Field(x,std::ldexp(1.,-j-2),false).v;
                    const int offset=j-L;
                    bool lean_pair=(offset%2==0 && offset/2<a);
                    bands<<n<<','<<j<<','<<(h-j)<<','<<std::ldexp(double(n),-j-1)
                         <<','<<std::ldexp(double(n),-j-2)<<','<<prev<<','<<now<<','
                         <<prev+now<<','<<now-prev/4<<','<<lean_pair<<','<<j-lo<<'\n';
                    prev=now;
                }
            }
            measure_wall+=std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count();
        }
        if(n==horizon) break;
        if(n%256==0 && std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>500)
            throw std::runtime_error("internal wall-time limit");
        const auto started=std::chrono::steady_clock::now();
        Greedy g(x,false);
        const double y=wrap(g.center(g.first));
        double expected;
        if(!prior.read(reinterpret_cast<char*>(&expected),sizeof expected) || y!=expected)
            throw std::runtime_error("greedy replay mismatch at "+std::to_string(n));
        insert(x,y);
        points.push_back(y);
        greedy_wall+=std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count();
    }
    std::cout<<horizon<<" points; "<<horizon-m<<" exact choices replayed; "
             <<greedy_wall<<" s greedy; "<<measure_wall<<" s matching and bands; "
             <<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<" s total\n";
}
