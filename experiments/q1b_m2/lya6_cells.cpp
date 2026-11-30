// Record exact tent fields and half-open cell occupancy in the sample windows.
#define main lya1_reference_program
#include "lya1_sim.cpp"
#undef main

constexpr int start_n=8192, end_n=65536, phases=4;

void record(const Vec& x, int p, std::ostream& out) {
    const int n=x.size();
    Field f(x,1./p,false);
    out.write(reinterpret_cast<const char*>(&f.v),sizeof(double));
    Vec c(p),d(p);
    for (int phase=0;phase<phases;++phase) {
        const double shift=double(phase)/phases;
        std::fill(d.begin(),d.end(),-double(n)/p);
        // Values at the centres run in ascending order around the circle.
        size_t index=0;
        for (int k=0;k<p;++k) {
            const double y=wrap((k+.5+shift)/p);
            if(k>0 && y<1./p) index=0;
            while (index+1<f.knots.size() && f.knots[index+1].x<=y) ++index;
            const auto& knot=f.knots[index];
            c[k]=knot.f+knot.slope*(y-knot.x);
        }
        for (double y:x) {
            int k=int(std::floor(y*p-shift));
            ++d[(k+p)%p];
        }
        out.write(reinterpret_cast<const char*>(c.data()),p*sizeof(double));
        out.write(reinterpret_cast<const char*>(d.data()),p*sizeof(double));
    }
}

int main(int argc,char** argv) {
    if(argc!=3) return 2;
    const auto started=std::chrono::steady_clock::now();
    std::string stem=argv[1],mode=argv[2];
    std::ofstream files[2],points_out(stem+"_sequence.bin",std::ios::binary);
    if(!points_out) return 2;
    files[0].open(stem+"_128.bin",std::ios::binary);
    files[1].open(stem+"_256.bin",std::ios::binary);
    if (!files[0] || !files[1]) return 2;
    Vec order;
    int m;
    if (mode=="binary") {
        m=1;
        order.push_back(0);
    } else {
        if (!(std::cin>>m) || m<1) return 2;
        order.resize(m);
        for(double& v:order) if(!(std::cin>>v)) return 2;
    }
    order.reserve(end_n);
    Vec x=order;
    std::sort(x.begin(),x.end());
    x.reserve(end_n);
    for (int n=m;n<=end_n;++n) {
        if (n>=start_n) {
            if (n%32==0) record(x,128,files[0]);
            if (n%64==0) record(x,256,files[1]);
        }
        if (n==end_n) break;
        double y=0;
        if (mode=="binary") {
            double h=.5;
            for (int bits=n;bits;bits/=2,h/=2) if(bits&1) y+=h;
        } else {
            Greedy g(x,false);
            y=wrap(g.center(g.first));
        }
        insert(x,y);
        order.push_back(y);
    }
    points_out.write(reinterpret_cast<const char*>(order.data()),order.size()*sizeof(double));
    if (!points_out || !files[0] || !files[1]) return 2;
    std::cout << end_n << " points " << std::chrono::duration<double>(
        std::chrono::steady_clock::now()-started).count() << " s\n";
}
