// C++17 -O3. Reuse the exact rank-based greedy and piecewise-linear V_h sweep.
#define main lya1_reference_program
#include "lya1_sim.cpp"
#undef main

#include <cstdint>
#include <limits>
#include <map>
#include <set>

constexpr int first_p=64, last_p=1024;
constexpr double match_tol=1e-9;

struct Moments {
    double center=0, count=0, first=0, second=0, third=0;
};

struct Cubic {
    double a,b,c,d;
    double apply(const Moments& m,double y,double scale) const {
        const double u=(m.center-y)*scale;
        const double v=((d*u+c)*u+b)*u+a;
        return v*m.count+(((3*d*u+2*c)*u+b)*m.first
             +((3*d*u+c)*m.second+d*scale*m.third)*scale)*scale;
    }
};

// Range sums of an exact cubic. Each node uses moments about its own center,
// so small tent widths never require subtracting global coordinate moments.
struct KernelIndex {
    const Vec coords;
    int size=1;
    std::vector<Moments> tree;
    static Vec unique(Vec x) {
        std::sort(x.begin(),x.end());
        x.erase(std::unique(x.begin(),x.end()),x.end());
        return x;
    }
    explicit KernelIndex(const Vec& locations):coords(unique(locations)) {
        while (size<int(coords.size())) size*=2;
        tree.resize(2*size);
        for (int i=0;i<int(coords.size());++i) tree[size+i].center=coords[i];
        for (int i=int(coords.size());i<size;++i) tree[size+i].center=1;
        for (int k=size-1;k>0;--k) tree[k].center=(tree[2*k].center+tree[2*k+1].center)/2;
    }

    void add(double x) {
        int i=int(std::lower_bound(coords.begin(),coords.end(),x)-coords.begin())+size;
        for (;i>0;i/=2) {
            auto& m=tree[i];
            const double v=x-m.center;
            m.count+=1;
            m.first+=v;
            m.second+=v*v;
            m.third+=v*v*v;
        }
    }

    double segment(double a,double b,double y,double scale,const Cubic& k) const {
        const auto i=std::lower_bound(coords.begin(),coords.end(),a);
        const auto j=b>=1 ? coords.end() : std::lower_bound(i,coords.end(),b);
        int l=int(i-coords.begin())+size,r=int(j-coords.begin())+size;
        double value=0;
        while (l<r) {
            if (l&1) value+=k.apply(tree[l++],y,scale);
            if (r&1) value+=k.apply(tree[--r],y,scale);
            l/=2;
            r/=2;
        }
        return value;
    }

    double arc(double a,double b,double y,double scale,const Cubic& k) const {
        if (b<=0) return segment(a+1,b+1,y+1,scale,k);
        if (a>=1) return segment(a-1,b-1,y-1,scale,k);
        double sum=segment(std::max(0.,a),std::min(1.,b),y,scale,k);
        if (a<0) sum+=segment(a+1,1,y+1,scale,k);
        if (b>1) sum+=segment(0,b-1,y-1,scale,k);
        return sum;
    }

    double increment(double y,int p) const {
        const std::array<Cubic,3> cubic{{{1./3,0,-7./8,15./32},
                                 {1,-2,9./8,-19./96},
                                 {-2./3,.5,-.125,1./96}}};
        const std::array<int,4> edge{0,1,2,4};
        double value=1./6;
        if (y==1.) y=0;
        for (int j=0;j<3;++j) {
            const double a=double(edge[j])/p,b=double(edge[j+1])/p;
            value+=arc(y+a,y+b,y,p,cubic[j]);
            value+=arc(y-b,y-a,y,-p,cubic[j]);
        }
        return value/p;
    }
};

int ceil_power(int n) { int q=1; while (q<n) q*=2; return q; }

std::vector<int> binary_gaps(int n) {
    const int q=ceil_power(n);
    std::vector<int> gaps;
    gaps.reserve(n);
    int reverse=0, last=0;
    for (int j=0;j<q;++j) {
        if (reverse<n && j>0) {
            gaps.push_back(j-last);
            last=j;
        }
        int bit=q/2;
        while (bit && (reverse&bit)) { reverse^=bit; bit/=2; }
        reverse^=bit;
    }
    gaps.push_back(q-last);
    return gaps;
}

bool rotation_match(const std::vector<int>& word,const std::vector<int>& pattern) {
    const int n=int(pattern.size());
    std::vector<int> failure(n);
    for (int i=1,k=0;i<n;++i) {
        while (k && pattern[k]!=pattern[i]) k=failure[k-1];
        if (pattern[k]==pattern[i]) ++k;
        failure[i]=k;
    }
    for (int i=0,k=0;i<2*n-1;++i) {
        const int x=word[i%n];
        while (k && pattern[k]!=x) k=failure[k-1];
        if (pattern[k]==x) ++k;
        if (k==n) return true;
    }
    return false;
}

// Endpoint match up to rotation and reflection of the van der Corput prefix.
bool binary_match(const Vec& x) {
    const int n=int(x.size()),q=ceil_power(n);
    std::vector<int> gaps;
    gaps.reserve(n);
    int prev=0;
    for (int i=1;i<n;++i) {
        const double t=(x[i]-x[0])*q;
        const int k=int(std::lround(t));
        if (k<=prev || k>=q || std::abs(t-k)>q*match_tol) return false;
        gaps.push_back(k-prev);
        prev=k;
    }
    gaps.push_back(q-prev);
    auto pattern=binary_gaps(n);
    if (rotation_match(gaps,pattern)) return true;
    std::reverse(pattern.begin(),pattern.end());
    return rotation_match(gaps,pattern);
}

struct Band {
    int p,begin,first_avg;
    Vec ring;
    double value=0, rolling=0, correction=0, err=0;
    double point_max=-1, avg_max=-1, deep_avg_max=-1, point_fixed=-1;
    int np=0,na=0,nd=0,nf=0,points=0;

    Band(int p,int m):p(p),begin(std::max(m,31*p+1)),first_avg(std::max(m+p,32*p)),ring(p) {}

    void observe(int n) {
        const auto index=n%p;
        rolling+=value-ring[index];
        ring[index]=value;
        if (n>=32*p) {
            ++points;
            if (value>point_max) { point_max=value; np=n; }
            if (n<=64*p && value>point_fixed) { point_fixed=value; nf=n; }
        }
        if (n>=first_avg) {
            if (rolling/p>avg_max) { avg_max=rolling/p; na=n; }
            if (n>=64*p && rolling/p>deep_avg_max) { deep_avg_max=rolling/p; nd=n; }
        }
    }
    void add(double gain) {
        const double d=gain-correction,u=value+d;
        correction=(u-value)-d;
        value=u;
    }
};

double detail(const Vec& x,int p) { return Field(x,1./p,false).v-Field(x,2./p,false).v/4; }

int main(int argc,char** argv) {
    if (argc!=4 && argc!=5) return 2;
    const int limit=std::stoi(argv[1]);
    const std::string stem=argv[2], mode=argv[3];
    int m;
    if (!(std::cin>>m) || m<1 || m>limit) return 2;
    const auto started=std::chrono::steady_clock::now();
    Vec insertions(m);
    for (double& y:insertions) if (!(std::cin>>y)) return 2;
    if (mode=="extend" && argc==5) {
        std::ifstream source(argv[4],std::ios::binary);
        if (!source) return 2;
        for (double y:insertions) {
            double past;
            if (!source.read(reinterpret_cast<char*>(&past),sizeof past) || y!=past) return 2;
        }
        double z;
        while (int(insertions.size())<limit && source.read(reinterpret_cast<char*>(&z),sizeof z))
            insertions.push_back(z);
        Vec sorted=insertions;
        sorted.reserve(limit);
        insertions.reserve(limit);
        std::sort(sorted.begin(),sorted.end());
        for (int n=int(insertions.size());n<limit;++n) {
            if (n%256==0 && std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count()>480)
                break;
            Greedy g(sorted,false);
            const double y=wrap(g.center(g.first));
            insert(sorted,y);
            insertions.push_back(y);
        }
    } else if (mode=="run") {
        Vec x=insertions;
        x.reserve(limit);
        insertions.reserve(limit);
        std::sort(x.begin(),x.end());
        for (int n=m;n<limit;++n) {
            if (n%256==0 && std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count()>480)
                break;
            Greedy g(x,false);
            const double y=wrap(g.center(g.first));
            insert(x,y);
            insertions.push_back(y);
        }
    } else return 2;
    const int N=int(insertions.size());
    const double greedy_seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count();
    std::ofstream out(stem+"_sequence.bin",std::ios::binary);
    out.write(reinterpret_cast<const char*>(insertions.data()),N*sizeof(double));
    if (!out) return 2;

    std::ofstream geom(stem+"_geom.csv"), dense(stem+"_max.csv");
    geom << std::setprecision(17) << "n,p,avg,delta,binary,error\n";
    dense << std::setprecision(17) << "p,rows,point_max,n_point,avg_max,n_avg,deep_avg_max,n_deep,point_fixed,n_point_fixed,error\n";
    if (!geom || !dense) return 2;
    std::vector<bool> sampled(N+1);
    for (int k=0;std::exp2(k/64.)<N+1.;++k) {
        const int n=int(std::lround(std::exp2(k/64.)));
        if (n<=N) sampled[n]=true;
    }
    sampled[N]=true;
    for (int p=first_p;p<=last_p;p*=2)
        for (int depth:{32,48,64,96,128,192,256,384,512,768,1024,1536,2048,4096})
            if (depth*p<=N) sampled[depth*p]=true;
    std::vector<Band> bands;
    for (int p=first_p;p<=last_p;p*=2)
        bands.emplace_back(p,m);
    KernelIndex index(insertions);
    Vec x(insertions.begin(),insertions.begin()+m);
    x.reserve(N);
    std::sort(x.begin(),x.end());
    for (double y:x) index.add(y);
    for (int n=m;n<=N;++n) {
        const bool check=sampled[n] && (n%2048==0 || n==N || n==32*first_p);
        const bool emit=sampled[n] && n>=32*first_p;
        const bool match=emit && binary_match(x);
        for (auto& b:bands) {
            if (n<b.begin) break;
            if (n==b.begin) b.value=detail(x,b.p);
            b.observe(n);
            if (n>=b.first_avg && emit) {
                double err=0;
                if (check) {
                    err=std::abs(detail(x,b.p)-b.value);
                    b.err=std::max(b.err,err);
                    if (err>1e-8) throw std::runtime_error("kernel drift above validation tolerance");
                }
                geom << n << ',' << b.p << ',' << b.rolling/b.p << ',' << b.value << ','
                     << match << ',' << err << '\n';
            }
        }
        if (n<N) {
            const double y=insertions[n];
            for (auto& b:bands) {
                if (n<b.begin) break;
                b.add(index.increment(y,b.p));
            }
            index.add(y);
            insert(x,y);
        }
    }
    for (const auto& b:bands)
        dense << b.p << ',' << b.points << ',' << b.point_max << ',' << b.np << ','
              << b.avg_max << ',' << b.na << ',' << b.deep_avg_max << ',' << b.nd << ','
              << b.point_fixed << ',' << b.nf << ',' << b.err << '\n';
    std::cout << std::setprecision(9) << "n " << N << " greedy " << greedy_seconds
              << " wall " << std::chrono::duration<double>(
                  std::chrono::steady_clock::now()-started).count() << '\n';
}
