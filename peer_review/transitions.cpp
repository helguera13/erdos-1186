// Independent exhaustive check for the referee. The variables are adjacent
// changes, not colours. Each AP imposes three parity equations on disjoint
// blocks of changes. Resolve an AP when its last variable is assigned.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Bits = std::uint64_t;
struct Test { Bits variable, other1, other2; };
std::vector<Test> completed[50];
int order[50], length, limit;
bool prefix[51];
Bits counts[51][13], visited[51];

Bits bit(int k) { return Bits(1) << k; }
Bits interval(int a, int b) { return bit(b) - bit(a); }
int parity(Bits w) { return __builtin_parityll(w); }

void prepare() {
    // Change k is colour[k] XOR colour[k+1]. Reverse adjacent pairs
    // inside blocks while preserving every required observation length.
    for (int i=0; i<length-1; ++i) order[i]=i;
    for (int i=0; i+1<length-1; i+=2)
        if (i<34 || i==42 || i==44) std::swap(order[i], order[i+1]);
    Bits known=0;
    for (int j=0; j<length; ++j) {
        prefix[j+1]=(known==interval(0,j));
        if (j+1<length) known |= bit(order[j]);
    }
    for (int n=1; n<=length; ++n)
        if ((n==length || (35<=n && n<=43) || n>=47) && !prefix[n])
            throw std::logic_error("missing observation length");

    int edges=0;
    for (int a=0; a<length; ++a) for (int z=a+1; z<length; ++z) {
        if ((z-a)%3) continue;
        int b=(2*a+z)/3, c=(a+2*z)/3;
        std::array<Bits,3> eq{interval(a,b),interval(b,c),interval(c,z)};
        int j=length-2;
        while (order[j]<a || order[j]>=z) --j;
        for (auto &mask : eq) if (mask & bit(order[j])) {
            std::swap(mask,eq[0]);
            break;
        }
        if (!(eq[0] & bit(order[j]))) throw std::logic_error("wrong block");
        completed[j].push_back({eq[0],eq[1],eq[2]});
        ++edges;
    }
    int expected=0;
    for (int d=1; 3*d<length; ++d) expected+=length-3*d;
    if (expected!=edges) throw std::logic_error("edge count");
    std::cout << "parameters " << length << ' ' << limit << ' ' << edges << '\n';
}

void visit(int j, Bits changes, int hits) {
    ++visited[j+1];
    if (prefix[j+1]) {
        ++counts[j+1][hits];
        if (j+1>=47)
            std::cout << "changes " << j+1 << ' ' << hits << ' ' << changes << '\n';
    }
    if (j==length-1) return;
    int with0=hits, with1=hits;
    for (const Test &t : completed[j]) {
        // Unassigned bits are zero. Flipping the current change toggles
        // exactly one of these three equations.
        int possible=1-(parity(changes&t.other1) | parity(changes&t.other2));
        int value=parity(changes&t.variable);
        with0+=possible & (1-value);
        with1+=possible & value;
    }
    if (with0<=limit) visit(j+1,changes,with0);
    if (with1<=limit) visit(j+1,changes|bit(order[j]),with1);
}

int main(int argc, char **argv) {
    if (argc!=3) return 2;
    length=std::stoi(argv[1]);
    limit=std::stoi(argv[2]);
    if (length<4 || length>50 || limit<0 || limit>12) return 2;
    prepare();
    visit(0,0,0);
    Bits total=0;
    for (int n=1; n<=length; ++n) {
        total+=visited[n];
        if (prefix[n]) {
            Bits sum=0;
            std::cout << "histogram " << n;
            for (int t=0; t<=limit; ++t) {
                std::cout << ' ' << counts[n][t];
                sum+=counts[n][t];
            }
            if (sum!=visited[n]) return 3;
            std::cout << '\n';
        }
    }
    std::cout << "finished " << total << '\n';
    return std::cout ? 0 : 4;
}
