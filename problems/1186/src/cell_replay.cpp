// Independent finite check. A bit is an absolute position in the final
// interval. Each triple is a literal three-element set, no lookup chunks.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
using Word = uint64_t;
struct Layer {
    Word bit, triple[18];
    int size;
};
Layer layers[55]{};
int length, limit;
Word nodes, excluded[44];
constexpr Word bit(int i) { return Word(1) << i; }

void grow(Word black, int n, int cost) {
    ++nodes;
    if (limit == 8 && n >= 35 && n <= 43 && cost < n-34) ++excluded[n];
    if (length==50 && limit==12 && n>=47)
        std::cout << "P " << n << ' ' << cost << ' ' << (black >> ((50-n+1)/2)) << '\n';
    if (n == length) {
        std::cout << "W " << cost << ' ' << black << '\n';
        return;
    }
    const auto &s = layers[n];
    int whiteCost = cost, blackCost = cost;
    for (int d=0; d<s.size; ++d) {
        Word mask = s.triple[d], subset = black & mask;
        whiteCost += subset == 0;
        blackCost += subset == mask;
    }
    if (whiteCost <= limit) grow(black, n+1, whiteCost);
    if (blackCost <= limit) grow(black | s.bit, n+1, blackCost);
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    length = std::stoi(argv[1]);
    limit = std::stoi(argv[2]);
    int begin = std::stoi(argv[3]), end = std::stoi(argv[4]);
    if (length<16 || length>55 || limit<0 || limit>21 ||
        begin<0 || begin>=end || end>32768) return 2;
    // The initial interval [lo,lo+16) has a white left end.
    int lo = (length-16)/2, left = lo, right = lo+15;
    for (int n=16; n<length; ++n) {
        int dir = n%2 ? 1 : -1;
        int pos = dir==1 ? --left : ++right;
        auto &s = layers[n];
        s.bit = bit(pos);
        for (int d=1; 3*d<=n; ++d)
            s.triple[s.size++] = bit(pos+dir*d) | bit(pos+2*dir*d) | bit(pos+3*dir*d);
    }
    if (left != 0 || right != length-1) return 3;
    for (int j=begin; j<end; ++j) {
        Word pattern = (j*11939u)%32768;
        Word black = pattern << (lo+1);
        int cost = 0;
        for (int i=lo; i<lo+16; ++i)
            for (int d=1; i+3*d<lo+16; ++d) {
                int count = 0;
                for (int p=i; p<=i+3*d; p+=d) count += !!(black & bit(p));
                cost += count==0 || count==4;
            }
        if (cost<=limit) grow(black,16,cost);
    }
    if (limit==8)
        for (int n=35;n<=43;++n) std::cout << "E " << n << ' ' << excluded[n] << '\n';
    std::cout << "N " << begin << ' ' << end << ' ' << nodes << '\n';
    return std::cout ? 0 : 4;
}
