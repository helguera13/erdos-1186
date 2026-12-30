// Cost-limited prefix tree. Bit zero is the first position, fixed to zero.
#include <cstdint>
#include <cstdlib>
#include <iostream>
using U = std::uint64_t;
U masks[51][17], live[51][13], rejected[51];

void visit(int n, U x, int cost) {
    ++live[n][cost];
    const int goal = n >= 47 ? n - 37 : (n <= 43 ? n - 34 : 0);
    if (cost < goal) {
        std::cerr << "counterexample " << n << ' ' << x << ' ' << cost << '\n';
        std::exit(1);
    }
    if (n >= 47) std::cout << n << ' ' << cost << ' ' << x << '\n';
    if (n == 50) return;
    int zero = cost, one = cost;
    for (int j = 0; j < n / 3; ++j) {
        U m = masks[n][j], y = x & m;
        zero += (y == 0);
        one += (y == m);
    }
    if (zero <= 12) visit(n+1, x, zero);
    else ++rejected[n+1];
    if (one <= 12) visit(n+1, x | (U(1)<<n), one);
    else ++rejected[n+1];
}

int main() {
    for (int end = 3; end < 50; ++end)
        for (int d = 1; 3*d <= end; ++d)
            for (int i = 1; i <= 3; ++i)
                masks[end][d-1] |= U(1) << (end-i*d);
    visit(1,0,0);
    U missing = 0;
    for (int n = 1; n <= 50; ++n) {
        missing = 2*missing + rejected[n];
        U sum = missing;
        std::cout << "tree " << n << ' ' << rejected[n];
        for (U count : live[n]) {
            sum += count;
            std::cout << ' ' << count;
        }
        std::cout << '\n';
        if (sum != (U(1) << (n-1))) return 2;
    }
    return !std::cout.flush();
}
