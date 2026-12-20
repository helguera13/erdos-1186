# Why short residue chains improve the four-term bound

**AI-generated study notes and self-contained candidate argument.** [Erdős #1186](https://www.erdosproblems.com/1186) asks for bounds or asymptotics for monochromatic progressions in two-coloured intervals. This is a proposed partial result for $k=4$ only. The finite inputs have separate AI checks. The notes are intended to help a contributor reconstruct and write their own account.

## 1. What can one window tell us?

Colour the integers $0,\ldots,n-1$ with two colours, allowing a constant colouring. A **hit** is a monochromatic arithmetic progression $(a,a+s,a+2s,a+3s)$ with integers $a\ge0$, $s\ge1$ and $a+3s<n$. Count it once by $(a,s)$. Write $M_n(c)$ for the number of hits in colouring $c$ and $f_4(n)$ for the minimum over colourings. For $1\le n<4$ this is zero.

Any equally spaced sample of 43 points inherits a binary word. Sonny's short table gives at least nine hits in that word. Adding nine for every sample would count some hits repeatedly. For example, an interior hit of step one can start at any of 40 offsets in consecutive 43-point windows. A packing assigns weights to windows so that each hit pays at most one unit in total.

Near the ends of the interval many of these possible windows do not fit. The key question is whether one can use the full nine **where just one window fits** without paying again for its hits elsewhere. To do this, first separate the hits into disjoint classes.

## 2. Which hits belong together?

Put $P=2\cdot3\cdot5\cdot7\cdot11\cdot13=30030$. Call a positive integer smooth if all its prime factors divide $P$, and rough if it is coprime to $P$. The number 1 satisfies both definitions. Removing every power of the six primes gives a unique factorization $s=qv$ with $q$ rough and $v$ smooth.

Assign $(a,s)$ to $(q,b)$ where $b=a\bmod q$, $0\le b<q$. The associated chain consists of the points

$$
b,\ b+q,\ b+2q,\ \ldots <n.
$$

In chain coordinates the hit has step $v$. Conversely every hit of **smooth index step** $v$ in this chain has global step $qv$ and exactly this assignment. Different chains can share points. Their assigned hits are disjoint and exhaust all hits.

For instance, in a constant word of length 52 the hit $(0,17,34,51)$ lies in the chains for $q=1$ and $q=17$. In the first it has index step 17, which is excluded. In the second it has index step 1 and counts once. This explains the care needed when using ordinary finite minima.

## 3. Worked example using only Sonny's packing

[Sonny v1.0.1](https://zenodo.org/records/25430834), PAPER.md §§2–4, already groups window steps by their rough part. Its length-43 packing uses weights $p(u)$ on smooth multipliers $u$, with $p(1)=250000/10^7=1/40$. For a fixed internal step $r$, the full multiplicity allowed is $43-3r$. In chain coordinates its contribution on $m$ points can be written as

$$
B_{43}(m)=9\sum_u p(u)(m-42u)_+,\qquad x_+=\max(x,0).
$$

Indeed $m-42u$ counts the possible starts when positive. Summing this expression over the residues for each $q$ recovers the original count, since every global window of step $qu$ starts in exactly one residue. Merely rewriting the sum gains nothing.

**Take $n=731=43\cdot17$ and $q=17$.** Each of the 17 residues has exactly 43 points. For example the first is $0,17,\ldots,714$. Only $u=1$ fits, with exactly one start. The packing credits $9/40$ per residue. The full word forces at least nine hits, and every internal step is at most 14, hence smooth. All nine belong to this residue. Replace $9/40$ by 9. Across these 17 residues the guarantee rises from $153/40$ to $153$, a gain of $5967/40$. This compares real-valued lower estimates on one part of the interval count. It makes no claim that any colouring attains either estimate.

The same replacement works for $43\le m\le81$. Only $u=1$ fits, giving $9(m-42)/40<9$. At 82 the two values agree. The gain per chain is $9(82-m)/40$. The next section explains why this affects the coefficient of $n^2$.

## 4. How many short chains are there?

At fixed rough $q$, a residue reaches length $m$ exactly when $b+(m-1)q<n$. The number reaching that length is

$$
H_m(q)=\min(q,(n-(m-1)q)_+)=(n-(m-1)q)_+-(n-mq)_+.
$$

For fixed positive integer $h$ let $S_h(n)=\sum_{q\ge1,\ (q,P)=1}(n-hq)_+$. Inclusion-exclusion over divisors $e$ of $P$ gives

$$
S_h(n)=\sum_{e\mid P}\mu(e)\left(nJ_e-he\,J_e(J_e+1)/2\right)
=\frac{\rho n^2}{2h}+O_P(n),
\quad J_e=\left\lfloor\frac n{he}\right\rfloor,\quad
\rho=\frac{\varphi(P)}P=\frac{5760}{30030}.
$$

Here $\mu(e)$ is $(-1)$ raised to the number of prime factors of the square-free divisor $e$. The inner sum runs over $q=ej$. Replacing it by the area of its decreasing triangle costs at most $n$ per divisor, and $\sum_{e\mid P}\mu(e)/e=\rho$. Thus for fixed $m\ge2$ the count of chains of exactly $m$ points is

$$
\sum_{q\ \mathrm{rough}}(H_m(q)-H_{m+1}(q))
=\frac{\rho n^2}{(m-1)m(m+1)}+O_P(n).
$$

Each fixed short length therefore contributes on the quadratic scale. Applied to the example, the coefficient increases by

$$
\rho\sum_{m=43}^{81}\frac{9(82-m)}{40(m-1)m(m+1)}
=\frac{216}{950257}.
$$

The first weight determines this **increment** given an admissible packing. The absolute total needs the full base value from Sonny's §4,

$$
C_0=\frac{9\rho}{84}\sum_u\frac{p(u)}u
=\frac{355335756637570207956354422051}
{331384269852818222040000000000000}.
$$

This gives $C_0+216/950257\approx0.001299584006742$. For lengths 35–42 the packing contributes zero. Using Sonny's lower bounds $m-34$ there adds $\rho\sum_{m=35}^{42}(m-34)/[(m-1)m(m+1)]$. The total becomes $C_0+71352/210006797\approx0.001412037509854$. Both are deductions using the same public packing.

## 5. The stronger proposal uses a different packing

There are two changes beyond Sonny's argument. The first is the choice of a bound **inside each starting residue according to its length**, as above. The second is to distinguish individual starting offsets within a window. An offset that can occur only in words with many hits can carry a smaller charge without losing the guarantee for that word. This frees capacity for window weights. The following construction uses local data throughout. The public weights and the preceding two numerical gains are used only for comparison.

### Short chains, fewer than 94 points

The finite premises are

$$
f_4(\ell)\ge\ell-34\quad(35\le\ell\le43),\qquad
f_4(\ell)\ge\ell-37\quad(47\le\ell\le50).
$$

The first range agrees with Sonny's Theorem 2 and is reproduced locally. Put $J=\{35,\ldots,43,47,48,49,50\}$. For a chain of length $m<94$ use $F(m)=\#\{\ell\in J:\ell\le m\}$. To see why, take just the **longest** available prefix. The $j$-th threshold in $J$ guarantees $j$ hits. Every step in such a prefix is at most $\lfloor49/3\rfloor=16$, hence smooth. For example lengths 43–46 give nine, length 47 gives ten and lengths 50–93 give thirteen. Below 35 take zero. The thresholds encode one bound, so no overlapping prefix counts are added. Equality at 50 is unnecessary.

### Long chains, at least 94 points

Use 47 equally spaced points in the chain, with smooth index step $u$. A possible hit inside this window has offset $0\le i<47-3r$ and internal step $1\le r\le15$. Its chain step is $ur$, which is smooth. Let the cost of a 47-bit word be its total hit count. Define

$$
g(i,r)=\min\bigl(\{13\}\cup
\{t:\text{some word of cost }t\text{ has a hit at }(i,r)\}\bigr).
$$

Every word has cost $t\ge10$. On each of its hits $g(i,r)\le t$, so the charge $1/g(i,r)$ is **at least** $1/t$. Thus the total charge in a window is at least one, even for $t\ge13$. A word of cost 10 has ten charges of $1/10$. An offset absent through cost 12 receives only $1/13$. This is where the position information enters.

Let $A(u)$ be the 759 integer numerators in [the local certificate](../results/k12.json), zero off its support, and $w(u)=A(u)/10^7$. Define $D_r=\sum_i 8580/g(i,r)$, where $8580=\operatorname{lcm}(10,11,12,13)$. The finite checks give 20, 46, 80 and 199 offsets with respective capped costs 10, 11, 12 and 13, and the following $D_r$ in order.

    31232 27445 26266 24196 23182 19250 19702 15455
    14406 11440 10686 7610 5610 3540 1560

Multiply each window's charges by $w(u)$. For a given hit starting at chain index $y$ with step $v$, a paying window must have $ur=v$ and start at $y-iu$. For each $r,i$ there is at most one such window. Missing starts at either boundary can only reduce the sum. The entire receipt is therefore **at most**

$$
\frac{\sum_{r\mid v,\ 1\le r\le15}D_r A(v/r)}{8580\cdot10^7}
\le\frac{85\,799\,999\,999}{85\,800\,000\,000}<1.
$$

The last inequality uses all 2,616 distinct products of supported $u$ with allowed $r$. Other loads vanish. Summing first by windows gives at least their total weight, and summing by hits gives at most the number of assigned hits. This proves the long-chain guarantee

$$
B(m)=\sum_u w(u)(m-46u)_+.
$$

**Why switch at 94?** With $A(1)=2747182$ and $A(2)=333106$ only these two terms can contribute near the switch. At 93, $B(93)=(47A(1)+A(2))/10^7=12.945066<13$. At 94, $B(94)=(48A(1)+2A(2))/10^7=13.2530948>13$. The function is nondecreasing. Validity requires only that the selected estimate holds on each side.

## 6. From a finite check to all interval lengths

Write $R(t)=1/[t(t-1)]$. At fixed $q$ each threshold $\ell$ contributes on $H_\ell(q)-H_{94}(q)$ short chains. For long chains put $h=46u$. When $h<94$, write $m-h=(94-h)+(m-94)$ for $m\ge94$. The number of retained starts summed over residues is

$$
(94-h)H_{94}(q)+(n-94q)_+.
$$

The last term counts all points past the first 94 in each residue. For $h\ge94$ every window that fits already lies in a long chain, giving $(n-hq)_+$. Using the sums in §4 gives the coefficient

$$
C=\frac{\rho}{2}\left[
\sum_{\ell\in J}\bigl(R(\ell)-R(94)\bigr)+
\sum_u w(u)G(46u)\right],\qquad
G(h)=
\begin{cases}
(94-h)R(94)+1/94 & h<94,\\
1/h & h\ge94.
\end{cases}
$$

There are only finitely many thresholds and supported weights, all fixed independently of $n$ and the colouring. The aggregate error is bounded by an absolute constant times $n$. Thus the argument yields $M_n(c)\ge Cn^2-O(n)$ uniformly, including incomplete residues. Minimize over $c$, divide by $n^2$ and take the lower limit. [Exact rational evaluation](REPRODUCIBILITY.md) gives the proposed partial result

$$
\liminf_{n\to\infty}\frac{f_4(n)}{n^2}\ge
\frac{11434918717625005790575088299334707553}
     {6958087159889679035785683120000000000000}
>\frac1{609}.
$$

This leaves open the optimal coefficient, the existence of a limit and the general question. It assumes no periodicity or other restriction on colourings.

## 7. Why the finite evidence can support the premises

The [middle-interval program](../src/cell_replay.cpp) starts with 16 positions. Fixing the first to zero removes exactly the colour complement, preserving all hits. Multiplication by the odd number 11939 permutes the $2^{15}$ choices of the other bits. The initial scan counts all hits. Extend right, then left, alternating and trying both colours. Each possible word at every observed length has exactly one such path up to complement before pruning.

With $N$ positions **before** extension, every new hit has the new point as an endpoint and three old neighbours at distances $d,2d,3d$ toward the interior, $3d\le N$. Testing those triples counts each new hit once. Old hits persist, so discarding only costs strictly above the cutoff preserves every relevant word. Observe each length before requiring further extension. At cutoff 8 every violation for 35–43 would survive. At cutoff 12 every violation for 47–50 and every hit needed below the cap at 47 would survive. With target at most 50 all bits fit in 64 bits, at most 16 triples are needed per extension and the tree has fewer than $2^{50}$ nodes.

The searches report no violations. At 47 the 4, 20 and 162 complement classes at costs 10, 11 and 12 supply the 186 words needed to reconstruct the charges. A missing class could incorrectly lower a charge. This is why a saved witness list is insufficient. The [reproduction guide](REPRODUCIBILITY.md) also explains the separate enumeration by changes of colour. These are executable checks with coverage arguments. No proof assistant certification or independent human review is claimed.
