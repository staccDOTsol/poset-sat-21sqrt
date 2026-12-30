# Improved Upper Bound for `sat*(n, N^+)`: `21 sqrt(n - 3) + 8`

Date: 2026-12-29
Handle: `@staccoverflow`
Base paper: Maria-Romina Ivan and Sean Jaffe, *The bounded-linear dichotomy in poset saturation is false*, arXiv:2612.44961v1 (Dec 28, 2026), which proved:
- Theorem 1 (`special k`): for `n = k^2 + 3`, `k >= 3`, `2 sqrt(n) <= sat*(n, N^+) <= 6 sqrt(n - 3) + 8`.
- Theorem 2 (`main`): for all `n >= 12`, `2 sqrt(n) <= sat*(n, N^+) <= 300 sqrt(n - 3) + 8`.

## Main Theorem

For every integer $n \ge 12$, put $k = \lfloor\sqrt{n-3}\rfloor \ge 3$ and $r=n-(k^2+3)$. Then $0\le r\le 2k$. We construct an induced $\mathcal N^+$-saturated family $F$ on $[n]$ with

$$
|F| = 6k+8+6r+\sum_{p=0}^2 b_{2,p} \le 21k+8,
$$

where $b_{2,p}$ counts the blocks of partition $p$ containing two extras. For **odd** $k$ this specializes to $6k+8+6r$ if $r\le k$ and $3k+9r+8$ if $k<r\le 2k$. In the first range the bound improves to $12k+8$.

Combining the construction with the lower bound of Ivan and Jaffe gives

$$
2\sqrt{n} \le \operatorname{sat}^*(n,\mathcal N^+) \le 21\sqrt{n-3}+8.
$$

## Explicit Construction

Write $M=k^2+r$ and $[n]=[M]\cup W$ with $W=\{w_0,w_1,w_2\}$. Place the first $k^2$ elements in a $k\times k$ grid, one base element per cell. Index rows and columns from $0$ to $k-1$. Put the extra element with index $t$, for $0\le t<r$, in

- cell $(t,t)$ if $t<k$,
- cell $(s,(s+1)\bmod k)$ if $t\ge k$, with $s=t-k$.

These cells are distinct. Partition $[M]$ into whole cells grouped by column ($P_0$), row ($P_1$), or cyclic diagonal $i+j\bmod k$ ($P_2$). Any two blocks of different partitions intersect in exactly one cell, since fixing a row or column and a diagonal uniquely determines the other coordinate modulo $k$.

Each row and column gets at most one extra from each placement rule. The diagonal indices of the two rules are $2t$ and $2s+1$ modulo $k$. For odd $k$, each rule hits each diagonal at most once. For even $k$, the two rules hit disjoint parities, and each residue occurs at most twice in its rule. Thus each block $A$ has an extra set $E(A)$ of size at most two.

Fix $p$ and write $a=w_p$, $b=w_{p+1}$, with special indices taken modulo three. Form $F_p$ from the following sets, writing $A^c=[M]\setminus A$.

- Include $Q_p=\{a,b\}$ and $G_p=[M]\cup\{a\}$.
- For each $A\in P_p$, include the **lower chain** $(A\setminus S)\cup\{a\}$ for all initial segments $S$ of $E(A)$ in increasing index order, including the empty and full segments. Denote its largest member by $L_A=A\cup\{a\}$.
- For each $A\in P_p$, include **all upper sets** $H_A(T)=A^c\cup T\cup\{a,b\}$ for $T\subseteq E(A)$. Write $H_A=H_A(\varnothing)$.

The partition of a block determines its special elements throughout. For two extras $e_1,e_2$ in index order, the five additions beyond $L_A,H_A$ drop $\{e_1\}$ or $\{e_1,e_2\}$ on the lower side and add $\{e_1\}$, $\{e_2\}$ or $\{e_1,e_2\}$ on the upper side. Finally put $F=\{\varnothing,[n]\}\cup F_0\cup F_1\cup F_2$.

### Size

Within $F_p$, the special elements distinguish the lower chain members and $G_p$ from the upper sets and $Q_p$. The base elements identify the block and distinguish $G_p,Q_p$ from the block sets. Choices within a block differ on extras. Different partitions use different singletons and different pairs of special elements. Thus all the listed sets are distinct.

In partition $p$, let $b_{j,p}$ count blocks with $j$ extras. We have $b_{1,p}+2b_{2,p}=r$. One extra adds two sets and two extras add five, so

$$
|F|=2+3(2k+2)+\sum_{p=0}^2(2b_{1,p}+5b_{2,p})
=6k+8+6r+\sum_{p=0}^2 b_{2,p}\le 21k+8
$$

by $r\le 2k$ and $b_{2,p}\le k$. For odd $k$ the first $k$ placements put one extra in each block of each partition, so $b_{2,p}=\max(0,r-k)$. For $k=4$ and $r=0,\ldots,8$, the sizes are $32,38,44,51,58,66,74,83,92$. In particular at $r=4$ two diagonals already have two extras.

## General proof

We write an induced copy as $(m_1,m_2,m_3\,;\,u,v)$. Its only strict inclusions are $m_1,m_2,m_3\subsetneq u$ and $m_3\subsetneq v$. Thus the three minima are pairwise incomparable, the maxima are incomparable, and neither $m_1$ nor $m_2$ lies below $v$.

### 1. Cross-partition incomparability

For $p\ne q$, inclusion from $F_p$ into $F_q$ would require a singleton of special elements on the left and a pair on the right. A set on the left contains a base element in every block of $P_q$, by the one-cell intersection property. A set on the right misses all the base elements of at least one block of $P_q$. This rules out inclusion.

### 2. Freeness

Neither $\varnothing$ nor $[n]$ can occur in a copy, since each point needs an incomparable partner. The comparabilities connect all five points, so a copy would lie in one $F_p$.

Only $G_p$ and the upper sets can serve as $u$. Indeed, $Q_p$ has no predecessors in $F_p$, and the predecessors of a lower chain member form a chain. Also $v$ cannot be $Q_p$, since $m_3$ lies below it. If $v$ were in the lower chain of $B$, then $m_3$ would be in that same chain. Both $G_p$ and every upper set containing $m_3$ contain the entire chain of $B$, forcing $v\subseteq u$.

For a block $A$, the strict predecessors of $H_A(T)$ in $F_p$ are exactly $Q_p$, the lower chains of blocks other than $A$, and the $H_A(S)$ with $S\subsetneq T$. This follows by comparing base elements first and then extras. The predecessors of $G_p$ are precisely all the lower chains.

- If $u=G_p$ and $v=H_B(T)$, only the lower chain of $B$ lies below $u$ but outside $v$. It cannot supply the incomparable pair $m_1,m_2$.
- If both maxima are upper sets of the same block, incomparability requires two distinct singleton choices of extras. Their strict predecessors coincide.
- Suppose $u=H_A(T)$ and $v$ is either $G_p$ or an upper set of another block $B$. Every common predecessor $m_3$ is $Q_p$ or a lower chain member from a block other than $A$. Hence **every** upper predecessor $H_A(S)$ of $u$ contains $m_3$, excluding it from the pair $m_1,m_2$. If $v=G_p$, only $Q_p$ remains outside $v$. If $v$ is an upper set of $B$, only the lower chain of $B$ remains outside $v$.

This exhausts the possible maxima and proves freeness.

### 3. Saturation

Fix $X\subseteq[n]$ outside $F$, and put $Y=X\cap[M]$. Call a block full if it is contained in $Y$ and incomplete otherwise. We give witnesses using the cyclic order of the partitions. For a single special element use its index as $0$, and for two use the index of the first in cyclic order as $0$. Call the resulting partitions columns, rows and diagonals, respectively. This relabeling only uses the one-cell intersection property and the per-block rules.

**Case 1. No special elements.** Since $X$ is nonempty, at most one column contains it. Choose distinct columns $B,C$ that do not contain it. Then $(L_B,L_C,X\,;\,G_0,G_1)$ works, since $w_0$ is absent from both $X$ and $G_1$.

**Case 2. One special element, $X=Y\cup\{w_0\}$.**

- **2a.** If $Y=\varnothing$, choose three distinct diagonals $D_1,D_2,D_3$. Use $(L_{D_2},L_{D_3},X\,;\,H_{D_1},G_0)$. The two diagonal sets contain $w_2$, and $G_0$ contains the base elements of $D_1$ omitted by $H_{D_1}$.
- **2b.** Suppose $\varnothing\ne Y\subseteq A$ for a column $A$, and $Y$ misses a cell of $A$. Let $D$ be the diagonal through that cell. Then $Y\subseteq D^c$. Choose distinct columns $B,C\ne A$. Use $(L_B,L_C,X\,;\,G_0,H_D)$. Each of $B,C$ has a base element in $D$, while $H_D$ contains $w_2$.
- **2c.** Suppose $Y\subseteq A$ meets every cell of $A$. If it misses a base element, it contains the extra $e$ of that cell. Let $D$ be the diagonal through this cell and choose $B,C$ as in 2b. Use $(L_B,L_C,X\,;\,G_0,H_D(\{e\}))$. The only cell shared by $D,A$ contributes just $e$ to $Y$, and $H_D(\{e\})$ still omits all the bases of $D$. If $Y$ contains every base of $A$, then $X\notin F$ forces two extras $e_1,e_2$ in index order and $Y=A\setminus\{e_2\}$. For any other column $B$ use $(X,(A\setminus\{e_1\})\cup\{w_0\},L_B\,;\,G_0,H_A)$. The first two minima differ in opposite directions on the two extras, and both contain bases of $A$ omitted by $H_A$.
- **2d.** Suppose $Y$ meets at least two columns. If no column is contained in $Y$, choose a column $A$ meeting $Y$ and any other column $B$. Use $(X,L_A,L_B\,;\,G_0,H_A)$. Neither column lies in $Y$, and $Y$ lies in neither column. Both $X$ and $L_A$ meet $A$. Otherwise choose a column $B\subseteq Y$. Since $X\ne G_0$, some column is incomplete. Choose a column $A\ne B$ meeting $Y$ and an incomplete column $C$ distinct from both. This is possible by taking $A$ to be a second full column if one exists, and otherwise using $k\ge3$. Use $(Q_0,L_C,L_B\,;\,H_A,X)$. The set $X$ misses $w_1$ and some element of $C$, while it meets $A$.

**Case 3. At least two special elements.**

If $X$ contains $W$, some column $B$ is incomplete in $Y$ since $X\ne[n]$. Choose any other column $A$. Use $(Q_2,Q_1,Q_0\,;\,X,H_A)$. Only $Q_0$ lies below $H_A$ among these three pairs. The maxima differ on $w_2$ and an element of $B\setminus Y$.

It remains to treat $X=Y\cup\{w_0,w_1\}$.

- If $Y=[M]$, choose distinct columns $B,C$ and distinct rows $R,S$. Use $(L_B,L_C,L_R\,;\,X,H_S)$. The column sets contain $w_0$, the row set contains $w_1$, and $H_S$ contains $w_2$ but omits $w_0$.
- If at least two columns are incomplete, choose an $A$ meeting $Y$ and two distinct incomplete columns $B,C$ different from $A$. Take $A$ full if possible. Otherwise every column is incomplete and $Y\ne\varnothing$ because $X\ne Q_0$. Use $(L_B,L_C,Q_0\,;\,H_A,X)$. Both $B,C$ have elements outside $Y$, and $X$ meets $A$.
- Suppose exactly one column $A$ is incomplete. At least one base element of $A$ lies in $Y$, since otherwise $X=H_A(Y\cap E(A))\in F$. If two distinct rows $R,S$ are full, use $(Q_0,L_S,L_R\,;\,X,H_S)$. The second maximum contains $w_2$ but omits $w_0$ and all of $S$. Otherwise choose a row $R$ containing all its bases in $Y$. Use the unique full row if it exists, or the row of a retained base of $A$ if every row is incomplete. All columns other than $A$ are full, so this choice works. Pick distinct other rows $S,T$, both incomplete. Then $Z=(R\setminus E(R))\cup\{w_1\}$ is in the lower chain of $R$ and is contained in $X$. Use $(L_S,L_T,Z\,;\,G_1,X)$. The three grid parts are nonempty and disjoint, $X$ lacks an element of each of $S,T$, and $G_1$ lacks $w_0$.

Thus every outside set creates an induced copy. Together with freeness and $k\le\sqrt{n-3}$ this proves the upper bound.

## Exhaustive C++17 verification for $k=3$

The earlier verifier stopped the saturation search when the family reached 71 members. That run established only freeness at $r=6$. The following counts come from the corrected search.

| $r$ | $n$ | Family size | Outside sets checked | Free | Unsaturated |
|---:|---:|---:|---:|:---:|---:|
| 0 | 12 | 26 | 4,070 | yes | 0 |
| 1 | 13 | 32 | 8,160 | yes | 0 |
| 2 | 14 | 38 | 16,346 | yes | 0 |
| 3 | 15 | 44 | 32,724 | yes | 0 |
| 4 | 16 | 53 | 65,483 | yes | 0 |
| 5 | 17 | 62 | 131,010 | yes | 0 |
| 6 | 18 | 71 | **262,073** | yes | 0 |

All companions use `family.hpp`. Base elements occupy bits $0,\ldots,k^2-1$ in row-major order, followed by the extras in placement order and then the three special elements. The builder rejects repeated sets. At $r=6$ each of nine blocks gets two extras, hence $26+9\cdot5=71$ members. The contract compares all 71 sorted masks with the original construction.

`verify_18sqrt.cpp` checks freeness first. For each ordered pair of incomparable maxima $u,v$, it looks for a common strict predecessor $c$ and an incomparable pair below $u$ whose members are each incomparable to both $v$ and $c$. This is exactly the induced condition. The 72 positions in each relation bitset fit the family and one trial set. Each trial changes only the relations to that set. Since the base is free, the new point must be $u$, $v$ or one of the three minima below $u$. These roles exhaust the search.

For each $r$, the loop visits every integer mask $0\le x<2^n$ once, excludes just the members, and counts each outside mask after its witness search. The required count is $2^n-|F|$. For $r=4,5,6$, `test_unsat.cpp` repeats the enumeration with a separate search. It assigns the outside set to each possible role in turn and checks both directions of every strict comparison as the other four points are assigned. Neither search adds sets permanently.

For $k=4$, `verify_k4.cpp` checks freeness at all nine values of $r$. Saturation evidence is limited to 200 seeded outside trials per family and the boundary patterns for blocks with extras. On each doubled cell the part meeting the cell may contain just the base, just the extra or both. The two boundaries use that part and its grid complement. Among these patterns, 244 lower and 210 upper candidates lie outside their families. All passed.
