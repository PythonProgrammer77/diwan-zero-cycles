# Two ways to reduce the coefficient group for weighted cycles

**PythonProgrammer77 with Codex.** Companion to the certificate notes for orders three through seven. Throughout, $G$ is a nonempty finite simple graph, $A$ a finite abelian group of order $k$, $w$ its vertex labels and $e$ its edge labels in $A$. Write $\sigma(C)$ for the sum of all vertex and edge labels of a simple cycle $C$. We study the finite abelian variant of [A. A. Diwan, *Cycles of weight divisible by $k$*, Question 2](https://arxiv.org/abs/2407.01198). His Theorem 2 gives the minimum degree bound $2k-1$ for $k\ge2$. The proposed bound is $k+1$.

## 1. Descent through elementary abelian quotients

**Theorem 1.** Let $B\le A$ contain $2A$, let $r=[A:B]$ and suppose all vertex labels belong to one coset of $B$. If degree at least $D$ forces a zero cycle for arbitrary $B$ labels, then degree at least
$$r(D-1)+1$$
forces a zero cycle here.

**Proof.** For $a\in A$ and a function $t:V\to A$, the replacement
$$
w'(x)=w(x)-a-2t(x),\qquad
e'(xy)=e(xy)+a+t(x)+t(y)
$$
preserves every cycle sum by cancellation at the vertices. Write $\pi:A\to Q=A/B$ for the quotient and choose $a$ to represent the common coset. Maximize the number of edges satisfying
$$
\pi(e(xy)+a)=b(x)+b(y)
$$
over $b:V\to Q$. Keep these edges in a spanning subgraph $H$. At each vertex, changing its color while fixing all others makes each incident edge count for exactly one of the $r$ colors. Consequently
$$
\deg_H(x)\ge\left\lceil \deg_G(x)/r\right\rceil\ge D.
$$
Lift $b$ pointwise to $t$. The new vertex labels are in $B$. The new labels of the edges of $H$ are also in $B$ since $2Q=0$. A zero cycle in $H$ has the same sum in the original graph. $\square$

Take
$$
B=2A+\langle w(x)-w(y):x,y\in V\rangle,\qquad h=|B|.
$$
This is the smallest subgroup to which the theorem applies. For $h=1$, take $D=2$ by the elementary forest bound. For $h=2$ take $D=h+1$ by Diwan's Theorem 2. For $3\le h\le 6$ take $D=h+1$ by the companion proofs in **proof.md**, **extension.md** and **six.md**. Both groups of order four are covered and all abelian groups of orders three, five and six are cyclic. Thus we get the following.

**Corollary 2.** Minimum degree $k+1$ suffices whenever $h\le6$. This includes unrestricted vertex labels for $2\le|A|\le6$, constant vertex labels for elementary abelian 2-groups of arbitrary order, and labels constant in the binary component for
$$A=(\mathbb Z/2)^m\times\mathbb Z/p,\qquad p\in\{3,5\}.$$
It also includes $A=\mathbb Z/4\times(\mathbb Z/2)^m$ when all vertex differences are doubles, and $A=(\mathbb Z/2)^m$ when the vertex labels lie in an affine plane over the binary field or one of its affine subspaces. For $h\ge7$ we obtain $2k-2r+1$ by Diwan's theorem. The general bound in the companion note **evenbound.md** improves this to $2k-3r+1$. The path theorem in **twoholes.md** then improves it to $2k-4r+1$. For $h=7$ the bound in **seven.md** gives $8r+1$.

**Reduction of the general problem.** Consider a counterexample of least group order. A quotient of order two cannot be constant on the vertex labels. Otherwise Theorem 1 applied to the kernel gives the desired cycle by minimality, using the forest observation for the trivial kernel. In addition we may choose one representative per coset of $2A$ used by the vertex labels. Choose each $t(x)$ to replace $w(x)$ by its representative, then subtract one of the representatives from all vertices, compensating on the edges. These operations preserve variation in every binary quotient. The resulting labels include zero, and any two that differ by a double are equal. When $k$ is odd, multiplication by two is bijective, so this leaves just edge labels.

The Lean file **reduction.lean** proves this reduction by strong induction, with a binary quotient in each descent. Its four hypotheses concern orders two and three, orders four through six, the case of only edge labels for larger groups without a binary quotient, and the normalized varying-label case for larger groups. The file does not certify the companion computation.

## 2. When the cycle sums lie in a subgroup

One might instead know that all $\sigma(C)$ lie in a given subgroup $B$ of $A$, with no restrictions on $2A$ or the vertex labels. One can then work in $B$ on the *whole* graph. No retraction of $A$ onto $B$ is needed.

**Proposition 3.** There exist vertex and edge labels in $B$ giving exactly the same sum on each cycle.

This follows from the theory of balanced labelings. In fact, [Cherniavsky, Goldstein and Levit, Theorem 6.3](https://arxiv.org/abs/1301.4206) gives the number of labelings with all sums zero over any finite coefficient group $K$ as $|K|^d$ for an exponent $d$ depending only on the graph. Their closed trails decompose at repeated vertices, so testing simple cycles suffices with multiplicities counted along the trail. The balanced labelings over $A$ map to balanced labelings over $A/B$ with kernel the balanced ones over $B$. By the count the image has size $|A/B|^d$, giving surjectivity. Subtract a balanced lift of the original labels modulo $B$.

Here is also a direct integral argument. The edge lattice used below is closely related to the series class and parity description in [Averkov, Chavez, De Loera and Gillespie, *The lattice of cycles of an undirected graph*](https://arxiv.org/abs/2002.01001). Including vertex coordinates absorbs the parity restriction.

For each cycle use its zero-one incidence vector in $\mathbb Z^{V\sqcup E}$, including vertices. Let $L$ be the lattice generated by these vectors. Group the nonbridge edges into series classes, two edges being together exactly when they occur on the same collection of cycles. Then $L$ consists of exactly the integral vectors $(u,z)$ satisfying
$$
z_e=0\ \text{on bridges},\qquad
z_e=z_f\ \text{within each class},\qquad
2u_x=\sum_{e\ni x} z_e.
$$

Necessity is immediate. For sufficiency the edges with odd coordinate have even degrees by the last equation. Decompose them into edge-disjoint cycles and subtract the corresponding vectors. It remains to produce in the edge projection twice the indicator of each class. The vertex coordinates are forced by the equations.

Fix $e=xy$ in a class $S$. In $G-e$ the edges on every $x$ to $y$ path are exactly $S\setminus\{e\}$. Indeed an unavoidable edge $f$ belongs to every cycle containing $e$. If there were a cycle through $f$ missing $e$, its symmetric difference with a cycle through $e$ would decompose into cycles, one through $e$ missing $f$, a contradiction. The converse follows by adjoining $e$ to a simple path.

Give the unavoidable edges capacity two and all other edges capacity one. Every $x,y$ cut in $G-e$ has capacity at least two, so integral max flow gives two simple paths sharing precisely the unavoidable edges. They may be identical. Adjoin $e$ to each path, obtaining cycles $C_1,C_2$. Their common edge set is $S$. Subtract the cycles in an edge-disjoint decomposition of their symmetric difference from the sum of their incidence vectors. The edge projection is twice the indicator of $S$, as required.

The equations exhibit $L$ as a saturated subgroup, hence a direct summand of the free abelian group on the vertices and edges. Evaluation on the original labels restricts to a homomorphism $L\to B$. Extend by zero on a complementary summand and evaluate on coordinate vectors to obtain the claimed labels. This proof also gives $|A|^s$ possible lists of cycle sums, where $s$ is the number of nonbridge series classes, since $L$ has rank $s$ and every map $L\to A$ extends. $\square$

**Corollary 4.** In any counterexample with $\delta(G)\ge k+1$, the cycle sums generate the entire group. Indeed, a proper subgroup has order at most $k/2$, so after Proposition 3 Diwan's bound already suffices, with the forest argument for order one. The same generation conclusion holds inside any subgraph of minimum degree at least $\max(2,2h_0-1)$ where $h_0$ is the largest order of a proper subgroup of $A$.

These arguments leave unrestricted labels in general unresolved.
