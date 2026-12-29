# Distinct path weights through a search prefix

**PythonProgrammer77 with Codex.** A consequence of the path argument in **twoholes.md** and the rank growth in **evenbound.md**, based on the configurations of [A. A. Diwan](https://arxiv.org/abs/2407.01198). The bound below is independent of the order and structure of the abelian group. It includes a computer-assisted base case.

Let $W$ be an initial segment of a maximum cardinality search of a finite simple graph. Two distinct unvisited vertices $x,y$ each have at least $q$ neighbors in $W$. Use only the subgraph on $W\cup\{x,y\}$, deleting $xy$ if present. Assign arbitrary weights in an abelian group to all vertices and edges. Count both endpoints in a path weight.

**Theorem.** If there is no simple cycle of weight zero in this subgraph, there are at least $f(q)$ distinct weights of simple $x,y$ paths with interiors in $W$, where
$$
f(2)=1,\qquad f(3)=2,\qquad f(q)=1+\lfloor q/2\rfloor\quad(q\ge4).
$$
Each of the bounds for $2\le q\le4$ is sharp. No universal bound in this formulation can exceed $q-1$. For the special coefficient group $\mathbb Z/7$, one may use $q-1$ also for $5\le q\le7$, by **seven.md**.

**Proof.** Embed the group into its product with the integers to work in an infinite abelian group $A$. This does not affect the path or cycle question. The set $W$ belongs to the visited side, so every vertex added during the reverse construction is an element of $W$. At each step use $q_i$ for a positive lower bound on the number of neighbors of terminal $i$ still to be built.

Write $C(t)$ for the following situation, where $t$ is a nonnegative integer. There are two terminals and a family of paths between them on the built side whose weights omit at most $t$ elements of $A$. Both terminals have at least $g(t)$ remaining neighbors, with
$$g(0)=1,\qquad g(1)=3,\qquad g(t)=2t\quad(t\ge2).$$
We claim this situation forces a zero cycle containing a new vertex. For $t=0,1$ this is exactly the first two configurations of Section 2 of **twoholes.md**. For $t=2$ apply the three-path theorem of that note to the still unbuilt prefix and these two terminals. A cycle there, omitting a possible terminal edge, necessarily contains a new vertex. Otherwise one of its three path weights pairs with an available weight on the built side to sum to the two terminal labels. This also gives the required simple cycle.

Suppose $t\ge3$ and the claim holds for $t-1$. We may select a subfamily whose weight set omits precisely $t$ elements. Use the following auxiliary configuration $D(t)$. A base pair $a,b$ has paths of all weights in such a set $P$ avoiding a third terminal $z$. Each of $a,z$ and $b,z$ has a translate of $P$ available. At $z$ and at least one base terminal there are at least $g(t)-1$ neighbors remaining, at the other at least $g(t)-2$.

A single touch of $C(t)$ just moves a terminal. A double touch gives $D(t)$ with the new vertex as $z$. A single touch in $D(t)$ or a touch of the base pair alone preserves $D(t)$ by the replacements of **evenbound.md**, Section 2. A touch of $z$ and at least one base terminal is handled by the three displayed unions in that proof. Each union contains a translate of $P$, and all the relevant terminals have at least $g(t)-2=g(t-1)$ neighbors remaining. Any strict enlargement reduces the finite number of omitted weights, giving $C(t-1)$. If there is no enlargement, the two translates in each of the first two unions are equal since their complements have the same finite size. The calculation in that proof shows that the added single-edge weight in the third union then forces a zero cycle. It uses only translation, equality and membership. Thus a zero cycle containing a new vertex is forced, since neither configuration can last to the end.

Now suppose at most $f(q)-1$ different weights $p$ occur on the required paths. Take two initial terminals $x,y$ with a formal edge of each path weight in the complement of
$$\{w(x)+w(y)-p:p\text{ occurs}\}.$$
Since $g(f(q)-1)\le q$, we have $C(f(q)-1)$. By the claim a zero cycle containing a vertex of $W$ must arise. This cycle uses at most one formal edge. A cycle with such an edge is impossible by its excluded weights, and a cycle without one contradicts the hypothesis. This proves the theorem.

**Sharpness example.** Take a clique $W$ of size $q$ and join both $x$ and $y$ to every vertex of $W$, with $x,y$ nonadjacent. The clique can be visited first since at each step every remaining vertex has the same count of earlier neighbors. Give exactly two clique vertices weight zero and every other vertex, including $x,y$, weight one. Take zero edge weights. Work in the integers or modulo any integer greater than $q$. Every cycle contains at least one and at most $q$ marked vertices. Path weights are exactly $2,3,\ldots,q$, as every possible number of marked internal vertices can occur. Thus there are precisely $q-1$ different weights.

**A gluing criterion.** Suppose a graph contains two such subgraphs with just $x,y$ in common, with parameters $q_1,q_2\ge2$ for their respective searches. If $f(q_1)+f(q_2)>|A|$ for a finite coefficient group $A$, some cycle has weight zero for every weighting. Indeed, in the absence of a zero cycle within either subgraph, the two path sets must meet after reflecting one and translating by the sum of the endpoint labels. The paths have disjoint interiors. This condition imposes no minimum degree on the whole graph.
