# Zero-weight cycles from maximum cardinality search

**PythonProgrammer77 with Codex.** This note is a consequence of the accompanying proofs on [Diwan's Question 2](https://arxiv.org/abs/2407.01198). It describes a single search criterion and its implications for graphs with low-degree vertices and for sparse planar graphs.

## A sufficient condition

A maximum cardinality search (MCS) chooses an unvisited vertex with the most visited neighbors, with arbitrary tie breaking. The number of visited neighbors at the time of choice is called the visited degree. Let $A$ be an abelian group of order $k\ge 2$ and set
$$
d=\begin{cases}
k+1 & 2\le k\le 6,\\
9 & k=7,\\
2k-3 & k\ge 8.
\end{cases}
$$

**Theorem.** Suppose a finite simple graph $G$ contains a subdivision of a graph $H$ admitting an MCS order in which some vertex has visited degree at least $d$. Every assignment of weights in $A$ to the vertices and edges of $G$ has a simple cycle whose weight is zero.

**Proof.** On the copy of $H$ keep the weights on its branch vertices. Assign to each edge of $H$ the sum of all edge weights and all internal vertex weights on its representing path. Every cycle in $H$ lifts to a simple cycle of the same weight in $G$ since the paths have disjoint interiors that miss the branch vertices.

Take the induced subgraph $J$ of $H$ on the MCS prefix ending at the indicated vertex $u$. This prefix is still an MCS ordering on $J$, as the visited sets and the counts of all remaining candidates in the prefix stay the same. Build $J$ in reverse order, writing $U$ for the built set, and put
$$b(x)=d-|N_J(x)\setminus U|\qquad(x\in U).$$
Three facts contain all the graph hypotheses used in the companion inductions.

1. Initially $U=\{u\}$, so $b(u)\le0$.
2. On adding $v$, for every old $x$ we have
$$ b'(x)=b(x)+{\bf1}_{x\sim v},\qquad b'(v)\le b'(x). $$
Indeed $x$ was eligible when $v$ was chosen in the forward order.
3. At the end $b(x)=d$ for every vertex.

In particular the first built vertex has a neighbor to start the edge record. After that, all the moves use just the adjacencies to the tracked terminals, the weights and the inequality in item 2. Item 3 gives the final contradiction. Thus the order-three induction in **proof.md**, the certificate inductions in **extension.md**, **six.md** and **seven.md** and the combined symbolic inductions in **evenbound.md** and **twoholes.md** apply verbatim for their respective values of $d$. For orders at least three the theorem includes the same computer checks as those papers.

For completeness, here is the order-two argument. Start with the first edge as above. Its endpoints have $b\le1$. Keep a simple path between two terminals with these bounds. Ignore a new vertex touching neither terminal, and if it touches just one, extend the path to it, replacing that terminal. The untouched terminal supplies the bound by item 2. Eventually a new vertex meets both ends, by item 3. This gives a cycle with three distinguished terminals of bounds at most two. If its weight is nonzero, some pair has two paths of different weights on the cycle. Indeed for any two terminals $x,y$, the sum of the weights of the two arcs, endpoints included, is the cycle weight plus $w(x)+w(y)$. Some two of the three vertex weights are equal. Keep this pair with both paths. As before, a single touch extends both paths and preserves their distinct weights and the bound two. A double touch must occur by item 3 and closes one of the two paths to a zero cycle. This proves the theorem.

The criterion includes minimum degree at least $d$, by considering the last vertex. For cyclic groups of orders two through six the threshold is sharp even for complete graphs. In $K_{k+1}$ give $k-1$ vertices weight one and everything else weight zero. Every cycle uses between one and $k-1$ marked vertices, and the last vertex has visited degree $k$.

## Allowing exceptions to a degree bound

Suppose $S$ is a nonempty proper vertex set inducing a connected graph, every vertex outside $S$ has at most one neighbor in $S$, and every vertex outside $S$ has degree at least $d$. The theorem applies with no lower degree condition on $S$. In fact we can visit all of $S$ first. Start there. Until $S$ is exhausted at least one of its remaining vertices has a visited neighbor, whereas each outside vertex has at most one. Thus some maximizing choice is in $S$. The last vertex of the whole order is then outside $S$.

For instance, all exceptions can lie in a proper ball of radius $r$ when the girth is at least $2r+3$. Two neighbors of an outside vertex in that ball would be connected in the ball by a path of length at most $2r$, giving a cycle of length at most $2r+2$.

## A sparse planar consequence

For any $k$ and prescribed girth $g$ there is a planar bipartite graph of degeneracy two in which **every** vertex and edge weighting in **any** abelian group of order $k$ has a zero cycle.

Here are details using the layered planar construction of [H. L. Bodlaender and A. M. C. A. Koster, *On the maximum cardinality search lower bound for treewidth*](https://doi.org/10.1016/j.dam.2007.02.004), [technical report, Theorem 4](https://ics-archive.science.uu.nl/research/techreps/repo/CS-2004/2004-053.pdf#page=5). We can omit the top singleton layer. Place paths of lengths in vertices
$$ n_i=2(d-1)!/i!\qquad(0\le i\le d-1) $$
in successive horizontal rows. Each vertex of row $i\ge 1$ is joined downwards to its own block of $i$ consecutive vertices of row $i-1$. The blocks partition that row in the same order as their parents, so these edges can be drawn without crossings. Visit the rows from zero upwards, each from left to right. At the start of row $i$ every vertex there has $i$ visited neighbors and higher rows have none. After the first vertex the next choice has $i+1$ visited neighbors, and no remaining vertex has more, including those in row $i+1$. The last row has two vertices, the second with visited degree $d$.

Replace every edge by a path of the same even length $\ell\ge\max(2,g/3)$. This preserves planarity, makes every cycle even and gives girth at least $g$. Every subgraph with an edge has a vertex of degree at most two since each edge meets a subdivision vertex. A cycle gives the matching lower bound on degeneracy. Apply the theorem with the graph of rows as $H$.
