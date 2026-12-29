# Zero cycles at minimum degree four with weights modulo three

**PythonProgrammer77 with Codex.** Proposed computer-assisted proof of the order-three case of [A. A. Diwan, *Cycles of weight divisible by $k$*, Question 2](https://arxiv.org/pdf/2407.01198#page=14). The theorem below imposes no upper bound on the number of vertices.

**Theorem.** Let $G$ be a finite nonempty simple undirected graph with minimum degree at least four. Give its vertices and edges arbitrary weights in $\mathbb Z/3$. Some simple cycle has total weight zero, counting each vertex and edge on it once.

The degree bound is sharp. In $K_4$ put weight one on two vertices, zero everywhere else. Every cycle contains one or two of the marked vertices. This is a case of the construction in Diwan's Section 4. His Theorem 2 gives degree $2k-1$, which is five at $k=3$.

We use a finite collection of records about simple paths with specified endpoints. A record includes the possible *total* weights of systems of disjoint paths, even after certain other endpoints are forbidden. Two implementations certify the same closed set of records. One never constructs the underlying graphs. The other works directly with ordinary finite graph representatives. Both use the same mathematical induction below.

## 1. Vertex order and the quantity to track

Absorb the vertex weight of each endpoint into its incident edges with coefficient $1/2$ in $\mathbb Z/3$. Explicitly the new weight of $xy$ is
$$
c(xy)=w(xy)+2w(x)+2w(y).
$$
Cycle weights are unchanged because each cycle vertex has degree two on the cycle. Henceforth use only edge weights.

Order the vertices by repeatedly choosing an unchosen vertex with as many already chosen neighbors as possible, breaking ties arbitrarily. Now build the graph in *reverse* order. At each stage $U$ is the set already built and $W$ its complement. For $x\in U$ put
$$
b(x)=4-|N(x)\cap W|.
$$
At the initial one-vertex stage $b\le0$. At the final stage every $b$ equals four. When $v\in W$ is added, writing $b'$ for the new quantity, we have
$$
b'(x)=b(x)+{\bf1}_{x\sim v}\quad(x\in U),
\qquad b'(v)\le b'(x)\quad(x\in U). \tag{1}
$$
In fact, in the original ordering the earlier vertices at the selection of $v$ were exactly $W\setminus\{v\}$, and $x$ was still available.

We will track a subgraph of the built graph with a nonempty list of distinct vertices called terminals. Each terminal $t_i$ carries an upper bound $L_i$ on its actual $b(t_i)$. We only need bounds at most three. These bounds always refer to the original graph, even when we keep only a few of its edges.

**Permanent certificate.** If two terminals with bounds at most three have simple paths of all three weights between them in the tracked subgraph, we are done. Indeed we can track just these two terminals. When both are adjacent to $v$, some path closes to a zero cycle through $v$. When neither is adjacent, keep the pair. If just one is adjacent, replace that endpoint by $v$ and extend all three paths by the same edge. Their weights still run through the group. By (1), both new bounds can be taken at most three since the untouched endpoint still has this bound. Thus in the absence of a zero cycle the pair persists to the end, contradicting $b=4$.

## 2. The finite record

For a tracked graph with $m$ terminals keep $L=(L_i)$ and the following data. On the terminal indices take any partial matching $M$ and any set $F$ disjoint from its endpoints. Store a subset $P(M,F)$ of $\mathbb Z/3$. Its members are all sums of weights of systems of pairwise vertex-disjoint simple paths in the tracked graph, one joining each pair of $M$, avoiding all terminals of $F$. Other unused terminals may be internal vertices. The empty matching has set $\{0\}$, and an impossible query has the empty set. Write $P_{ij}$ for the single-pair query without exclusions. We identify records by simultaneous permutations of their terminal indices, bounds and query data.

At a new vertex $v$ we need only its set $S$ of adjacent terminals and the weights $e_i=c(vt_i)$ for $i\in S$. Ignore all other edges to the old graph. The following rules specify the entire update.

1. If $S$ is empty, keep the state unchanged. Otherwise, if any distinct $i,j\in S$ satisfy $-e_i-e_j\in P_{ij}$, a zero cycle has been found. These are the only possible new zero cycles in the tracked graph, by removing $v$ from such a cycle.
2. In the initial one-terminal state with $L=(0)$, a nonempty move keeps both vertices with bounds $(1,1)$.
3. With at least two terminals and $|S|=1$, transfer the touched terminal's place and old bound to $v$, keeping the other terminals and their bounds. The least bound in every such nonfinal record occurs at least twice, as checked in the enumeration. Thus there is an untouched terminal with bound no larger than the transferred one and (1) applies.
4. When $|S|\ge2$, put $J_i=L_i+{\bf1}_{i\in S}$. Keep the terminals with $J_i\le3$ with those bounds. Append $v$ with bound $\min_i J_i$. A value greater than three here would be a failed transition. The enumeration verifies that this never occurs after the zero-cycle test.
5. The graph used for the new queries retains every old vertex and edge, including vertices that have ceased to be terminals. Add $v$ and exactly the new edges just used. If any new single-pair set is the full group, stop on this branch by the permanent certificate. Otherwise keep the resulting record.

Every move that continues preserves valid bounds by (1). Starting from one isolated terminal, we check all three possible edge weights independently for each neighbor at every move. This covers every actual input graph, even if not every sequence of moves arises from such a graph.

## 3. Why identical records have identical successors

The disjointness data make the update exact. To answer a query in the enlarged graph, translate the old terminal indices back to their previous names. Consider the following exhaustive list of ways its path system can use the new vertex.

* If $v$ is unused, query the same matching on old terminals, imposing the old part of the forbidden set. If $v$ is forbidden this is the only option.
* If $v$ is paired with $x$, choose $i\in S$ for its first neighbor and replace this pair by $(t_i,x)$, adding $e_i$ to the total weight.
* If $v$ is internal to a path joining $x,y$, choose this pair and an ordered pair of distinct $i,j\in S$. Replace the pair by $(x,t_i),(t_j,y)$ and add $e_i+e_j$ to the total weight.

An old segment with equal endpoints means the trivial path. Remove it and forbid its vertex to all other segments. Reject repeated vertices among the endpoint sets of different segments, or endpoints that occur in the forbidden set. The remaining old query is exactly one of the stored queries, even if it involves terminals retired at this step.

Take the union over these possibilities of the translated old sets. Deletion of $v$ from any path system proves one inclusion. Conversely, the old query supplies disjoint segments and the forbidden set reserves all trivial segments. Inserting $v$ yields the prescribed disjoint simple paths, proving the other inclusion. This also explains why the sum of the weights suffices, without knowing the separate weights within a system. In particular, any concrete graph realizing a record is valid for computing every successor.

## 4. Exhaustion and conclusion

Start a queue with the isolated terminal. For each popped record, run the $4^m-1$ nonempty moves, with four choices per terminal including absence. Check the rules of Section 2. On a continuing branch enqueue the successor if its permutation class is new. A failure to meet the bounds in the rules or an attempt to use more than five terminals aborts the verification. Thus the terminal limit is checked as an invariant of reachable states. No limit on input graph size is assumed.

The exhaustive results, grouping the bounds in increasing order, are as follows.

| Bounds | Records |
|:-------|--------:|
| 0 | 1 |
| 11 | 3 |
| 222 | 140 |
| 2233 | 8798 |
| 3333 | 218 |
| 33333 | 2880 |
| Total | 12040 |

There are 5,254,188 nonempty moves. Of these 517,895 pass the immediate zero-cycle test. All those moves admit the stated update and either give a permanent certificate or return to one of these records.

For reproduction, save **direct.cpp**, **verify.py**, **direct.txt** and **run.sh** together and run "bash run.sh" with GCC supporting C++20 and Python 3.10 or later, with assertions enabled. The C++ code recomputes each query by depth-first enumeration in one graph representative per state, with an occupied-vertex mask shared by all paths. It checks the mask size, and the largest graph encountered has 13 vertices. The Python code computes the updates of Section 3 directly from sets of residues, with no graph representatives. Each implementation verifies closure independently. The script checks agreement of the counts.

If the input had no zero cycle, neither an immediate zero cycle nor a permanent certificate could occur. Induction would leave a nonempty set of terminals with bounds at most three at the final stage. This contradicts (1) and $W=\varnothing$. The theorem follows.

**Scope.** This settles the claimed case $|A|=3$ because every group of that order is cyclic. It does not assume connectivity. It leaves the minimum-degree conjecture for arbitrary larger groups open. The use of path weight sets is inspired by the configurations in Section 3 of Diwan's paper. The disjoint path records, closure calculation and two checks here are a proposed proof outside Lean.
