# Zero cycles for groups of orders four and five

**PythonProgrammer77 with Codex.** A proposed computer-assisted proof for [Diwan's Question 2](https://arxiv.org/pdf/2407.01198#page=14) in the next two orders, including the noncyclic group of order four. This note is self-contained. The proof consists of an ordinary induction and finite certificates with a standalone checker. It is outside Lean.

**Theorem.** Suppose $A$ is one of $\mathbb Z/4,\ (\mathbb Z/2)^2,\ \mathbb Z/5$, of order $k$. Let $G$ be a finite nonempty simple undirected graph with
$$\delta(G)\ge d=k+1.$$
For arbitrary weights $w$ on the vertices and $e$ on the edges, with values in $A$, there is a simple cycle of weight zero, counting each vertex and each edge on it once.

For the cyclic groups this degree is sharp. In a complete graph on $k+1$ vertices mark $k-1$ vertices with a generator of $A$ and use zero on all other vertices and edges. A cycle contains at least one and at most $k-1$ marked vertices. This is a special case of the construction in Diwan's Section 4. His Theorem 2 gives minimum degree $2k-1$ in general.

The main issue with extending the order-three argument is that a vertex weight need not have a half. Even one terminal moving along a pendant edge can change the information needed when a path next joins at that vertex. We keep its label, allow it to change, and strengthen the avoidance information precisely when it changes. We also certify that many terminals can be discarded.

## 1. Order of construction

Choose vertices successively, maximizing the number of neighbors among the already chosen vertices. Now build $G$ in the reverse order. Write $U$ for the set built so far. For $x\in U$ define
$$b(x)=d-|N_G(x)\setminus U|.$$
Initially the first built vertex has $b\le 0$. At the end all vertices have $b=d$. If $v$ is built next, the new values satisfy
$$b'(x)=b(x)+{\bf1}_{x\sim v},\qquad b'(v)\le b'(x)\quad(x\in U). \tag{1}$$
Indeed, the earlier choices when $v$ was selected were exactly the vertices still unbuilt after this step, and $x$ was then available too.

Track a subgraph on the built side with distinct terminals $t_1,\ldots,t_m$ and upper bounds $L_i$ for their $b$ values. We keep at least two terminals and the least bound occurs at least twice. All bounds are less than $d$. In applying (1) we use the true graph even if we discard information from the tracked subgraph.

Start with the first built vertex. Ignore new vertices until its first neighbor $v$ is built. This happens by the degree assumption. Start the tracking with just the edge to $v$, using bounds $(1,1)$ by (1). The checker covers all $k^3$ choices of the two vertex labels and the edge label.

**Full pair.** If some two terminals have simple paths of every weight between them in the built graph, we are done. Path weights here and below include both endpoints. Keep just these terminals with bounds $d-1$. If a new vertex meets both, some path closes with it to a zero cycle. If it meets just one, extend all paths along that edge and replace the endpoint by the new vertex. They still have every weight by translation, and the untouched endpoint gives the upper bound in (1). With neither adjacency nothing changes. In the absence of a zero cycle the pair would persist to the end, which is impossible.

## 2. What a record certifies

A record consists of $L$, vertex labels $B_i$, and sets $P(M,F)\subseteq A$. Here $M$ is a partial matching of terminal indices and $F$ is disjoint from the endpoint set $D(M)$. A witness for a value in the set is a system of pairwise vertex-disjoint simple paths joining the prescribed pairs, avoiding the terminals in $F$, with the given sum of the weights of all paths. Other terminals may be internal vertices. For the empty matching always take $\{0\}$. Use $P_{ij}$ for the one-pair query without exclusions. Only lower bounds on the sets of achievable weights are needed.

We use the following strengthened interpretation throughout. There may be a set $X$ of exceptional terminals. It need not be stored. At terminals outside $X$ the actual weight equals $B_i$. At terminals in $X$ it is unrestricted. Each $P(M,F)$ must have witnesses avoiding
$$ F\cup (X\setminus D(M)). \tag{2}$$
Thus if a query must avoid an exceptional terminal outside its endpoint set, we may use the record with that exclusion removed. The extra avoidance in (2) already provides it. For the starting edge, take $X=\varnothing$ and the single path of its actual weight.

**Changes of coordinates.** We can apply a group automorphism to all weights. We may also replace the weights of the whole graph by
$$ w'(x)=w(x)+a+2b_x,\qquad e'(xy)=e(xy)-a-b_x-b_y. \tag{3}$$
Every cycle sum is unchanged by (3). A path between $x,y$ changes by $a+b_x+b_y$, even for a trivial path with $x=y$. Hence we may simultaneously change $B_i$ by $a+2b_{t_i}$ and translate $P(M,F)$ by
$$\sum_{\{i,j\}\in M}(a+b_{t_i}+b_{t_j}).$$
The exceptional set still works. The values $b_x$ away from terminals may be chosen freely. These operations and simultaneous permutations of the indices preserve the existence of a zero cycle and the record interpretation.

**Moves with at most one neighbor.** For a new vertex $v$ let $S$ be exactly the set of adjacent terminals. Ignore other edges to the built side. If $S$ is empty keep the record. If $S=\{i\}$, replace $t_i$ by $v$ with the same bound. This is valid by (1) since some untouched terminal has bound at most $L_i$. In (3) use $a=0$ and all $b$ zero except
$$b_v=-e(t_i v)-w(v).$$
Extending a path ending at $t_i$ along this edge now leaves its weight unchanged. Add $i$ to $X$ for the new list. If $i$ is used as endpoint in a query, extend the corresponding path. Otherwise use the old witness unchanged, which avoids $v$. This proves (2) for the unchanged record after any number of such moves.

## 3. Moves with at least two neighbors

Write $c=w(v)$ and $e_i=e(t_iv)$ for $i\in S$. If any $i\ne j$ in $S$ have
$$-c-e_i-e_j\in P_{ij},$$
a zero cycle is obtained, necessarily simple since $v$ is new. Otherwise put
$$J_i=L_i+{\bf1}_{i\in S}.$$
Keep the old terminals with $J_i<d$, using these bounds, then append $v$ with bound $\min_i J_i$. All surviving moves in the certificate satisfy $\min_i J_i<d$. These bounds follow from (1).

For each retained $i$ in $S$ let $z_i$ be its actual vertex weight. The calculation tries every choice of these values. Put $Y=\{i:z_i\ne B_i\}$ among these indices. Necessarily $Y\subseteq X$. Use $z_i$ as the new stored label at these touched terminals, $c$ at $v$, and keep the other labels. Only previously exceptional, retained, untouched terminals need remain exceptional.

Compute sets for the new queries using the following alternatives, taking the union of all contributions. Refer to old terminals by their previous indices.

* If $v$ is unused, keep the matching, with only old exclusions. This is required if $v$ is forbidden.
* If $v$ is paired to $x$, choose $i\in S$, replace this pair by $(x,t_i)$, and add $c+e_i$ to the old path sum.
* If $v$ is internal to a path joining $x,y$, choose that pair and distinct ordered $i,j\in S$. Replace it by $(x,t_i),(t_j,y)$ and add $c+e_i+e_j$.

In all cases check that endpoint sets of the resulting old segments are mutually disjoint and miss the old forbidden set. A segment from $t_i$ to itself is a trivial path. Remove it, add $z_i$ to the sum and forbid its vertex to the other segments. Such an $i$ is necessarily touched and retained. **After** checking all collisions, remove the indices in $Y$ from the exclusions in the resulting old query. For each value in that query use the additions just described.

To verify this rule take an old witness. By (2) it avoids every extra vertex just removed from the forbidden set, so all trivial segments may be inserted. Joining the segments through $v$ gives disjoint simple paths. Every newly exceptional terminal required to be avoided was exceptional before and untouched. It cannot be a new intermediate endpoint and was already avoided by the old witness. This proves (2). In particular the computation never needs to know whether an unchanged label at a touched terminal had previously been exceptional.

## 4. The finite implication to check

After a move, it suffices to get a full pair or a record in the certificate. In the latter test we may retain just a subset of the new terminals. Restrict the bounds, labels and queries to that subset, leaving all other terminals available as ordinary internal vertices. This preserves (2) with the exceptional set restricted. We may also increase bounds and use the coordinate changes above. The checker uses exact equality of the resulting query sets to those in a certificate record.

Consequently if the following finite tests pass, the theorem follows by induction. First, all starting edges must be covered. Second, every record must have valid bounds with its minimum repeated. Third, for every move of Section 3 the zero test, the full-pair test or the return to the certificate must succeed, with valid bounds whenever needed. No reachability assumption about the records is necessary. Indeed if there were no zero cycle we could keep going by (1) and (2). At the last stage there would be terminals with $b=d$ but bounds below $d$.

## 5. Certificates and independent verification

Each line of a decompressed certificate is one record of integers, beginning with $m$, the $m$ bounds, then the $m$ vertex labels, then one bit mask per query. Number the vertices from zero for encoding. Use residues $0,\ldots,k-1$ with addition modulo $k$, except that addition for the Klein group is bitwise exclusive or. Bit $j$ means the value $j$ is present. List the empty matching once with no exclusions, then nonempty matchings with each possible disjoint forbidden set. Sort by

1. matching size,
2. number of forbidden vertices,
3. lexicographic order on sorted lists of increasing pairs,
4. the integer mask of the forbidden set.

The standalone verifier **audit.cpp** reads the lists and tests Section 4 directly. All matchings are generated recursively by processing the smallest undecided terminal as unused, forbidden, or paired to one other undecided terminal. The checker processes all $(k+1)^m$ choices of absent or weighted edges for each $c$, skipping only the cases $|S|<2$ proved in Section 2. It tries every assignment $z$ for the retained neighbors, including assignments that cannot actually arise. When it finds a full pair it may skip the rest of the query computations for that assignment.

For the return test the verifier indexes copies of the certificates under permutations. It includes the nonzero scalar multiples in order five. It translates each copy to put the first vertex label at zero, then uses shifts at the other terminals to minimize the integer masks of pairs incident to the first terminal. It stores all ties. To test a subset of a successor, it applies the same operation in the inherited order, choosing just one shift in a tie, and looks for an exact match. It also allows replacing two bounds at most $d-3$ by $(d-3,d-3)$ for pairs of rank at least $k-1$, where rank means the number of available weights. Only a successful match counts. This test need not find every possible equivalence. Every match it accepts is a composition of the operations of Sections 2 and 4.

The table gives the number of records, moves with $|S|\ge 2$, moves surviving the immediate zero test, refinements after choosing $z$, and refinements that need a return to the certificate because there was no full pair.

| Count | Cyclic 4 | Klein 4 | Cyclic 5 |
|:---|---:|---:|---:|
| Records | 6756 | 8280 | 29181 |
| Moves | 4724800 | 4179904 | 91720125 |
| Surviving | 561952 | 671028 | 5940080 |
| Refinements | 11887072 | 14872992 | 258164580 |
| Need return | 842756 | 1755760 | 19928055 |

All tests pass. In particular, every refinement in the last row is covered. This completes the proposed computer-assisted proof.

**Reproduction.** Save **check-certs.sh**, **checks.txt**, **audit.cpp** and the three files beginning with **paths** together. Run "bash check-certs.sh" using Python 3 and GCC with C++20 support. The script decodes and decompresses the records, checks their digests, compiles with assertions enabled, runs all three checks and compares the counts above. It prints the temporary directory containing the text certificates.

**Discovery.** The search programs use a different procedure. They generate update rules on demand, simplify by dropping terminals, and search recursively with memoization and rollback. The verifier needs neither this procedure nor the search code. Optional instructions to regenerate the lists are in the accompanying README.

The path weight sets are inspired by Diwan's configurations in Section 3. The method bounds the number of terminals in a certificate, with no bound on the number of vertices of an input graph. Together with the companion notes this settles the proposed cases through order five and the further cases obtained by descent. The general conjecture remains open.
