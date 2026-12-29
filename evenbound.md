# Minimum degree $2k-2$ forces a zero-weight cycle

**PythonProgrammer77 with Codex.** A proposed computer-assisted proof for all finite abelian groups of order at least three. The certificate concerns integer linear forms. Its size and verification time are independent of the group.

**Theorem.** Let $A$ be a finite abelian group of order $k\ge3$. In a finite nonempty simple graph $G$ assign arbitrary weights $w(x),e(xy)\in A$ to vertices and edges. If $\delta(G)\ge 2k-2$, there is a simple cycle whose vertex and edge weights sum to zero.

[Ajit A. Diwan, *Cycles of weight divisible by $k$*, Theorem 2 and Section 3](https://arxiv.org/abs/2407.01198) gives $2k-1$ and proposes $k+1$. Our proof uses the rank growth in his configurations C and D. We give a version using only translated path families, with an avoidance condition on one family. A separate finite induction gets to the required rank one degree earlier. The original conjecture for larger groups remains open. The present bound is sharp for $k=3$ by the example of $K_4$ with two marked vertices of weight one and all other weights zero.

The case $k=3$ follows independently from the companion order-three proof. Hereafter $k\ge4$. The only computation needed for these orders is the check of **models.jsonl** by **universal.py**.

## 1. Building the graph

Put $d=2k-2$. Order vertices by choosing at each stage a vertex with as many already chosen neighbors as possible. Build $G$ in reverse order. If $U$ is the side already built, put
$$b(x)=d-|N_G(x)\setminus U|\qquad (x\in U).$$
The first built vertex has $b\le0$, and at the end every vertex has $b=d$. When $v$ is built next, the new values satisfy
$$b'(x)=b(x)+{\bf1}_{x\sim v},\qquad b'(v)\le b'(x)\quad(x\in U). \tag{1}$$
Indeed the earlier choices at the selection of $v$ were precisely the vertices still unbuilt after this step, with $x$ also available then.

We keep terminals on the built side with bounds $L_i$ from above on their actual $b$ values. When computing paths we may ignore any edges of the graph, but (1) always uses the original graph. Path weights include both endpoints, and a trivial path has just its vertex weight. Write $P_{xy}$ for the available weights of simple paths between distinct terminals and $P_{xy}^{-z}$ for those that avoid $z$. Any subset of the true set can be used as an available family.

## 2. Two sufficient configurations

The following lemma allows us to stop the finite induction whenever either of two tests succeeds. All its paths lie in the built graph.

* $C_r$ consists of two terminals with bounds at most $2r-3$ and at least $r$ available path weights between them.
* $D_r$ uses three terminals $x,y,z$ with the bound at $z$ and at least one of the bounds at $x,y$ at most $2r-2$. The other bound is at most $2r-1$. There is an $r$-element set $W$ contained in $P_{xy}^{-z}$. Each of $P_{xz}$ and $P_{yz}$ contains a translate of $W$.

**Lemma.** $C_r$ for $3\le r\le k$, or $D_r$ for $3\le r<k$, forces a zero cycle.

**Proof.** All displayed bounds are at most $d-1$. We show that on adding a vertex, we either obtain a zero cycle or keep one of the listed configurations. This suffices since no configuration is possible at the end.

In $C_r$, ignore moves touching neither terminal. If just one is touched by the new vertex $v$, replace it by $v$ and extend each path by the new edge, a common translation. The other terminal supplies the bound in (1). If both are touched and $r=k$, some path closes to a zero cycle through $v$. Otherwise the old paths together with the two families obtained by extending them at either end give $D_r$ with $z=v$. The new bounds are at most $2r-2$.

In $D_r$, a single touched terminal can again be replaced. Some untouched bound is at most $2r-2$. An extension at $x$ or $y$ preserves avoidance of $z$, and an extension at $z$ makes avoidance of the new $z$ automatic for the old base paths. Translating different families separately is allowed. If just $x,y$ are touched, choose the names so that $y$ has bound at most $2r-2$. Replace $x$ by $v$ and extend as before. Now $y$ may have bound $2r-1$, and the untouched $z$ supplies the new bound at $v$.

It remains to consider $v$ touching $z$ and a base terminal $a$, with other base terminal $b$. If both base terminals are touched, take $a$ to be the one with the larger bound. Then $v,z,b$ all have bounds at most $2r-1$, by (1). Put $c=w(v)$ and $e_i=e(vi)$ for touched terminals. Fix translates $U\subseteq P_{az}$ and $V\subseteq P_{bz}$ of the given $W\subseteq P_{ab}^{-z}$. We have
$$
\begin{aligned}
P_{vb}&\supseteq (W+e_a+c)\cup(V+e_z+c),\\
P_{zb}&\supseteq V\cup(W+e_a+c+e_z+w(z)),\\
P_{vz}&\supseteq (U+e_a+c)\cup\{w(z)+e_z+c\}.
\end{aligned}
$$
The new path in the second line starts $z,v,a$ and is simple because the old base path avoids $z$. In the other lines we use only extensions at an endpoint or the single edge $vz$.

If any union has more than $r$ elements we have $C_{r+1}$. Otherwise the first two lines give
$$V=W+e_a-e_z=W+e_a+c+e_z+w(z).$$
Thus $g=c+2e_z+w(z)$ stabilizes $W$ by translation and also stabilizes $U$. By the third line $w(z)+e_z+c$ belongs to $U+e_a+c$. Subtracting $g$ shows that $-e_z$ belongs too. This last value is realized by a path starting with $va$ and then going from $a$ to $z$ on the built side. Closing by $zv$ gives the zero cycle. $\square$

## 3. The initial record

Start with one vertex and wait for the first adjacency to it, which must occur. Keep this edge with both bounds one by (1). Retain a simple path between the two terminals. Each time just one is touched, replace it by the new vertex and extend the path, keeping both bounds one. A move touching both must occur, since those bounds cannot last to the end. The path and the two new edges now form a cycle with three distinguished vertices of bounds at most two. Its three arcs are internally disjoint.

A useful change of coordinates on the whole graph is
$$ w'(x)=w(x)+a+2t_x,\qquad e'(xy)=e(xy)-a-t_x-t_y. \tag{2}$$
It preserves each cycle weight. A path from $x$ to $y$ changes by $a+t_x+t_y$. On the three distinguished vertices choose (2) to put the weights of their three arcs equal to zero. For example if $p_{ij}$ is the arc weight, put $t_0=0$, $a=p_{12}-p_{01}-p_{02}$ and $t_i=-p_{0i}-a$ for $i=1,2$. Write $B_i$ for the new vertex labels.

For each pair $i,j$ the direct arc has weight zero and avoids the third vertex $l$, and the other route has weight $-B_l$. The cycle has weight $-\sum_i B_i$. We can assume this is nonzero. This gives exactly the first record in the data.

## 4. The symbolic invariant

A record has three or four terminals. Their bounds are two or three, with the minimum repeated. All label data are integer linear forms in a short tuple of parameters in $A$. There are lists of forms required to be zero and required to be nonzero. There are formal vertex labels $B_i$. For a partial matching $M$ on the terminals and a set $F$ disjoint from its endpoints, there is a set of forms $P(M,F)$. The empty matching always has value set $\{0\}$.

The record is realized if some parameter assignment satisfies the conditions and the following rules hold, allowing an exceptional set $X$ of terminals.

1. Outside $X$ the actual terminal labels equal $B_i$.
2. Each value of $P(M,F)$ can be realized as the total weight of a system of vertex-disjoint simple paths joining the pairs of $M$. The paths avoid $F$ and every terminal of $X$ that is not an endpoint of $M$. Other terminals may be internal vertices.

These are inclusions. Neither injectivity of evaluation on forms nor knowledge of all available paths is required. The exceptional set need not be stored. Operation (2) may be applied to a record, adding $a+2t_i$ to $B_i$ and adding $\sum_{ij\in M}(a+t_i+t_j)$ to a matching value. The same change to the graph preserves realization, and the operation is invertible.

**Single adjacencies.** If the new vertex $v$ meets no terminal, keep everything. If it meets just $i$, replace $i$ by $v$ with the same bound by (1) and repetition of the minimum. In (2) put $a=0$ and take all shifts zero except $t_v=-e(iv)-w(v)$. A path that ends at $i$ can now be extended to $v$ with no change of weight. Leave the record unchanged and mark this position exceptional. For queries not ending at this position the old paths avoid $v$ automatically. This proves preservation of both rules through arbitrarily many such moves.

**Two or more adjacencies.** Let $S$ be the set of all touched terminal indices, with $|S|\ge2$. Ignore new edges outside these adjacencies. Increase the bounds in $S$ by one and append $v$ with bound the least of the updated bounds. These are valid by (1) and at most four.

Use the notation $w(v)=-h$ and $e(iv)=y_i+h$ for $i\in S$. The variable $y_i$ at the least index in $S$ may be put equal to zero. Indeed (2) with only $t_v$ nonzero translates all $y_i$ by $t_v$ and changes $h$ to $h-2t_v$. All other $y_i$ and $h$ are new free parameters. If we have no zero cycle then for every $i,j\in S$, $i\ne j$, and every old unrestricted one-pair value $p\in P_{ij}$,
$$p+y_i+y_j+h\ne0. \tag{3}$$

Let $C\subseteq S$ consist of the touched terminals with actual label unequal to the stored one. Thus $C\subseteq X$. We test every subset $C$. At its positions replace the formal vertex labels by new free parameters for the actual labels. The other labels remain the same. The new exceptional set can be $X\setminus S$.

For the enlarged list, compute new queries using the union of these options.

* Leave $v$ unused, retaining the old matching and only the old exclusions. This is mandatory when $v$ is forbidden.
* If $v$ is paired with $x$, choose a neighbor $i\in S$, use $(x,i)$ instead and add $y_i$.
* If $v$ is internal on a path between $x$ and $z$, replace that pair by $(x,i),(j,z)$ for distinct ordered $i,j\in S$ and add $h+y_i+y_j$.

Reject collisions of endpoint sets of different segments or intersections with the old forbidden set. A trivial segment $(i,i)$ is removed, contributing its updated vertex label and reserving vertex $i$ by adding it to the forbidden set. After checking the collisions, remove $C$ from the accumulated forbidden set and query the old record. Add the specified contributions to each answer.

These rules produce legitimate lower bounds. The old witness, by the exceptional rule, avoids the removed exclusions since they are outside every remaining endpoint. Thus the trivial pieces are available. Inserting the new vertex and its incident edges gives disjoint simple paths. Untouched exceptional terminals still avoid all paths that do not end there, since they cannot be auxiliary neighbors at this step.

## 5. Verifying one extension for all groups

The finite task is to prove that the updated data imply one of $C_3,C_4,D_3$ or another record in the list, under the current equations, inequations and (3). This task has no dependence on a presentation of $A$.

**Linear consequences.** A vector of integers denotes the corresponding formal sum in $A$. Only addition of integer multiples and changes of sign are used to derive equations. In the code, **basis** reduces the rows by the Euclidean algorithm with integer row operations. **reduction** subtracts integer multiples of these rows to reduce a vector. In particular, when the code uses integer division to find a quotient, the operation in $A$ is subtraction of that many copies of a known zero. It never cancels an integer factor in $A$. A nonzero requirement reducing to zero eliminates that branch.

**Tests for the lemma.** For a pair whose larger bound is at most three, take three different reduced forms if available. For a pair whose larger bound is four, take four. If their evaluated values are distinct, the appropriate $C_r$ applies. We must still cover all parameter assignments on which two of the forms agree. For every pair among the selected forms, add their difference to the zero requirements and recurse. Duplicate lists of equations within a fixed extension need only be checked once.

The three-terminal test selects three forms for $x,y$ avoiding $z$, and checks by linear consequences that translates of this triple occur on both other pairs. If the three evaluated values are distinct, $D_3$ applies, since all bounds are at most four. Again recurse on every possible equality within the triple. This branching is what permits a proof for arbitrary groups even when different formal expressions can represent the same element.

**Returning to a record.** After these tests the checker discards the terminals of bound four. It can select an ordered subset of those remaining, using the matching data with the other terminals still available as internal vertices. It tests for sufficient bounds and tries substitutions of linear forms for the parameters of a proposed next record. For a substitution to work, the zero requirements must reduce to zero, and the nonzero requirements must be among known nonzero forms up to sign and reduction.

For comparison, operation (2) can put the first vertex label and one chosen value from every pair incident to the first terminal equal to zero. Take $a=-B_0$, $t_0=0$ and $t_i=B_0-p_{0i}$. The checker uses this on each side, tries several substitutions, and requires that every matching value requested by the proposed record be present in the resulting current data. Where vertex labels disagree, it additionally requires the same inclusions with those positions forbidden in the current data whenever they are not endpoints. Thus these positions may be added to the exceptional set. Applying the inverse coordinate change for the proposed record proves realization of that record. Any successful comparison suffices. The substitution search need not find all valid ones.

To shorten vectors the checker can erase columns at pivots equal to one *after* reduction. All the vectors being kept have zero entries there. In the other equation rows these entries are also zero, so each shortened equation used subsequently still represents a true equation by reinserting zeros. Two identical reduced problems can share a return test. These optimizations have no effect on the direction of the implications.

## 6. Reproduction and conclusion

The certificate **models.jsonl** has one record per line, a JSON array of the bound list, vertex label vectors, zero requirements, nonzero requirements and matching data. A matching entry consists of its pairs, a bit mask of the forbidden positions and a list of coefficient vectors. Indices start at zero. All queries with nonempty matching are included, even when the answer list is empty.

Save **universal.py** and **models.jsonl** together and run "python3 universal.py" with assertions enabled under Python 3.10 or later. This standalone checker uses only the standard library. It checks the first record against Section 3 and all the transitions of all records. It does not need to reconstruct the discovery search. The expected output is in **universal.txt**.

| Check | Count |
|:---|---:|
| Records | 64 |
| Extensions $(S,C)$ | 4140 |
| Pair tests with equality branches | 94577 |
| Three-terminal tests with equality branches | 40 |
| Contradictory cases | 108606 |
| Returns to a record | 2252 |
| Distinct projected data checked for return | 499 |

All tests pass. Suppose now that a graph as in the theorem had no zero cycle. Starting with the record from Section 3, the lemma eliminates all exits to the sufficient configurations. Each remaining move therefore preserves a record in the list. At the final stage we still have terminals with bounds at most three. This contradicts $b=d$ and proves the theorem. The symbolic certificate and proof are provided for independent review, outside Lean.

**A consequence.** Let $B\le A$ contain $2A$, write $r=[A:B]$, and suppose the vertex labels are in a single coset of $B$. If $|B|\ge3$, minimum degree $2k-3r+1$ suffices. Indeed, apply Theorem 1 in the companion note on reducing the coefficient group, with $D=2|B|-2$. The small-order certificates can give stronger bounds when $|B|$ is small.
