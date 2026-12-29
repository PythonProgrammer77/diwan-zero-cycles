# Three path weights and a minimum degree bound of $2k-3$

**PythonProgrammer77 with Codex.** Proposed computer-assisted proof for [A. A. Diwan, *Cycles of weight divisible by $k$*, Question 2](https://arxiv.org/abs/2407.01198) at a reduced degree threshold. The new step is a path theorem with no assumption on the order of the abelian group. We use the companion note **evenbound.md** for an earlier stage of the cycle proof and **extension.md** for the path-system update. All computations are outside Lean.

**Path theorem.** Let $W$ be the set visited in an initial segment of a maximum cardinality search of a finite simple graph. Suppose two distinct vertices $x,y$ outside $W$ each have at least four neighbors in $W$. Give all vertices and edges weights in an abelian group. In the graph on $W\cup\{x,y\}$, ignoring the edge $xy$ if present, there is a simple cycle of weight zero or there are three simple $x,y$ paths with pairwise different weights. Path weights include both endpoints.

**Cycle theorem.** Let $A$ be a finite abelian group of order $k\ge4$. In every finite nonempty simple graph of minimum degree at least $2k-3$, every assignment of weights in $A$ to vertices and edges has a simple cycle of total weight zero.

This gives the conjectured threshold $k+1$ at $k=4$. The companion finite calculations also give $k+1$ at orders three and five. The new part of the cycle theorem concerns $k\ge6$. We first explain the implication and then prove the path theorem.

## 1. Application to weighted cycles

In a maximum cardinality search each step visits an unvisited vertex with as many visited neighbors as possible. As in **evenbound.md**, it suffices that one vertex has visited degree at least $d=2k-3$ in such an ordering. This applies to the last vertex under the minimum degree hypothesis. Use the induced prefix ending there and build it in reverse order. A terminal on the built side with bound $b\le L$ has at least $d-L$ neighbors still unbuilt.

Assume $k\ge6$. Use the same symbolic certificate in **universal.py** and **models.jsonl** as in **evenbound.md**. The initial inequality, terminal update and final contradiction are unchanged. The certificate uses only bounds at most four before an exit. Its exits, apart from a zero cycle, are $C_3,C_4,D_3$ in the notation of that note. Use exactly the same growth argument there with $C_r$ at bounds $2r-3$ and $D_r$ at bounds $2r-2,2r-2,2r-1$, stopping as soon as $C_{k-2}$ is reached. Thus $D_r$ is needed only for $r\le k-3$. The upper bounds in all these configurations are strictly below $d$, so none can persist to the end.

In $C_{k-2}$ the two terminals have bounds at most $2k-7=d-4$. Between them are paths on the built side of at least $k-2$ different weights. Apply the path theorem to the still unbuilt prefix. In the absence of a zero cycle there are at least three different path weights on the other side. The two sets of weights, after reflecting one and translating by the sum of the terminal weights, must meet since $(k-2)+3>k$. The corresponding paths have disjoint interiors and their union is a simple zero cycle. The prefix path has an internal vertex even if the built path is just an edge. This proves the implication. Orders four and five follow directly from **extension.md**.

## 2. Two forbidden values

For the path theorem we can enlarge the coefficient group by taking its direct product with the integers and giving all original labels second coordinate zero. Thus we may suppose the group $A$ infinite. Suppose there is no zero cycle and at most two different weights of $x,y$ paths. Choose a two-element subset $T$ containing
$$w(x)+w(y)-p$$
for every such weight $p$. Begin with $x,y$ on the built side, with a formal edge of each path weight in $A\setminus T$ between them. Its edge label is the designated path weight minus $w(x)+w(y)$. Ignore all other unvisited vertices outside $W$.

We will only close a cycle by a vertex of $W$ as it is built. A simple cycle of this kind uses at most one formal edge. Without one it cannot have weight zero by assumption. With one of path weight $u$ a zero cycle would give a real path of weight $w(x)+w(y)-u$, contrary to the choice of $T$. No cycle made just of formal edges is used. Equivalently, each formal edge could have its own private internal vertex, and all path witnesses and cycles use only finitely many edges.

Build the vertices of $W$ in reverse search order. Give each terminal a positive lower bound $q_i$ on its number of neighbors still to be built. Initially use $4,4$. When the next vertex $v$ touches precisely the terminals indexed by $S$, replace these bounds by
$$q'_i=q_i-{\bf1}_{i\in S},\qquad q_v=\max_i q'_i.$$
The second bound follows from the search rule since every old terminal was still available at the choice of $v$. If valid positive bounds on a nonempty set of terminals can always be kept, there is a contradiction at the end.

We use three sufficient configurations.

1. A pair with bounds at least one and paths of every weight.
2. A pair with bounds at least three and paths missing at most one weight.
3. Three terminals $i,j,z$, all with bounds at least one, with $q_z\ge2$ and $\max(q_i,q_j)\ge2$. The paths from $i$ to $j$ avoiding $z$, those from $i$ to $z$, and those from $j$ to $z$ each miss at most one weight.

For the first, extend the paths on single touches and close a zero cycle on a double touch. For the second and third use the $C,D$ argument of **evenbound.md**, Section 2, with one missing value. For clarity, the second goes to the third when both ends are touched. The old paths avoid the new vertex and extending them at either end gives the two other families. All sets missing exactly one value are translates. In the third, single touches and a touch of just the two base terminals preserve the configuration as there. When $z$ and a base terminal are touched, all three pairs considered in the displayed unions of that argument have bounds at least one. Any full union gives the first configuration. Otherwise containment between the sets obtained by deleting one value is equality. The same stabilizer calculation therefore closes a zero cycle with the new vertex. This uses no finite cardinality assumption. In each argument a configuration cannot persist after all vertices of $W$ have been built.

## 3. A normalized initial triple

Follow the original pair, with bounds four, until both ends are touched. With just one touch, extend all its paths along the edge and replace that end by the new vertex. The untouched end supplies the bound four, and the path family still misses exactly two weights. A double touch must occur by the final contradiction. Call the ends $0,1$ and the new vertex $2$.

Apply the change of coordinates
$$w'(i)=w(i)+a+2b_i,\qquad e'(ij)=e(ij)-a-b_i-b_j.$$
It preserves every cycle weight and shifts each path weight by $a+b_i+b_j$ for its endpoints $i,j$. Choose $a=-w(2)$, $b_2=0$ and $b_i=e(i2)-a$ for $i=0,1$. Now vertex $2$ and both new edges have weight zero. Zero must be one of the two omitted old path weights since otherwise a cycle closes. Write the two omissions as $0,t$. The terminal labels are now $\alpha,\beta,0$.

Each unrestricted pair has paths of all weights outside $\{0,t\}$, by extending the old paths. The pair $0,1$ has these paths even avoiding $2$. Also $0,2$ avoiding $1$ has weight $\alpha$, and $1,2$ avoiding $0$ has weight $\beta$. The path via $2$ gives $\alpha+\beta$ for $0,1$. All bounds are three. Therefore by the second sufficient configuration we may assume
$$t\ne0,\qquad \alpha,\ \beta,\ \alpha+\beta\notin\{0,t\}.$$
This is the single starting record of the computation.

## 4. Symbolic verification

The rest is a finite proof by cases. Here are the precise rules. As in **extension.md**, Sections 2 and 3, keep sets of achievable total weights of disjoint path systems for each matching of terminal pairs and each disjoint set of forbidden terminals. Keep terminal labels $B$. The interpretation allows a set $X$ of exceptional terminals whose actual weights are unknown. The witnesses must additionally avoid every terminal of $X$ except their prescribed endpoints. Initially $X$ is empty.

Maintain the largest lower bound at least twice. Ignore moves with no touched terminal. On a single touch replace the terminal by the new vertex, extend the witness paths that use it as endpoint and keep the stored information unchanged. This is valid by a switch at the new vertex canceling the extension weight, with the new vertex exceptional, as in **extension.md**. An untouched terminal of maximum bound supplies the necessary bound. Consequently only touches of at least two terminals need checking.

For each such set $S$, discard terminals whose updated bound is zero, keeping their vertices available inside paths. Append the new vertex with the maximum updated bound. An attempt to continue with no positive bound fails. Use parameters $-h$ for the new label and $y_i+h$ for the new edge to $i$. A switch at the new vertex makes $y_{\min S}=0$. For each touched pair $i,j$ the value $-h-y_i-y_j$ must be absent from its old paths. For touched retained terminals the computation tries every subset $C$ whose actual labels differ from the stored ones. Use a fresh variable for each changed label. Since $C\subseteq X$, the old query can remove $C$ from its forbidden set after checking endpoint collisions. This is exactly the strengthened update in **extension.md**. The contributions involving the new vertex are $y_i$ for an endpoint extension and $h+y_i+y_j$ for a join through two edges. Each trivial segment contributes its actual vertex label. An empty matching has total zero.

Each stored set has the form
$$V\ \cup\ \bigcup_{H\in\mathcal H}(A\setminus H),\qquad |H|\le2,$$
where all entries in $V,H$ are integer linear forms in the parameters. Translations and unions preserve this form. We list the logical tests used in the verifier.

* For an element to be missing it must differ from each entry of $V$ and equal some entry in each $H$. The zero-cycle test imposes exactly these requirements for $-h-y_i-y_j$.
* To avoid the first sufficient configuration, every pair must miss a value. If the lists $H$ have no already identified common entry, choose an entry of the first and equate it to an entry of every other list in all possible ways. It is safe to omit inequalities here since this only enlarges the branches to be proved. An empty list of holes in the union gives every weight.
* To avoid the second configuration a pair with both bounds at least three must miss two values. All its lists $H$ must have two distinct entries, coincide up to permutation and avoid $V$. Both permutations are tested. To avoid the third configuration at least one of its three specified queries must miss two values. Branch over these choices. A test can be skipped entirely, for example if a query has only finite contributions. Skipping means the proof must continue with the original data.

Rows of coefficients express homogeneous equations and nonzero conditions. Reduction subtracts integral multiples of equations. The equation basis is updated by the Euclidean algorithm using sign changes, interchanges and integral row additions. No division of group elements occurs. A branch is contradictory if a required nonzero form reduces to the zero vector. The calculation can merge identical lists, remove entries of $V$ from hole lists and skip exact duplicate branches.

The verifier can project to fewer terminals as in **extension.md** if the maximum bound still occurs at least twice. A projection is used only when its entire proof succeeds. Otherwise it can try another projection or keep the full record. The recursion uses no assumed results from earlier visits to a record. A cutoff or an unhandled case returns failure. Thus a successful top-level return proves the path theorem by induction up the finite tree, using the single-touch argument between branching moves.

## 5. Reproduction

Use **twoholes.cpp** with **engine2.hpp** in the same directory. The header generates the matching queries and the disjoint path update terms. Compile with assertions enabled.

    g++ -std=c++20 -O3 twoholes.cpp -o twoholes
    ./twoholes

The run succeeds on all 267 first-level branches. It explores 9,996 search nodes and 816,587 calls to the branching procedure, including exploratory projections. There are 27,011 attempted projections of which 5,586 are used locally. Failed terminal tests in **twoholes.txt** are rejected search choices. The final result must be VERIFIED. The greatest search depth observed is four after formation of the initial triple. Integer bounds and array capacities are checked. For the cycle theorem also run **python3 universal.py** with **models.jsonl**, and use the small-order checks of **extension.md** as indicated in Section 1.

A separate implementation in **dual.py** also succeeds. Run **python3 dual.py** with Python 3.10 or later and assertions enabled. This program generates the path-system rules directly, uses a separate equation reducer and works with variable-length vectors. It uses different ordering and duplicate handling, so the trees can have different sizes. It verified 271 first-level branches and explored 10,067 descendant nodes in the recorded run.

**Further consequence.** If $B$ is a subgroup of $A$ containing $2A$, of order at least four and index $m$, and all vertex labels lie in one coset of $B$, then minimum degree $2k-4m+1$ suffices. Apply the descent in **group.md** with $D=2|B|-3$.
