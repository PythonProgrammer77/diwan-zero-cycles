# Zero cycles modulo seven at minimum degree nine

**PythonProgrammer77 with Codex.** A proposed computer-assisted proof for [Diwan's Question 2](https://arxiv.org/abs/2407.01198) at a threshold one above the conjectured value. This note uses the proofs and conventions of **extension.md**, **twoholes.md** and **six.md**. The finite computations are outside Lean.

**Theorem.** A finite nonempty simple graph of minimum degree at least nine has a simple cycle of weight zero for every assignment of weights in $\mathbb Z/7$ to its vertices and edges. It suffices that some maximum cardinality search visits a vertex with at least nine already visited neighbors.

This result also holds with any abelian group of order seven, since that group is cyclic. The degree-eight question remains open here.

## 1. Path weights with prescribed endpoints

Let $W$ be the visited set at some point in a maximum cardinality search. Let $x,y$ be distinct unvisited vertices, each with at least $q$ neighbors in $W$. Consider the subgraph on $W,x,y$ omitting the edge $xy$ if present.

**Lemma.** For $5\le q\le7$ this subgraph has a zero cycle or it has at least $q-1$ different weights of simple $x,y$ paths through $W$. Count both endpoints in path weights.

To show this, build the vertices of $W$ in reverse order. At any stage give terminal $i$ a bound $L_i$ meaning at least $8-L_i$ of its neighbors are still unbuilt. Use the update and the path records of **extension.md** with $d=8$. This convention just specifies the origin for the bounds. We require no lower bound on degrees elsewhere.

We verify the following three sufficient starting conditions. Every case has two terminals, with $r$ available path weights on the built side, and with both bounds $r-1$.

| $r$ | Still unbuilt neighbors required | Records in proof |
|:---|---:|---:|
| 4 | 5 | 22700 |
| 3 | 6 | 179758 |
| 2 | 7 | 479448 |

In each case the proof shows that a zero cycle can be closed by adding a vertex of the remaining prefix. The same implication holds with more path weights or lower bounds $L_i$, by forgetting some weights and weakening the bounds.

This gives the lemma by the formal-edge argument in **twoholes.md**, Section 2. Indeed, suppose at most $q-2$ path weights $p$ occur through $W$. Place between $x,y$ formal edges with distinct path weights avoiding the values $w(x)+w(y)-p$. There is room for $7-(q-2)=9-q=r$ such weights. Put $L_x=L_y=8-q=r-1$. A zero cycle closed at a vertex of $W$ can use at most one formal edge, and a cycle using one contradicts the choice of its weight. This proves the lemma assuming the verification below.

**Proof of the theorem.** Restrict to the search prefix ending at a vertex with at least nine earlier neighbors and build it backwards, starting at that vertex. Track the first edge and then a path by extending it each time just one end is touched. Both ends have at least eight unbuilt neighbors after the first edge and after each single touch by the search rule. A vertex must eventually touch both ends. This produces a simple cycle with three distinguished vertices, each still having at least seven unbuilt neighbors. If the cycle weight is nonzero, some two of the three vertices have differently weighted arcs between them. In fact one can switch the three direct arc weights to zero by equation (2) of **evenbound.md**. The opposite arcs then have weights equal to the negatives of the respective intermediate labels, and their sum is the cycle weight. Thus at least one difference is nonzero. Switching preserves differences between paths with common endpoints.

The case $q=7$ of the lemma now gives a zero cycle or at least six different weights between the chosen endpoints through the unbuilt prefix. Together with the two weights on the built side this forces a zero cycle, since $6+2>7$ and the path interiors are disjoint. This proves the theorem.

## 2. Verification of the starting conditions

Use **checkseed.cpp**. The query order, vertex-label updates and collision tests are as in the order-six verifier. We describe all changes needed here. Each bit mask has seven bits. The record lists use zero for every stored label, since equation (3) of **extension.md** with common shift zero and endpoint shift $3B_i$ replaces $B_i$ by $B_i+6B_i=0$ in the group. Path weights between $i,j$ change by $3(B_i+B_j)$. The search chooses representatives up to nonzero scalar multiplication as well. For the new vertex, switching just there puts its label at zero, leaving all its edge labels arbitrary.

For a list starting at rank $r_0$ the checker verifies all the following facts.

1. Every pair record in the list has equal bounds one below the size of its unrestricted weight set. Every mask with $r_0$ through four bits occurs with these bounds up to nonzero scalar multiplication. The preceding switch therefore ensures direct coverage for arbitrary stored labels at these pairs.
2. When the two bounds for a pair are at most $r-1$ and at least $r$ weights occur, the test may stop for $r_0\le r\le4$ by the preceding coverage. The same test is valid at $r=5$ by the three-path theorem of **twoholes.md**, since there are at least four unbuilt neighbors and $5+3>7$. At $r=6$ it is the configuration with one missing value and at least three unbuilt neighbors on both ends. A full set simply needs one unbuilt neighbor each. The last two arguments are the first two configurations in **twoholes.md**, Section 2. If applied after inserting formal edges, all cycles produced meet the unbuilt side, so no cycle on formal edges alone is used.
3. The third sufficient configuration in that section is also used. Here all three path families have at least six values. All six-element subsets are translates, as their complements are singletons. The terminal to avoid and one base terminal must have at least two neighbors still unbuilt, and the other must have at least one.
4. For any move surviving the immediate cycle and pair tests, each assignment of changed labels must give the third configuration or an exact return after projection, switching, permutations and nonzero scaling. For triples the checker packs three bounds and six query masks into $3\cdot3+6\cdot7=51$ bits. Larger records are matched by strings. The labels are all zero after the switch. Hashing is used only for indexing. Every match requires full equality. As in **six.md**, a pair witness that is already valid before every actual label has been chosen can end a branch early.

The common path-system invariant of **extension.md** includes exceptional terminals and the repeated minimum of the bounds. It handles all the other moves and proves that the tests suffice. Every sufficient configuration used on the built side either closes at a new vertex or can be kept until a contradiction. In particular, when the path theorem is invoked inside the induction, its prefix paths use only unbuilt vertices in their interiors and its cycles meet the unbuilt side.

For the largest list, the verifier tests 2,180,183,950 moves with at least two touches. There are 31,062,496 surviving the immediate zero test, representing 5,222,578,660 choices of retained labels before early pair exits. All 27,222,665 remaining refinements pass the coverage tests.

## 3. Additional three-terminal result

Let three terminals $x,y,z$ each have at least five neighbors still unbuilt. Suppose some three-element set $U$ is available from $x$ to $y$ avoiding $z$, and translates of $U$ are available from $x$ to $z$ and from $y$ to $z$. Then a zero cycle can be closed by a vertex of the unbuilt prefix. This strengthens the threshold for this particular three-terminal configuration.

By shifts at the three terminals the available sets may all be put equal to $U$. Indeed the equations prescribing the three pairwise sums of shifts can be solved because two is invertible modulo seven. Labels after these shifts are arbitrary. The verifier **checkd3.cpp** checks all $\binom73 7^3=12005$ choices of the common set and three labels. It uses the unrestricted set $U$ for each pair, also $U$ for $x,y$ avoiding $z$, and empty sets for the other two avoidance queries. It gives each terminal bound three.

The remaining tests are identical to the rank-three verification in Section 2. The combined file has 523,495 records counting repeated records, with 1,505,723,548 tested moves. All tests pass.

## 4. Reproduction

Get **paths7.tar.xz**, **check-seven.sh**, **checkseed.cpp**, **checkd3.cpp** and **seven-counts.txt** from [the archive](https://github.com/PythonProgrammer77/diwan-zero-cycles). Run **bash check-seven.sh** with GNU tar, xz, sha256sum and a C++20 compiler with OpenMP. The script verifies the digest, runs the three pair checks and the extra triple check, and compares all counts. Also verify the three-path theorem as in **twoholes.md**. Only its path statement is used here.

Optional regeneration uses the following searches with **engine2.hpp**.

    g++ -std=c++20 -O3 -DK=7 -DD=8 -DCAP=3 sevseed.cpp -o pairs7
    g++ -std=c++20 -O3 -DK=7 -DD=8 -DCAP=3 d3seed.cpp -o triples7
    ./pairs7 sevseed
    ./triples7 d3cert

The first program also writes **sevseed4**, **sevseed3** and **sevseed2** at the ends of its successive stages. The checkers are independent of the generation procedure.
