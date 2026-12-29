# Zero cycles modulo six at minimum degree seven

**PythonProgrammer77 with Codex.** Proposed computer-assisted proof of the order-six case of [A. A. Diwan, *Cycles of weight divisible by $k$*, Question 2](https://arxiv.org/abs/2407.01198). This note uses the induction and path-system rules of **extension.md**. A new certificate covers this larger group. There is no upper bound on the size of the graph.

**Theorem.** In a nonempty finite simple graph of minimum degree at least seven, assign arbitrary weights in an abelian group of order six to vertices and edges. Some simple cycle has sum zero, counting all of its vertices and edges once.

Every abelian group of order six is cyclic, by taking the sum of elements of orders two and three. Use $\mathbb Z/6$ throughout. Minimum degree seven is sharp. In $K_7$ mark five vertices with weight one, all else zero. Each cycle uses at least one and at most five marked vertices.

## 1. Induction

Use $d=7$ in Sections 1 through 4 of **extension.md**. Visit vertices by maximum cardinality search and build the graph in reverse order. As there, it suffices that the search achieves visited degree seven at some vertex, by restricting to the prefix ending there. Each terminal has an upper bound $L_i\le6$ on seven minus its number of still unbuilt neighbors. A record stores these bounds, terminal labels $B_i$, and sets of achievable weights for systems of disjoint paths with specified endpoints, totalled over the paths, with specified other terminals excluded. It has the exceptional set interpretation of equation (2) in that paper.

Initially keep a single edge with bounds one. At a multi-terminal touch $S$ the updated bounds for old terminals are $L_i+{\bf1}_{i\in S}$. Discard those reaching seven. The new vertex can use the minimum updated bound. Every return to a record requires the minimum bound to occur at least twice, so single touches can be handled by a switch and terminal replacement. Every move with at least two adjacent terminals is checked, using all actual label choices at touched retained terminals as in Section 3 of **extension.md**.

The finite tests below have the following implication. If no zero cycle has yet been found, we can reach a permanent pair having all six path weights or a certificate record with bounds below seven. The permanent pair itself persists until a zero cycle is found. At the end the exact quantity bounded by every surviving terminal is seven, which is impossible.

## 2. Changes to the verification

The new certificate is checked by **check6.cpp**, a standalone C++20 program. It reads the text format of Section 5 of **extension.md**, with bit $i$ representing residue $i$ for $0\le i\le5$. These are the differences from the smaller verifier.

* The new vertex label $c$ need only be tested at zero and one. Use equation (3) in **extension.md** with common shift zero and a switch supported at the new vertex. This adds any desired even residue to its label. It changes all incident edge labels by the same amount and fixes everything already built. All possible new edge labels are tested.
* The checker first confirms direct coverage of every initial edge with arbitrary vertex labels and edge label. It also confirms that for **every** pair of labels and every choice of five weights, the pair with bounds $(4,4)$ occurs up to a switch, permutation and sign. Thus any pair with both bounds at most four and at least five weights suffices by weakening the bounds and retaining just five weights. With all six weights, any positive bounds below seven suffice. This step uses only the records themselves.
* As the actual labels of touched retained terminals are chosen, the checker can already use pair witnesses independent of all remaining choices. A term involving a trivial segment is evaluated only when its label is known. The checker can relax an old exclusion only for terminal labels already known to have changed. This is valid for every completion. Every omitted extra relaxation leaves a stronger avoidance demand and its witnesses are still valid. A successful pair test at this point can discharge the rest of the branch.
* All other returns are exact matches after projecting to a subset of terminals and applying the allowed switches, permutations and optional negation of all weights. The verifier may restrict the permutations tried. In particular, orders of the terminal bounds and of the sizes of incident weight sets can be used to filter permutations. Missing a possible return cannot produce a spurious proof.

Here are details on the exact match. For a triple, switch its first label to zero and minimize the integer masks of the pairs from its first terminal by independent endpoint shifts. Store the three bounds, the two remaining labels and six masks (three unrestricted and three with one exclusion). These use $3\cdot3+2\cdot3+6\cdot6=51$ bits in a 64-bit unsigned integer. For the stored triples include ties in choosing minimizing shifts. Each test can choose any one minimizing shift. For larger records use the complete string of bounds, labels and masks, trying the same changes on the queried subset. Equality of the keys therefore implies exact agreement on every query. Hash tables use full equality tests.

All matchings are generated recursively. The checker encodes an old matching and its exclusions with one four-bit field per vertex. Zero denotes unused, fifteen denotes excluded, and other values are one plus the partner index. Before old segments are joined, their endpoint sets are checked for collisions with one another and the forbidden vertices. The tables for each touch set are computed independently of the search code.

## 3. Check results

| Quantity | Count |
|:---|---:|
| Records | 3292306 |
| Records on two terminals | 8 |
| Records on three terminals | 1123023 |
| Records on four terminals | 2131682 |
| Records on five terminals | 36624 |
| Records on six terminals | 969 |
| Moves with at least two touches | 12314212848 |
| Survive immediate zero test | 502392914 |
| Label refinements before early pair exits | 36200359724 |
| Completed refinements needing a record | 390257130 |

The move count for a record on $m$ terminals is $2(7^m-1-6m)$, from seven options per potential edge and the two normalized new labels. The refinements count includes all choices of actual labels at touched retained terminals even when early pair tests avoid their explicit enumeration. The verifier covers every required return. Together with the induction this proves the claim subject to verification of the finite computation.

## 4. Reproduction

Download [the archive](https://github.com/PythonProgrammer77/diwan-zero-cycles) with **paths6.txt.xz**, **check6.cpp**, **check-six.sh** and **six-counts.txt**. Run **bash check-six.sh**. It requires xz, sha256sum, a C++20 compiler with OpenMP, and temporary space for the 257,283,164-byte uncompressed certificate. The script checks the compressed and uncompressed digests and the verifier output. It uses four threads by default. The verification loop also works sequentially without OpenMP.

**Optional regeneration.** The discovery program uses a different canonical form and recursive search with rollback. It has no role in verifying the certificate. To regenerate the list, place **engine2.hpp** alongside **boost.cpp** and run

    g++ -std=c++20 -O3 -DK=6 -DD=7 -DCAP=3 boost.cpp -o search6
    ./search6 regenerated.txt
    sha256sum regenerated.txt

Compare with the uncompressed digest in **check-six.sh**. Three is the preferred number of terminals for projections. The program can retain more when necessary. In particular this is a finite induction over path data for arbitrary graphs, with no enumeration bound on the underlying graph order.

The companion Lean file checks the reduction of the general problem. The order-six calculation is outside Lean and is supplied for independent review.
