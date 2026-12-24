# Polynomial-size reflected Sidon graph repair

This is a strengthening of the graph universality construction in
`ReflectedGraph.lean`. It concerns the specified reflected-repair variant,
not the asymptotic Sidon cardinality conjecture (Erdős #30).

## Compression theorem

For a finite family of N old marks represented by vectors in {-1,0,1}^d,
let F contain every nonzero difference of two signed pair sums of vectors.
There are at most (2N)^4 such forms. Put B=(2N)^4+1.

Assign the coordinate weights w_j in order. A form whose last nonzero
coefficient is at j is already determined except for w_j. It excludes at
most one integer choice (the root of a nonconstant linear equation).
There are at most |F|<B prohibited values, so choose the smallest available
positive integer at most B. Earlier forms remain nonzero and later forms
have not yet been constrained. This constructs an integer projection
preserving every signed pair-sum relation in both directions: zero forms
always give zero, and nonzero forms never do.

The integer magnitude is at most dB. The actual graph vectors have at most
three nonzero coordinates, so the same construction even gives 3B.
The number of old marks is N=|V|+2|E| and d=|V|+|E|. Both the number of
constraints and magnitudes are polynomial in the graph size.

## Exact decision reduction

Let I be the private marks corresponding to the two auxiliary labels of
each edge. The original integer radix embedding is Sidon, is disjoint
from its negative, and adding one reflected mark alone is safe. The
compression preserves all signed relations, so these properties persist.

For every retained set J, the compressed repair is Sidon iff at most one
private mark is retained and the deleted vertex marks cover every edge.
Consequently, for every nonnegative integer t, a repair deleting at most
2|E|-1+t old marks exists iff the graph has a vertex cover of size at most
t. The input graph need not come with a minimum cover.

This gives a written polynomial-time reduction from Vertex Cover even
when the input integers are represented in unary. The repair decision
problem is in NP: given retained labels, check all unordered pair sums,
including repeated summands. Thus the promised subclass (old set Sidon,
individual reflections safe and disjoint) is strongly NP-hard; the
corresponding decision language is strongly NP-complete. The Lean theorem
states the finite graph-to-repair decision equivalence with polynomial
coordinate bounds, not a formal complexity-class definition or reduction
time theorem. The greedy algorithm above provides the separate written
constructive complexity argument.

## Verification

`check_compression.py` independently implements the greedy construction,
enumerates all nonempty labelled graphs on two through four vertices,
checks all signed pair-sum vectors and all retained-label subsets, and
rejects malformed controls. It uses integer arithmetic and no assertions,
solvers or random choices.

Related background: Babai and Sós, *Sidon Sets in Groups and Induced
Subgraphs of Cayley Graphs*, European Journal of Combinatorics 6 (1985),
101–114, DOI 10.1016/S0195-6698(85)80001-9. That graph-embedding result
addresses induced Cayley subgraphs, not the reflected-repair deletion
tariff here. Radix reductions from Vertex Cover to Subset Sum are
classical. Priority of the exact present construction is not independently
established.
