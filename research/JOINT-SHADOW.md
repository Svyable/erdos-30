# Joint shadow transport and nonvacuity repair

Base: PR #20, 0198501c1cd97f50f921c0ee1aa77d66ab0779a2.

The previous IsSidonDiff compared zero differences a-a and b-b. It implied every two members were equal. This invalidates its use as the ordinary Sidon hypothesis even if a kernel check succeeds. The new file keeps that predicate under LegacySidonDiff, proves its degeneracy, and replaces it with uniqueness of nonzero ordered differences, equivalent to uniqueness of unordered sums (including doubles). The two-point control separates these predicates.

For an interior owner l<x<y<r of a wrap y-x=N+l-r, two distinct positive differences y-l and r-x lie strictly between the short and long differences, sum to N, and satisfy l+x+N=r+y. For configurations spanning the same fixed left cut l≤cut<x, either shadow identifies the entire configuration: equality of same-orientation shadows determines one endpoint pair, and the complement determines the other; opposite-orientation collisions contradict the cut. Thus every distinct interior configuration consumes two distinct complementary shadow differences on the same A. This does not charge that consumption against the bulk profile V, and it does not handle owners with only one interior endpoint or internal cluster owners.

Exact nonvacuity control: {0,1}. Joint configuration: A={0,1,4,10}, N=13, short=3, long=10, shadows=4,9, sums=1,14. All six positive differences are distinct. No uniform defect or coefficient improvement is claimed. No computational grid search. Lean source requires fresh exact-head kernel and axiom audit; previous CI cannot certify the corrected definition.
