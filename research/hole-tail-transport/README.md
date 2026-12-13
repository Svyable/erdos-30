# Erdős #30 — actual-hole one-sided tail transport

**New:** [Complementary slot capacity and endpoint-only obstruction](COMPLEMENT-SUPPLY.md) proves a second independent capacity on actual charges and a bounded-extension obstruction to endpoint-only supply.

**Follow-up:** the aggregate packing and a stronger located-transition budget are now formalized in the same Lean module. See [LOCATED-TRANSITION.md](LOCATED-TRANSITION.md). The original report below records the first landing.

Status: PURE finite geometry (Lean); global summed corollary written and tested;
no uniform coefficient gap, asymptotic improvement, or resolution claimed.
The canonical strong integer Sidon predicate includes diagonal pair sums.
No new axioms, Mathlib imports, or conditional extremal estimate.

## Finite theorem

Let A be a genuine Sidon set of integers and x a hole outside A. For each
parent a with x+a in A+A, record its unique unordered representation
x+a=c+d. Children c=d are counted once. Distinct parents cannot share a
child: subtracting the two row identities produces a repeated Sidon sum
unless the parents coincide or x is in A.

Let P be the parent labels and C the child labels. With complete rows,
P\C consists of protected parents: each lag a-x is absent from A-A.
Indeed if a-x=u-v for u,v in A, then x+u=a+v, so a is a child.

For L>=0 define
  w(a)=(a-x-L)_+,
  K(c,d)=min((x-c)_+,w(d))+min((x-d)_+,w(c)).
Each row obeys w(a)+K(c,d) >= the sum of w over its distinct children.
The two mixed-side terms are exact cancellation charges when the children
straddle x; for same-side rows they vanish. Summing over rows and cancelling
the common labels P∩C gives

  sum_{a in P\C} w(a) + sum_rows K(c,d)
      >= sum_{c in C\P} w(c).

Lean proves this for valid finite lists of distinct parents, and separately
proves that the lags on P\C are actually missing when the enumeration is
complete. Completeness is not assumed for the transport inequality itself.
The namespace is independent of the previous conditional square-defect bridge.

## Fixed-shift packing corollary (written, checked by Python)

Fix t>0 absent from A-A, and B subset A such that b+t >= max(A)-W for
every b in B. Put x=b+t. Let O(x,L) be the child-only mass (right-hand
side above), and K(x,L) be the sum of cancellation charges. Then

  sum_{b in B} (O(b+t,L)-K(b+t,L))_+
    <= sum_{1<=d<=W, d notin A-A} (d-L)_+.

Proof: the local inequality bounds each clipped net mass by its protected
mass. Every positively weighted protected row has d=a-(b+t)>L, a missing
positive lag <= W. At fixed t these d values are distinct across all
ordered pairs (a,b): equality gives a-b=a'-b', and a-b>0, so Sidon
uniqueness identifies both marks. The diagonal a=b has zero weight.
Lean proves local transport, missingness, injectivity and zero diagonal;
the finite sum assembly above is not yet a Lean declaration.

## Controls and exact wall

- A={0,1,5,7}, x=2, L=0: protected=3, child-only=5, cancellation=2,
  so the inequality is sharp and nonzero.
- A={0,1,3}, x=2, L=0: protected=0, child-only=1, cancellation=1;
  dropping cancellation is false even for a true Sidon set.
- Keeping only the parent-0 row of the latter example falsely labels its
  realized lag -2 as missing: complete rows are essential for missingness.
- A={0,1,2}, x=3: the child 2 belongs to two parents, so the non-Sidon
  control demonstrates why ownership is necessary.

The open step is a uniform lower bound on the net transported mass at the
right short-lag scale, strong enough to contradict the near-extremal
diameter profile. Positivity in finite examples does not supply that
uniform lower bound. No claim of literature priority. The prior #69
square-defect gate remains conditional; a fixed fourth-root coefficient
gap alone does not resolve the original asymptotic problem.

## Verification

  lean -DwarningAsError=true research/hole-tail-transport/HoleTailTransport.lean
  python3 research/hole-tail-transport/replay.py
  python3 -O research/hole-tail-transport/replay.py

The CI audits nine named declarations' transitive axiom sets, with only
propext, Classical.choice, and Quot.sound allowed. No external solver
or native_decide is used.
