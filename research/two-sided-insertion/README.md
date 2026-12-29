# Two-sided insertion obstruction and punctured constructions

**Scope:** finite theorems and a conditional upper-bound bridge. No
unconditional improvement to Erdős #30, proof of unbounded surplus,
or historical priority claim. The prior head 26e4bfbbf389928080b79ee8712f12711e585dbd
passed all eight exact-head GitHub workflows, including 49148009698.
This is new proof source and must independently pass its own audit.

## Shared finite mechanism

Let A be an actual Sidon set in an additive cancellative commutative
monoid, z not in A, and T(z)={t in A : z+t=u+v for some u,v in A}.
Each old summand u is in the witness pair of at most one target t.
Indeed z+t=u+v and z+s=u+w give t+w=s+v. Sidon uniqueness either
gives t=s or forces t=v and z=u, impossible. This also handles
repeated old summands, without any zero-difference loophole.

If B subset A and B union {z} is Sidon, each blocked target that
survives in B must lose an old summand. Choose such a summand for
each surviving target. The uniqueness just proved makes this map
injective into A minus B. Deleted targets cost at most |A minus B|
as well. Thus

    |T(z)| <= 2 |A minus B|.

For a perfect difference set in an additive group, every u in A
is in an old summand pair of some blocked target: represent z-u
as a nonzero old difference, giving z+t=u+v. Each target has only
one unordered pair of old summands, so |A| <= 2|T(z)|. Consequently

    |A| <= 4 |A minus B|.

This is a universal obstruction to cheap fresh *modular* insertion
after deleting marks from a perfect difference set. It does not
apply automatically to a cut viewed only as an integer Sidon set.
The latter may have lost modular wrap collisions. The classical
perfect-difference construction is credited to Singer; no claim
that the insertion estimate is historically new.

## Upper-side transport to actual wrapped slots

Use the previous verified rank module on actual A and endpoint
subsets X,Y, ordered left to right, balanced of size m. Choose
anchors a,b with a<=x, y<=b, a<=b. Wrapped slots d=x-a+b-y.
An externally realized slot has actual owner p<q with p+d=q,
so for virtual z=x+(b-a),

    z+p=q+y.

If z is fresh, this is a blocked target for z. For fixed z and
p at most two ordered pairs (q,y) give the old sum; the color-
separated variant (q outside Y) has at most one. Thus if a common
surviving B subset A allows *each* virtual insertion separately
(no assumption of simultaneous Sidonicity of all inserted marks),

    E <= 4 |X| |A minus B|,

where E is the exact externalOwned slot set from Rank.lean.
The direct finite combination is

    m^2 <= 4 F + 16 m r + m + 18,

where F counts missing positive lags in a window containing all
wrapped slots, r=|A minus B|. The choice b=N+1,a=1 for A subset
[1,N] makes the virtual translates fresh.

The isolated 4.36 bridge RepairRenewal.lean identifies the prior
0.94 certificate exactly. With q=N^(1/4), H=floor(M/2),
M=floor(sqrt(2)*N^(3/4)), N>=10^7, all the endpoint/freshness/
common repair assumptions, and

    16 m r + q^2/25 + m + 18 <= m^2,

one obtains |A| <= sqrt(N)+0.94*N^(1/4)+3.
In particular, if m~q/sqrt(2) along a violating sequence with the
required endpoint profile, r >= (23/400-o(1))*m. That is a lower
bound for any common repair, NOT an upper bound on such a repair
or a proof of endpoint-profile extraction. The missing step is
a uniform construction or upper bound for a common repair under
small actual Gram slack, or another way to price these conflicts.
No assertion that this step follows from weak profile convergence.

## Lower side: exact punctured Singer search

scan.cpp scans unit dilates of a trace-zero Singer set from the
existing independent checker; for each r=0..6 maximize the cyclic
arc of r+1 consecutive gaps. Remove its r interior marks and cut
at the arc. All retained differences are checked by scan.py.
For primes 401,499,601 the entire half-orbit is searched (reflection
symmetry); for 1009,1601 we sample 40,000 evenly spaced positions
of the half-orbit, retaining only units. Thus the large-prime
results are not claims of orbit optima. See scan-results.txt.

* q=601, modulus 361803, unit 30263, gap index 339, r=3:
  599 marks in [1,347029], surplus >9 (approximately 9.9083).
* q=1601, modulus 2564803, unit 509723, gap index 686, r=4:
  1598 marks in [1,2520916], surplus >10 (approximately 10.2607).
  The actual marks are in witness-1601.txt. The strict bound is
  exact, since 1588^2=2521744>2520916.

This extends our finite construction exploration. Neither a sampled
search nor its exact witness verification proves unbounded excess,
and these finite instances are computational rather than kernel-
checked. The modular insertion obstruction warns against cheap
one-point relocation while retaining the same perfect modulus; it
does not eliminate integer-only rearrangements.

## Audit

Insertion.lean and WrapRepair.lean: 9+3 named strict local Lean
4.35.0-rc2 declarations, standard axioms only, exit 0.
All 12 also passed strict local 4.36.0 compilation in the pinned donor.
RepairRenewal.lean adds the one-declaration 4.36.0 isolated bridge,
strict local exit 0 with standard axioms only.
Both Python modes pass 7142 integer repair cases, 6883 perfect
modular repair cases, 272 common wrap repairs including 24
positive external-slot seeds, and both fixed large witnesses.
The checker explicitly separates integer and modular insertion.
The full expensive scan is optional; the normal CI replays the
fixed witnesses. No merge, Palomar, FC, or external submission.
