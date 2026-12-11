# Exact tent correction — relaxed moment target

Base: 4d90c5f35cfd7dac206ccf765fff9be663611449. Research branch only.
Lean v4.35.0-rc2; Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.

## Claim (written conditional argument, not full Lean certification)

Let A be a Sidon subset of [1,N], k=|A|>=2, x=(k-sqrt(N))/N^(1/4),
m=floor(k/2), c=2sqrt(2)/3. For positive integer q, let h_1,...,h_m
be the first missing positive multiples indices (qh_i not in A-A).
Write S=sum_i h_i^2, M=q^3 S/N^2. For fixed integer Q>=1, if
1<=q<=Q and M<=1/12+1/(400Q), then for sufficiently large N depending
only on Q, x<=c-1/(1000Q).

Thus it suffices to find such a q for each near-ceiling set, e.g.
x>=c-1/(1000Q). Below this regime the conclusion already holds.
The moment target is weaker than the previous strict deficit below 1/12.
No existence of q is proved. This is an upper-bound refinement, not
the full Erdos #30 conjecture.

## Exact discrete identity

Source of the starting convolution argument: Fang, Hexagon 2612.01079v1,
Theorems 2.4–2.5, proof and equation (2.5), pp. 5–7,
https://hexagonmath.org/2612.01079v1 (human verification not claimed).
We derive the following refinement independently.

Let T be a positive integer and f(j)=max(0,1-|j|/T) on Z.
J=sum f(j)^2=(2T^2+1)/(3T), L(h)=sum f(j)f(j+h),
D(h)=J-L(h). Let g(j)=f(j+1)-f(j). It equals +1/T on [-T,-1],
-1/T on [0,T-1], zero elsewhere. For 0<=d<=T, counting overlap
of these two blocks gives sum_j g(j)g(j+d)=(2T-3d)/T^2:
two same-sign overlaps of length T-d and one opposite-sign overlap
of length d. Telescoping the shift, then expanding its squared norm,
for 0<=h<=T gives

  D(h)=1/2 ||sum_{i=0}^{h-1} g(.+i)||^2
      =h/T + sum_{d=1}^{h-1}(h-d)(2T-3d)/T^2
      =h^2/T - h(h^2-1)/(2T^2).

For h>=T and T>=2, D(h)<=J<=3T/4 because L(h)>=0.

## Uniform envelope

For T>=6Q and h>=1:

  D(h) <= (1-1/(8Q)) h^2/T + T/(72 Q^3).        (E)

If h<T/(3Q), the quadratic upper bound suffices since
h^2/(8QT)<=T/(72Q^3).
If T/(3Q)<=h<=T, h>=2 and
(h^2-1)/(2hT)>=3h/(8T)>=1/(8Q).
If h>=T, use D(h)<=3T/4 and (1-1/(8Q))>=7/8.
These cases exhaust all h. The bound includes h=0 trivially.

## Convolution and normalization

In each residue class mod q use quotient coordinates and convolve with f.
Each support has at most ceil(N/q)+2T-2 sites. The sum of the
squared norms is at least k^2 T^2/(N+2qT) by Cauchy–Schwarz across
sites and residue classes. Distinct positive differences imply
sum of the squared norms <= T^2+(k-1)J-2 sum_i L(h_i)
= T^2+(k-1-2m)J+2 sum_i D(h_i) <= T^2+2 sum_i D(h_i).
Here sum over h>=1 of 2L(h) = T^2-J since sum f=T.
Thus k^2 <= (N+2qT)(1+2 sum_i D(h_i)/T^2).
Taking square roots and AM-GM (both factors positive) yields
k-sqrt(N) <= qT/sqrt(N)+sqrt(N) sum_i D(h_i)/T^2.

Set t=qT/N^(3/4), use (E), m<=sqrt(N) (elementary difference count),
and normalize:

  x <= t + (1-1/(8Q)) M/t^3 + 1/(72 Q^2 t).    (F)

Choose T=ceil(N^(3/4)/(q sqrt(2))). For sufficiently large N
uniformly in q<=Q, T>=6Q and sqrt(2)/2<=t<=sqrt(2)/2+1/(1000Q).
The moment hypothesis gives
(1-1/(8Q))M <= 1/12-19/(2400Q).
Since M>=0, substitute the lower t into the two positive terms of (F)
and its upper t into the first term. With s=sqrt(2),

  x <= 2s/3 + 1/(1000Q) - 19s/(1200Q) + s/(72Q^2)
    <= 2s/3 + 1/(1000Q) - 7s/(3600Q)
    <= 2s/3 - 1/(1000Q),

using Q>=1 and s>=6/5. The coefficient saving is therefore explicit.

## Alternative frontier: a single missing-count threshold

For q=1 no upper bound on the distant missing indices is necessary.
Let T=ceil(N^(3/4)/2), H=floor(N^(3/4)/4). It suffices to show that
at least ceil(m/2) of the first m missing positive differences are <=H.
Equivalently the missing count in [1,H] is at least ceil(m/2).
For h<=H<=T/2 the exact loss satisfies D(h)/T<=3/16+1/(4T^2):
z^2-z^3/2 is increasing on [0,1/2], and z/(2T^2)<=1/(4T^2).
For every h, D(h)/T<=2/3+1/(3T^2). At least half of the m
terms obey the smaller bound. Consequently their mean is at most
41/96+7/(24T^2)<=43/100 for T>=10. With t=T/N^(3/4), the same
convolution estimate gives x<=t+(m/sqrt(N))*(43/100)/t.
For all sufficiently large N, 1/2<=t<=501/1000 and m/sqrt(N)<=51/100.
The latter follows without the moment assumption: dropping all missing
terms gives k^2<=(N+2T)(1+k/T) and k<=2sqrt(N), hence limsup k/sqrt(N)<=1.
Thus x<=501/1000+2*(51/100)*(43/100)=2349/2500=0.9396<0.94<c.

This supplies an alternative concrete frontier: exclude a near-ceiling
Sidon set having fewer than ceil(floor(k/2)/2) missing positive distances
in the initial quarter-scale window. The proof needs only a count,
not control of any tail moments. Neither existence premise is proved;
the count and moment routes are alternative sufficient conditions,
not claimed equivalent. This is a written argument, not Lean-certified.

## Remaining frontier

Prove bounded-modulus existence of M<=1/12+1/(400Q) for all near-ceiling
Sidon sets; not for arbitrary Singer cuts. Alternatively use the
unrelaxed exact loss profile directly. Weak endpoint ownership,
average caps, and finite regressions do not prove this. Exact
autocorrelation and convolution summations still require Lean
formalization. The scalar file isolates their algebraic consequences
and does not import or certify those combinatorial hypotheses.

## Evidence

python3 research/fang-owner-mask/exact_tent_replay.py
Observed exit 0: PASS exact identity: 4752 cases; envelope: 98160 cases;
scalar constants Q=1..1000. The integer replay is finite, not a proof.
It tests T=1..96, h=0..2T+2; envelope for 1<=Q<=floor(T/6).

Lean command (pinned mathlib checkout):
lake env lean -DwarningAsError=true research/fang-owner-mask/ExactTentGap.lean
The direct standalone invocation used the pinned Mathlib cache and pinned
Lean executable with `-DwarningAsError=true` (equivalent warning policy;
this research file is not a Lake default target). First run exited 1:
deprecated import and unused hypothesis. All three axiom reports were
standard-only. Repaired both diagnostics, reran the exact changed file:
exit 0, no diagnostics, and the following axiom audit:

    'ExactTentGap.correction' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ExactTentGap.moment_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
    'ExactTentGap.finish' depends on axioms: [propext, Classical.choice, Quot.sound]

These three scalar lemmas are Lean-checked under their explicit premises.
No Lake full build or independent kernel replay was run. The discrete sum
identity, Sidon convolution bridge, initial-window criterion and uniform
moment/count existence premises are not yet formalized end-to-end.
