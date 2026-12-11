# The reflected wedge ledger for Sidon sets

This is a supporting reduction for the middle-fill attack on Erdős #30. It does not improve the upper bound for arbitrary Sidon sets. No priority claim.

## Exact bridge: one gap, one pair of owners

Let \(B\) be the middle of an integer Sidon set \(A\), and let \(S\) be any set of allowed sum slots. Join distinct \(x,u\in B\) when \(x+u\in S\). If two edges \(xu,xv\) share \(x\) and \(u<v\), set \(s=x+u\) and \(d=v-u\). The two slot labels are \(s,s+d\). Conversely, a wedge starting with \(s\) at displacement \(d\) uses the unique middle pair \((u,u+d)\) with positive difference \(d\), if it exists. Only the common vertex \(x=s-u\) is free.

Thus the exact starting-slot set is
\[
 W_d=(S\cap(S-d))\cap\bigl[u+(B\setminus\{u,u+d\})\bigr].
\]
If an endpoint pair (or an endpoint–middle pair) owns \(d\), then \(W_d=\varnothing\). In particular \(W_d\) is itself a Sidon set, not an arbitrary subset of the overlapping sum slots.

Let \(\mathsf{sid}(X)\) be the maximum Sidon subset size of finite \(X\). Let \(E\) be the number of graph edges. Then
\[
 2E-|B| \ \le\ \sum_{x\in B}\binom{\deg(x)}2\
 =\ \sum_{d>0}|W_d|\
 \le\ \sum_{d\in\Delta^+(B)}\mathsf{sid}\bigl(S\cap(S-d)\bigr).
\]
The first inequality is \(\binom{k}{2}\ge k-1\) pointwise. The equality counts each wedge once; positive difference uniqueness makes \((s,d)\) identify at most one wedge. This couples overlapping slots on two cuts to the actual short-difference inventory. Replacing \(\mathsf{sid}\) by a raw slot count is a relaxation. For instance, if all positive differences between slots in \(S\) are endpoint-owned, the graph is a matching even if the raw slot count would admit more edges than \(\lfloor |B|/2\rfloor\).

## Quantitative consequence in the minimum-width saturation model

Write \(m=\sqrt N\). Assume \(|B|/m\to1\) and the pinned minimum-width saturation model's window variance law: for \(h=\lfloor tm\rfloor\) with \(t\ge1\) fixed, \(\sum_c(X_c-\bar X)^2=(1/3+o(1))m^2\). Here \(X_c=|B\cap[c,c+h-1]|\), with windows extended by zeros so reflection about \(M=N+1\) permutes them. The standard variance transfer uses endpoint-internal difference density \((1-s)_+\) and negligible additional holes and cross-differences on the microscopic scale; the variance law is an explicit hypothesis here, not an assertion for every near-extremal set.

If the window reflection is \(J(c)=M+1-h-c\), then
\[
 \sum_c X_c X_{J(c)}
 =\sum_{x,y\in B}(h-|x+y-M|)_+
 \ge (t^2-1/3-o(1))m^2 .
\]
The inequality is the variance bound applied to the reflected covariance, or follows by expanding the square of \(X_c+X_{J(c)}-2\bar X\). A represented sum has at most two ordered representations. The \(K\) distinct represented sums in \(|s-M|<h\) have total triangular weight at most \(Kh-\lfloor K^2/4\rfloor\), by choosing the \(K\) nearest integer offsets to zero. Writing \(\kappa=K/m\) therefore gives \(\kappa\ge 2t-\sqrt{2t^2+2/3}-o(1)\). Diagonal sums account for only \(O(\sqrt m)\) of these slots: their marks lie in an interval of length \(O(m)\), and their distinct positive differences obey the ordinary difference-count bound. Thus \(E\ge K-o(m)\).

At \(t=3/2\), the identity forces at least
\[
 \bigl(5-2\sqrt{31/6}-o(1)\bigr)m
\]
shared-vertex wedges, about \(0.454m\), using differences at most \(3m\). An averaged slot-count argument cannot see this requirement. The open step is a competing upper bound on this wedge ledger with the actual endpoint mask removed. No contradiction, nor a uniform result beyond the pinned model, is asserted.

## Checks

The adjacent Lean module proves the three exact structural assertions: translated ownership, exclusion of endpoint-owned gaps, and the Sidon property of the translated wedge starts. The degree sum and limiting consequence above are written proofs. Run the local Lean checker on the module and the JavaScript replay on the exact finite ledger. The replay enumerates 67,959 tested configurations with 14,223 wedges, 593,091 displacement-owner checks, and 205,524 endpoint-owned exclusions.

Reproduce from the repository root:

```sh
lean -DwarningAsError=true research/reflected-wedge/ReflectedWedge.lean
node research/reflected-wedge/replay.mjs
```

Verified with Lean v4.35.0-rc2. The three declarations report only `propext` and `Quot.sound`.
