# A Sidon insertion query can read any one of k independent bits

**Written theorem.** For each $k\ge1$ there is a public Sidon pool $B$
of $3k$ integers and a family of $2^k$ Sidon bases $A$ of size $k$, all
in $[1,3024k^2]$. Every insertion of one or two pool elements into a
base is Sidon. Yet the answers to $k$ fixed triple insertion queries
identify the base. A deterministic one-way protocol answering arbitrary
triple queries therefore requires at least $k$ bits in the worst case,
even with the entire table of successful pair tests supplied for free.

This complements the [finite three-point separation](SidonThreePointCompletion.lean).
Here the old positive differences are **not** part of the free data. The
bound concerns exact one-way summaries and gives no improvement to the
extremal bound in Erdős #30. This AI-assisted argument is unformalized.

## Encode

By Bertrand's postulate choose a prime $12k<p<24k$. For a tag
$t\in\{0,1,3,4,10\}$ and index $1\le i\le k$ write

$$
h_t(i)=(i^2+2tki)\bmod p,\qquad
b_t(i)=\begin{cases}
p+h_1(i)+h_3(i)-h_0(i) & t=4,\\
p+h_t(i) & t\ne4.
\end{cases}
$$

All $b_t$ lie in $[0,3p)$ and equal $h_t$ modulo $p$. The special lift
ensures $b_0(i)+b_4(i)=b_1(i)+b_3(i)$ **over the integers**. Represent
each tagged index by

$$
U(t,i)=i+2k\,b_t(i)+12kp\,t.
$$

All representatives are distinct, positive and below $126kp<3024k^2$.
Take all tags $0,1,3$ for the pool. Given a binary word, choose one
base point for each $i$, using tag 4 for a one and tag 10 for a zero.

## Rule out unintended pair collisions

Equal sums of two representatives force equal sums of indices by
reduction modulo $2k$, since index sums lie in $[2,2k]$. Subtracting
those sums and dividing by $2k$ then forces equal sums of $b$ coordinates
modulo $6p$, hence exactly. The tag sums must agree as well.

If the two tag multisets coincide, align the two pairs as
$(t,i),(u,j)$ and $(t,i'),(u,j')$. Since $i+j=i'+j'$, equality of
the $b$ sums modulo $p$ gives

$$
2(i-i')\big(i-j'+(t-u)k\big)\equiv0\pmod p.
$$

The factors in parentheses have absolute values below $p$. The second
one cannot vanish for $t\ne u$ since $|i-j'|<k$. Thus either $i=i'$
and $j=j'$, or the tags agree and the two indices were interchanged.

The only different tag multisets with the same sum are $0+4=1+3$,
as seen by listing the sums with repetition. Consequently a nontrivial
collision requires three distinct points of the pool and a tag 4 base
point. This proves the Sidon and pair-test assertions, including sums
of a point with itself.

## Decode

For query $i$ insert $U(0,i),U(1,i),U(3,i)$. A nontrivial collision
requires tag 4 at that very index by equality of index sums. Conversely
the chosen integer lift makes this collision exact whenever that point
is present. The answer is failure precisely when bit $i$ is one.

Two different words must give different one-way messages, because the
receiver can query a coordinate at which they differ. Fewer than $k$
bits in the worst case provide at most $2^k-1$ binary strings, even
allowing variable length. Sending the word itself attains the bound
on this family.
