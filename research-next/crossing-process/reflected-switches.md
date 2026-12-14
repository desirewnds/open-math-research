# Reflected factorizations and the scope of the switch law

Theorem 9 and Corollary 10 give the full proof. A witness is one pair of integers $(P,s)$ consisting of an inner product and its factor sum. With $b,c,t$ fixed and a sufficiently large terminal parameter, the smallest eligible outer factor can change at most once during activity at width $t h(n)$. Before and after a change the outer pairs are $(n,b(n+k))$ and $(n+k,bn)$. The second reaches the target at $n+1$ exactly when $k\ge b+1+c$. [Proof, counting constants and sampling conventions](reflected-switches.tex) · [Complete manuscript](crossing-process.pdf)

## Two different sampling probabilities

- Sample the distinct witnesses active at their terminal parameter in a fixed macroscopic block, giving one vote to each pair. For $b=5,c=30$, the limiting fraction whose outer factor changes during that active interval is $2/13$.
- Sample triples $(a,P,s)$ where the same witness covers both $a$ and $a+\lfloor rt h(a)/(2\sqrt b)\rfloor$. For $b=5$ and each fixed $1/3\le r<1$, the limiting fraction whose outer factor changes between those observations is $1/13$. At $r=0$ both observations coincide. A class distribution conditional on a change between observations is defined in the limit for $0<r<1$.

For arbitrary fixed nonsquare $b\ge2$, the switch fraction and the two-time formula appear in Section 5. The proof counts the one free outer offset at a switch, weights the congruence classes, removes duplicate orientations and then weights by the number of allowable observation positions. [Section 5](reflected-switches.tex)

## Counterexamples retained in review

For $b=5,c=0,t=30$, the inner factors $45,56$ give $(P,s)=(2520,101)$. The active parameters are exactly $17,\ldots,21$. Their smallest outer factors are $18,18,20,20,21$. The factor pairs are $18\cdot140$, $20\cdot126$ and $21\cdot120$. This is a finite witness with two changes. The strict old target fails at $16$. At $22$ even the largest eligible-divisor sum is $24+105=129<132$. The common width condition holds because $h(n)>1$ at these five sites and $R(17)+30>101$. The full proof states the eventual hypothesis in both directions of the reflection classification. [Integer check](check_switches.py)

At a switch center the old outer factor equals $n$. More generally it is $A\ge n$, and the guaranteed upper bound for the shorter reduced denominator is $\sqrt A$. There are arbitrarily large observations with both denominators above $\sqrt n$. Take $b=2,c=0$, $w^2-2p^2=2$, and $n=p^2-1$. The outer pair $(p^2,2p^2+1)$ has inner factors $p(w-1),p(w+1)$. Both reduced denominators equal $p$ and the excess stays below $3\sqrt2$. Multiplying $w+p\sqrt2=10+7\sqrt2$ repeatedly by $3+2\sqrt2$ gives an infinite family. [Derivation](reflected-switches.tex) · [Twelve finite instances](check_switches.py)

Regularity of the denominator bands also matters. Removing the countable set of all attainable numbers $\log d/\log X$ from a positive-length interval preserves its Lebesgue measure and removes every observation. The two-time covariance is stated for fixed intervals, and the endpoint measure theorem uses sets with boundary of limiting measure zero. [Scope of the covariance](endpoint-pairs.tex)

## Verification

Fresh AI contexts derived the switch calculation and reviewed its arithmetic, independent of the context that assembled the manuscript. A separate referee supplied the two-switch example, the Pell denominator counterexample and the zero-lag conditioning correction. The four claims above have their corrected ranges in the manuscript. Computational replay uses exact integer and rational arithmetic except for the separately labeled midpoint check of the placement integral. Human peer review and priority confirmation remain open. [Verification transcript](checks.txt)
