# Counting coordinate line matchings at a fixed coverage fraction

## Original statement

For each fixed integer $q\ge 2$ and real $0<\theta<1$, let $K_{q,\theta}(d)$ count matchings of exactly $\lfloor\theta q^{d-1}\rfloor$ coordinate lines in $[q]^d$. Then $\log K_{q,\theta}(d)/(q^d\log d)\to\theta/q$ as $d\to\infty$.

## Source or original work

Guo, Kuang and Wang give the estimate after Corollary 1.6 and prove it at the end of Appendix B.

## Definitions and assumptions

A line has one free coordinate taking all $q$ values. A matching is an unordered set of pairwise disjoint lines. Uncovered vertices are allowed. The logarithm is natural.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On some problems of subcube partitions

https://arxiv.org/pdf/2612.06977v1

File SHA-256: 7910b2d62731cc1805027b4c153c29045c5f75af0f08e5a6210fd5f400b5b1cb

p. 5, after Corollary 1.6, fixed coverage

Let $0<\theta<1$ be fixed. The number $K_{q,\theta}(d)$ of matchings formed by $\lfloor\theta q^{d-1}\rfloor$ coordinate lines satisfies $\log K_{q,\theta}(d)=(\theta/q+o(1))q^d\log d$.
