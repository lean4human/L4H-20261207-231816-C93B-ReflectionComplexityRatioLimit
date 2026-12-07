# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Allouche, Campbell, Li, Shallit and Stipulanti’s Conjecture 29 on the limiting ratio of reflection to factor complexity

## Original statement

    Let $A$ be a finite alphabet and let $x=(x_i)_{i\ge 0}$ be a one-sided infinite sequence over $A$. For each $n\ge 0$, let $\rho_x(n)$ be the number of distinct contiguous length-$n$ factors of $x$, and let $r_x(n)$ be the number of equivalence classes of these factors under reflection. Two factors $u,v$ are equivalent when $v=u$ or $v=u^R$, where $u^R$ is the word read in reverse order. For $n=0$ the sole factor is the empty word. The length-$n$ prefix exists for every $n$, so $\rho_x(n)>0$.
    
    The conjecture asserts that if the real limit
    $$L=\lim_{n\to\infty}\frac{r_x(n)}{\rho_x(n)}$$
    exists as $n$ tends to infinity through the nonnegative integers, then $L=\tfrac12$ or $L=1$.

## Source or original work

    Jean-Paul Allouche, John M. Campbell, Shuo Li, Jeffrey Shallit, Manon Stipulanti. The reflection complexity of sequences over finite alphabets, arXiv:2406.09302v4 (2025). DOI 10.1007/s00224-025-10234-x. §3, Conjecture 29 (p. 15). Definitions 1 and 3 and §2 give the conventions.

## Definitions and assumptions

    The alphabet is finite, the word is indexed by $\mathbb{N}$, and the ratio converges in $\mathbb{R}$ along $n\to\infty$. For every $n\ge0$, $\rho_x(n)>0$ follows from the existence of the length-$n$ prefix.
