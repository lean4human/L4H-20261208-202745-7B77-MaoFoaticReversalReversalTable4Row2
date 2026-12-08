# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mao’s Foatic Homomesy conjecture, Table 4 row 2 (reversal–reversal)

## Original statement

    Let $N\ge 1$ and let $\pi$ be any permutation of $\{1,\ldots,N\}$. Write $\operatorname{fix}_i(\pi)=[\pi(i)=i]$, where the bracket is the integer 1 when the condition holds and 0 otherwise. For the Foatic reversal–reversal action $\tau=R\circ F^{-1}\circ R\circ F$, set $f(\pi)=-\operatorname{fix}_N(\pi)$. Does the following pointwise identity hold for every such $N$ and $\pi$?
    
    $$
    \operatorname{fix}_1(\pi)-\operatorname{fix}_N(\pi)=f(\pi)-f(\tau(\pi)).
    $$

## Source or original work

    Peter Mao, Foatic Homomesy, arXiv:2610.40882v1 (2026). §7, Table 4, row 2 and caption, p. 36. Definitions 2.4 and 2.8–2.11, pp. 4–7. Lemma 4.1, Eq. (1), p. 8.

## Definitions and assumptions

    To obtain the Foata word $F(\pi)$, include singleton cycles, start each cycle at its largest label and follow the permutation, then concatenate the cycles in increasing order of their largest labels. The inverse $F^{-1}$ cuts a word before each left-to-right maximum and reads each block as a cycle. The reversal $R$ reverses positions in a one-line permutation, so $(R\pi)(i)=\pi(N+1-i)$. Apply $F$, $R$, $F^{-1}$ and $R$ in that order.
