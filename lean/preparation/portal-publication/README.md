# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Consistency of all smaller ordinal types in two-color partitions of the second uncountable ordinal

## Original statement

    Is it consistent with ZFC that
    \[
    \forall\alpha<\omega_2,\qquad \omega_2\to(\alpha)^2_2\,?
    \]
    That is, can a single model of ZFC satisfy the following for every ordinal $\alpha<\omega_2$ in that model? Every coloring of the unordered pairs from $\omega_2$ with two colors has a monochromatic subset of order type exactly $\alpha$ in the inherited ordinal order.

## Source or original work

    Some of Paul’s Favorite Problems, Budapest conference booklet, July 1999, Set Theory, item 7.86. Indexed as Erdős Problems no. 1170. Erdős and Hajnal stated the full-range question with the generalized continuum hypothesis in their 1974 paper, printed page 272.

## Definitions and assumptions

    The ordinal $\omega_2$ is the second uncountable initial ordinal of the witness model, and $[\omega_2]^2$ denotes its two-element subsets. The ordinals, colorings, subsets, and order isomorphisms in the partition statement are all interpreted in that model. The booklet asks for consistency with the partition sentence. Its wording gives no separate metatheoretic antecedent or generalized continuum hypothesis.
    
    Here are the two asymmetric bounds recorded alongside the question. In $\omega_2\to(\beta,\alpha)^2$, the two alternatives are a color-zero subset of order type $\beta$ and a color-one subset of order type $\alpha$.
    
    - Laver obtained the consistency of $\omega_2\to(\omega_1\cdot2+1,\alpha)^2$ for every $\alpha<\omega_2$.
    - Foreman and Hajnal obtained the consistency of $\omega_2\to(\omega_1^2+1,\alpha)^2$ for every $\alpha<\omega_2$. Their theorem uses the continuum hypothesis and an $\omega_1$-dense ideal on $\omega_1$ at this cardinal.
    
    These give diagonal relations through the respective fixed first-color bounds, inclusive, by restricting the color-zero subset to the requested order type. The question quantifies over all strictly smaller ordinals, including those above both bounds.
