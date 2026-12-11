# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Shift collisions of finite bracket expressions

## Original statement

    For a finite bracket expression, write
    $$
    w_n=\sum_{i=1}^{t}c_i\lfloor n\alpha_i\rfloor,\qquad W=\{w_n:n\in\mathbb N_0\}.
    $$
    For each positive integer shift $k$, characterize the overlap of the integer image with its shift,
    $$
    C(k)=\{x\in\mathbb Z:x\in W\text{ and }x+k\in W\}.
    $$
    The paper's nonnegative shift convention takes the nonnegative part of this overlap.
    
    Let $q=\prod_{i=1}^{t}\operatorname{den}(\alpha_i)$, where the denominator is taken in lowest terms, and let $d=w_q$. Prove that for every positive integer $k$ and every integer $x$, membership $x\in C(k)$ holds exactly when there are $0\le r,s<q$ such that, with $a=w_r$ and $b=w_s$, the corresponding row holds:
    $$
    \begin{cases}
    d\mid b-a-k,\quad d\mid x-a,\quad x\ge\max(a,b-k) & \text{if }d>0,\\
    d\mid b-a-k,\quad d\mid x-a,\quad x\le\min(a,b-k) & \text{if }d<0,\\
    k=b-a,\quad x=a & \text{if }d=0.
    \end{cases}
    $$

## Source or original work

    Urban Larsson and Hikaru Manabe, Additive Subtraction Games, arXiv version two, 2026. Section Seven, Question Twenty, third part, characterization request on page nineteen. The collision set is introduced on page eighteen and bracket expressions are defined in Section One on page four.

## Definitions and assumptions

    The number $t$ of terms is any nonnegative integer. For each $1\le i\le t$, take any $c_i\in\mathbb Z$ and any $\alpha_i\in\mathbb Q_{>0}$. The sequence and residue indices are nonnegative integers. The empty sum is zero and the empty product is one.
