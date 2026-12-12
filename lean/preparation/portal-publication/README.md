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
    For each positive integer shift $k$, characterize the collision set under the paper's nonnegative shift convention.
    $$
    C(k)=\{x\in\mathbb N_0:x\in W\text{ and }x+k\in W\}.
    $$
    
    Let $q=\prod_{i=1}^{t}\operatorname{den}(\alpha_i)$, where the denominator is taken in lowest terms, and let $d=w_q$. Prove that for every positive integer $k$ and every nonnegative integer $x$, membership $x\in C(k)$ holds exactly when there are $0\le r,s<q$ such that, with $a=w_r$ and $b=w_s$, the corresponding row holds:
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

## Source attribution

Authors: Urban Larsson, Hikaru Manabe

Location: Section Seven, Question Twenty, third part, characterization request on page nineteen. The collision set is introduced on page eighteen and bracket expressions are defined in Section One on page four.

Larsson and Manabe introduced the definitions and posed the characterization question. The Trureturing proof of the neighboring rationality question constructs the affine recurrence used to formulate the finite residue criterion.

Previous manuscript commit: `76876c07087cf0850ae694eee8c2f97f6a3c4bc9`

## 中文题面

给定有限括号表达式，记
$$
w_n=\sum_{i=1}^{t}c_i\lfloor n\alpha_i\rfloor,\qquad W=\{w_n:n\in\mathbb N_0\}.
$$
对每个正整数移位 $k$，按原文的非负移位约定刻画碰撞集合。
$$
C(k)=\{x\in\mathbb N_0:x\in W\text{ 且 }x+k\in W\}.
$$

令 $q=\prod_{i=1}^{t}\operatorname{den}(\alpha_i)$，其中分母取最简分数的分母，并令 $d=w_q$。证明对任意正整数 $k$ 和任意非负整数 $x$，$x\in C(k)$ 当且仅当存在 $0\le r,s<q$，使得令 $a=w_r$、$b=w_s$ 后，相应一行的条件成立。
$$
\begin{cases}
d\mid b-a-k,\quad d\mid x-a,\quad x\ge\max(a,b-k) & d>0,\\
d\mid b-a-k,\quad d\mid x-a,\quad x\le\min(a,b-k) & d<0,\\
k=b-a,\quad x=a & d=0.
\end{cases}
$$

## Mathematical value

Determine the complete set of nonnegative collision values for every positive shift using finitely many residue pairs computed from the input expression.

## 中文价值说明

用从输入表达式计算出的有限余数对，确定每个正移位下完整的非负碰撞值集合。
