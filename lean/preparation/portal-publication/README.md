# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The white region conjecture for the operational ordering of mutually unbiased qubit observables

## Original statement

    Let $t,\theta$ be real with $1/\sqrt{2}<t\le 1$ and $0\le\theta\le\pi/2$. For the standard axes $\mathbf x,\mathbf y,\mathbf z$ of $\mathbb{R}^3$, consider the pairs
    $$
    A=(A^{\mathbf x},A^{\mathbf y}),\qquad
    B_t(\theta)=\bigl(A^{t\mathbf x},A^{t(\mathbf y\cos\theta+\mathbf z\sin\theta)}\bigr).
    $$
    
    A parameter pair is in the white region of Figure Four when it lies outside the blue region, so that
    $$
    \cos\theta < \frac{1}{t}-1+\sqrt{2-\frac{1}{t^2}}.
    $$
    and the central plane test gives no counterexample. In terms of the unit normal $n=(n_x,n_y,n_z)$ to a plane through the center of the Bloch ball, set $d(n)=1-n_y^2-n_z^2$. The latter condition is that for every such unit normal,
    $$
    \frac{2}{n_y^2+1}-1\le d(n)
    \quad\Longrightarrow\quad
    \frac{2}{t^2(n_y\cos\theta+n_z\sin\theta)^2+1}-\frac{1}{t^2}\le d(n).
    $$
    The two weak inequalities express compatibility of $A$ and $B_t(\theta)$, respectively, on the states of the corresponding central Bloch disk.
    
    The conjecture asserts that for every parameter pair in this white region, $B_t(\theta)\preceq_{\mathrm{inc}} A$. In full, for every set $S_0$ of qubit states, if $A$ is $S_0$-compatible, then $B_t(\theta)$ is $S_0$-compatible.

## Source or original work

    Kensei Torii, Ryo Takakura and Ryotaro Imamura. Comparing quantum incompatibility of device sets from an operational perspective. Physical Review A, volume 112, article 062228 (2025). January 2026 arXiv revision. Section Four, subsection B, page twelve, the conjecture in the right column following the discussion of Figure Four. The parameter range and the blue region criterion are on page eleven, and Table One is on page thirteen.

## Definitions and assumptions

    For $\|\mathbf v\|\le 1$, the binary unbiased observable $A^{\mathbf v}$ has effects
    $$
    A^{\mathbf v}(a)=\frac{I+a\,\mathbf v\cdot\boldsymbol{\sigma}}{2},
    \qquad a\in\{-1,+1\},
    $$
    where $\boldsymbol{\sigma}=(\sigma_x,\sigma_y,\sigma_z)$ is the ordered triple of Pauli matrices. The qubit states are positive semidefinite complex $2\times2$ matrices of trace one.
    
    A pair $D=(D_1,D_2)$ is $S_0$-compatible if there are positive semidefinite effects $G_{ab}$ indexed by $a,b\in\{-1,+1\}$ with $\sum_{a,b}G_{ab}=I$. Define $M_1(a)=\sum_b G_{ab}$ and $M_2(a)=\sum_b G_{ba}$. The effects must satisfy
    $$
    \operatorname{tr}\bigl(\rho M_i(a)\bigr)=\operatorname{tr}\bigl(\rho D_i(a)\bigr)
    \qquad(\rho\in S_0,\ i\in\{1,2\},\ a\in\{-1,+1\}).
    $$
    Each compatibility assertion allows its own joint measurement.
