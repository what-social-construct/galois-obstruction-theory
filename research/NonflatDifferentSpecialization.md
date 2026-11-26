# Noether different under nonflat specialization

The following finite free algebra has split étale generic fiber and a non-Gorenstein closed fiber. Under specialization to the thickening cut out by $t^3$, the extended Noether different is zero and the different computed after base change is nonzero.

Let $B=\mathbb F_2[t]_{(t)}$, let $K=\operatorname{Frac}(B)$, and write $e_0,\ldots,e_4$ for the coordinate idempotents of $K^5$. Let $A\subset K^5$ be the $B$-span of

$$
1,\qquad x=t^4e_1,\qquad y=t^4e_2,\qquad z=t^4e_3,\qquad
u=t^2(1-e_4)+t^3(e_1+e_2).
$$

These vectors are a $K$-basis of $K^5$ and a $B$-basis of $A$. The products of distinct members of $\{x,y,z\}$ are zero, and each squares to $t^4$ times itself. The remaining products are

$$
ux=(t^2+t^3)x,\qquad uy=(t^2+t^3)y,\qquad uz=t^2z,\qquad
u^2=t^2u+(t+t^2)(x+y).
$$

Thus $A$ is a finite free $B$-algebra. Its closed fiber has square-zero maximal ideal spanned by $x,y,z,u$. This ideal is its four-dimensional socle, so the closed fiber is non-Gorenstein.

## Integral diagonal annihilator

Write $C=A\otimes_B A$ and $J=\ker(\mu\colon C\to A)$ for the kernel of multiplication. The Noether different is $\mathfrak D_{A/B}=\mu(\operatorname{Ann}_C J)$. [Stacks Project, §49.6](https://stacks.math.columbia.edu/tag/0BVK)

After inverting $t$, $J$ is the off-diagonal factor of $K^5\otimes_K K^5$. Since $C$ is free over $B$, $\operatorname{Ann}_C J$ is the intersection of $C$ with the span of $e_i\otimes e_i$ in the generic fiber. Write an element of this span as $\sum_i d_i e_i\otimes e_i$. In the chosen basis,

$$
e_0=t^{-2}u+t^{-4}\bigl((1+t)(x+y)+z\bigr),\qquad
e_4=1+t^{-2}u+t^{-3}(x+y).
$$

The $x\otimes z$ coefficient is $t^{-8}(1+t)d_0$. Its integrality gives $d_0\in t^8B$, since $1+t$ is a unit of $B$. The $x\otimes y$ coefficient is $t^{-8}(1+t)^2d_0+t^{-6}d_4$, so $d_4\in t^6B$. Now the coefficients of $x\otimes x$, $y\otimes y$, and $z\otimes z$ give $d_1,d_2,d_3\in t^8B$. These bounds are sufficient because $t^4e_i\in A$ for $0\le i\le 3$ and $t^3e_4\in A$. Hence an integral basis of $\operatorname{Ann}_C J$ is

$$
(t^4e_i)\otimes (t^4e_i)\quad (0\le i\le 3),\qquad
(t^3e_4)\otimes (t^3e_4).
$$

Multiplication maps this basis to $t^8e_i$ for $0\le i\le 3$ and $t^6e_4$. All these elements belong to $t^3A$ by the displayed coordinate formulas. In particular, $\mathfrak D_{A/B}\subseteq t^3A$.

## Different on the thickening

Set $S=B/(t^3)$ and $A_3=A\otimes_B S$. Use the same symbols for images in $A_3$, put $w=x+y$, and take all tensors over $S$. Consider

$$
\xi=w\otimes u+u\otimes w+t(u\otimes u)+t^2(w\otimes1+1\otimes w).
$$

The differences $a\otimes1-1\otimes a$ for $a=x,y,z,u$ generate the diagonal ideal of $A_3\otimes_S A_3$. For any $a\in\{x,y,z\}$, multiplying the first symmetric pair and the last term in $\xi$ by the difference each gives $t^2(w\otimes a+a\otimes w)$. The middle term gives zero. For $a=u$, the first pair gives zero, and the middle and last terms each give $t^2(w\otimes u+u\otimes w)$. These equal contributions cancel in characteristic two. Thus $\xi$ belongs to the specialized diagonal annihilator.

Multiplication sends $\xi$ to $tu^2=t^2w$. This is nonzero by the free $S$-basis of $A_3$. Consequently

$$
\mathfrak D_{A/B}A_3=0\subsetneq\mathfrak D_{A_3/S}.
$$

The base change of the contact quotient is therefore $A_3$, while the contact quotient of the specialized collision is a proper quotient of $A_3$ by its own different. The example is proved above by a tensor-basis calculation. Lean formalization is open.
