# The mathematics of `EllipticQuotient.lean`

*A companion to `FLT/KnownIn1980s/EllipticCurves/EllipticQuotient.lean` — the
kernel-polynomial (Kohel) blueprint for quotients of elliptic curves by finite
Galois-stable subgroups.*

---

## 1. The theorem being formalized

**Theorem.** *Let $E$ be an elliptic curve over a field $k$, let $K = k^{\mathrm{sep}}$ be a
separable closure of $k$, and let $C \subseteq E(K)$ be a finite subgroup stable under the
action of $\operatorname{Gal}(K/k)$. Then there is an elliptic curve $E' = E/C$ over $k$
and a $k$-isogeny $\varphi : E \to E'$ whose kernel is exactly $C$.*

This is classical: the quotient exists by general theory (a curve quotient by a finite
group of translations), and the content of the statement is twofold — the quotient curve
**descends to $k$** (Galois stability of $C$ is exactly what is needed), and the quotient
map is given by **explicit formulas** (Vélu, 1971). It is stated in the file as

```
theorem exists_quotientCurve_isogeny [E.IsElliptic]
    (C : AddSubgroup (E⁄K).Point) [Finite C] (hC : GaloisStable K E C) :
    ∃ (E' : WeierstrassCurve k) (_ : E'.IsElliptic) (φ : Isogeny K E E'), φ.toHom.ker = C
```

and is **fully proved** in the file, by assembly from a list of smaller statements, some of
which are still `sorry`ed leaves (see §10 for the honest list). This theorem is one of the
"known in the 1980s" inputs to the modularity-theoretic part of the FLT project: quotients
by Galois-stable subgroups are how one passes between isogenous curves, e.g. from a curve
with a rational $\ell$-torsion subgroup to its quotient in the Frey-curve arguments.

---

## 2. Background and conventions

### 2.1 Weierstrass curves

A *Weierstrass curve* over $k$ is a quintuple $(a_1, a_2, a_3, a_4, a_6)$, thought of as
the plane curve

$$E : \quad y^2 + a_1 x y + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6 .$$

The standard associated quantities are

$$b_2 = a_1^2 + 4a_2, \qquad b_4 = 2a_4 + a_1 a_3, \qquad b_6 = a_3^2 + 4a_6, \qquad
b_8 = a_1^2 a_6 + 4 a_2 a_6 - a_1 a_3 a_4 + a_2 a_3^2 - a_4^2,$$

$$\Delta = -b_2^2 b_8 - 8 b_4^3 - 27 b_6^2 + 9 b_2 b_4 b_6 .$$

$E$ is an *elliptic curve* (`IsElliptic`) iff $\Delta$ is a unit, i.e. (over a field)
$\Delta \neq 0$; this is equivalent to smoothness of the projective curve.

The group $E(K)$ of $K$-points is modelled by mathlib's
`WeierstrassCurve.Affine.Point`: either the point at infinity `zero` (the identity
$\mathcal O$) or an affine point `some x y h` where `h` certifies that $(x,y)$ is a
*nonsingular* solution of the equation. For an elliptic curve every solution is
nonsingular (`equation_iff_nonsingular`), so this is the full Mordell–Weil group. The
negative of $(x, y)$ is $(x, \operatorname{negY}(x,y))$ where

$$\operatorname{negY}(x, y) = -y - a_1 x - a_3,$$

the second root of the Weierstrass equation viewed as a quadratic in $y$.

### 2.2 Base change and the Galois action

`E⁄K` denotes the base change of $E$ to $K$ (coefficients mapped along
$k \hookrightarrow K$). For $\sigma \in \operatorname{Gal}(K/k)$ (in Lean:
$\sigma : K \simeq_{\!k} K$), the map on points

$$\sigma \cdot (x, y) = (\sigma x, \sigma y), \qquad \sigma \cdot \mathcal O = \mathcal O$$

is a group homomorphism (mathlib's `Affine.Point.map σ.toAlgHom`); it is a homomorphism
precisely because the group law is defined by rational functions with coefficients in $k$.
A subgroup $C \subseteq E(K)$ is `GaloisStable` iff $\sigma \cdot C \subseteq C$ for all
$\sigma$.

The hypothesis `[IsSepClosure k K]` says $K$ is *a* separable closure of $k$; two facts
about it are used: $K$ is separably closed (`IsSepClosed K`), and the fixed field of
$\operatorname{Gal}(K/k)$ is exactly $k$
(`InfiniteGalois.mem_range_algebraMap_iff_fixed`, valid because $K/k$ is an infinite
Galois extension).

### 2.3 The 2-division polynomial

The *2-torsion polynomial* (mathlib's `twoTorsionPolynomial`, a `Cubic`) is

$$\psi_2^2(X) = 4X^3 + b_2 X^2 + 2 b_4 X + b_6 .$$

Its relevance: on the curve one has the **identity**

$$\psi_2^2(x) = (2y + a_1 x + a_3)^2 \tag{2.1}$$

(proved in the file as `twoTorsionPolynomial_toPoly_eval`; it is a `linear_combination` of
$-4$ times the Weierstrass equation). Since $2y + a_1x + a_3 = y - \operatorname{negY}(x,y)$,
equation (2.1) says: *$x$ is a root of $\psi_2^2$ iff the point $(x,y)$ equals its own
negative, i.e. iff it is a nontrivial 2-torsion point.* This is the engine of all the
2-torsion bookkeeping below.

---

## 3. Faithfulness: what "there is a quotient curve plus the map" means here

The statement packages the quotient map as a structure `Isogeny K E E'` consisting of:

* three rational functions $\varphi_x, \varphi_{y,\mathrm{lin}}, \varphi_{y,\mathrm{const}}
  \in k(X)$ — the isogeny in the classical shape
  $(x, y) \mapsto \bigl(\varphi_x(x),\ \varphi_{y,\mathrm{lin}}(x)\, y +
  \varphi_{y,\mathrm{const}}(x)\bigr)$, **with coefficients in $k$** (this carries the
  $k$-rationality of the map);
* a group homomorphism `toHom` $: E(K) \to E'(K)$;
* a *coherence* clause: at every affine point whose $x$-coordinate is not a pole of
  $\varphi_x$, `toHom` is literally given by evaluating the three rational functions
  (evaluation is spelled `num.eval₂ / denom.eval₂` because mathlib's `RatFunc.eval`
  requires source and target in the same universe);
* surjectivity of `toHom` on $K$-points;
* finiteness of $\ker$ `toHom`.

Why this is faithful:

* The coherence clause has real content at **cofinitely many** points ($E(K)$ is infinite
  — proved in the file, see §5.4 — while $\varphi_x$ has finitely many poles), so `toHom`
  cannot be an abstract group-theoretic cheat (e.g. an abstract isomorphism
  $E(K)/C \cong E(K)$): it is forced to be induced by a genuine rational map defined
  over $k$.
* Surjectivity and finite kernel force this rational map to be non-constant, i.e. a
  genuine isogeny, and $\ker = C$ pins it to the quotient by $C$: any separable isogeny
  with kernel $C$ factors as (quotient by $C$) followed by an isomorphism, so $E'$ is the
  quotient curve up to $k$-isomorphism.
* **Characteristic-$p$ caveat** (documented in the file header): over a *perfect* field
  $k$ of characteristic $p$ (so $K = \bar k$), post-composing with Frobenius
  $E/C \to (E/C)^{(p)}$ gives another witness with the same kernel on points, since
  Frobenius is injective and (over an algebraically closed field) surjective on points.
  So $E'$ is pinned only up to purely inseparable isogeny. Interestingly, over an
  *imperfect* $k$ the `surjective` field already excludes this: Frobenius is **not**
  surjective on $K$-points when $K = k^{\mathrm{sep}}$ is imperfect (a $p$-th root of a
  general element of $K$ is a purely inseparable, hence non-$K$-rational, coordinate).
  In characteristic zero there is no slack at all.

---

## 4. The architecture: why kernel polynomials

The natural first approach is "construct $E/C$ over $K$ by Vélu's formulas, then descend
the curve and the map to $k$ by Galois theory". (This is the previous version of the file,
still visible at `git show HEAD`.) The descent bookkeeping there is heavy: one must show
the Vélu coefficients are Galois-fixed, descend the curve, and then handle equivariance of
the map.

This file instead encodes $C$ by its **kernel polynomial**

$$h(X) \;=\; \prod_{x \in x(C \smallsetminus \{\mathcal O\})} (X - x) \;\in\; K[X],$$

the product over the *distinct* $x$-coordinates of the nonzero points of $C$ (each once —
$Q$ and $-Q$ share an $x$-coordinate; this is the standard *squarefree* kernel polynomial,
uniform whether or not $C$ contains 2-torsion). The point of the restructuring:

* **Galois stability of $C$ $\iff$ the coefficients of $h$ are Galois-fixed $\implies$
  $h$ descends to $k[X]$.** One polynomial-coefficient lemma is the *entire* descent
  layer.
* The construction of the quotient curve and (eventually) the quotient map is then
  polynomial arithmetic **over $k$**, parametrized by $h \in k[X]$: no base change and no
  equivariance bookkeeping during construction; Galois-equivariance of the result is
  automatic because everything has coefficients in $k$.

This is exactly Kohel's point of view (D. Kohel, *Endomorphism rings of elliptic curves
over finite fields*, PhD thesis, Berkeley 1996, §2.4), also used by computer algebra
systems for isogeny computation.

---

## 5. Section §0 of the file: preliminaries over an arbitrary field

Two generic group-theory lemmas open the file; both are used to convert "true away from a
finite set" into "true everywhere".

### 5.1 `AddMonoidHom.eq_of_setOf_ne_finite`

*Two homomorphisms $\psi_1, \psi_2 : A \to B$ out of an **infinite** abelian group that
agree outside a finite set agree everywhere.*

Proof: given $a$, the sets $\{b : \psi_1 b \neq \psi_2 b\}$ and
$\{b : \psi_1(a-b) \neq \psi_2(a-b)\}$ are finite (the second is a preimage of the first
under the injective map $b \mapsto a - b$), so by infinitude there is $b$ avoiding both;
then $\psi_i(a) = \psi_i(a-b) + \psi_i(b)$ gives the claim. ∎

### 5.2 `AddSubgroup.eq_top_of_compl_finite`

*A subgroup $H$ with finite complement in an infinite group $G$ is all of $G$.*

Proof: the complement being finite forces $H$ to be infinite. If $g \notin H$ then the
coset $g + H$ is an infinite set disjoint from $H$ (if $g + x \in H$ with $x \in H$ then
$g = (g+x) - x \in H$), i.e. an infinite subset of the finite complement — absurd. ∎

This lemma lets the *surjectivity* of the quotient isogeny be deduced from mere
*cofiniteness of its image* (§9.4): the ramified points of the isogeny never need separate
analysis.

### 5.3 Finiteness of points over finite $x$-sets

`Affine.finite_setOf_equation`: for fixed $x$, the $y$ with $(x,y)$ on the curve are the
roots of the **monic quadratic**

$$Y^2 + (a_1 x + a_3) Y - (x^3 + a_2 x^2 + a_4 x + a_6),$$

hence finite in number (at most 2). Consequently
(`Affine.Point.finite_setOf_xCoord_mem`) the set of affine points whose $x$-coordinate
lies in a given finite set is finite: it injects into pairs $(x, y)$ with $x$ constrained
to the finite set and $y$ a root of the corresponding quadratic.

### 5.4 Infinitude of $E(K)$ over a separably closed field

`Affine.Point.infinite` — *not previously in mathlib* — is proved from three ingredients:

**(a) A separably closed field is infinite** (`infinite_of_isSepClosed`). If $F$ were
finite with $q$ elements, consider $p(X) = X^{q+1} - 1$. Since $q = 0$ in $F$, its degree
$q + 1$ equals $1 \neq 0$ in $F$, so $p$ is separable; a separable polynomial splits over
$F$, so $p$ would have $q + 1$ distinct roots in a field with only $q$ elements.
Contradiction. ∎ (This is mathlib's proof that algebraically closed fields are infinite,
with "separable polynomials split" in place of "all polynomials split".)

**(b) Solvability of the Weierstrass quadratic** (`exists_quadratic_root`): over a
separably closed $F$, the equation $y^2 + by = c$ has a root provided $2 \neq 0$ **or**
$b \neq 0$:

* *Characteristic $\neq 2$:* complete the square. Every element of $F$ is a square
  (mathlib's `IsSepClosed.exists_pow_nat_eq`), so taking $s$ with $s^2 = b^2 + 4c$, the
  element $y = (s-b)/2$ works.
* *Characteristic $2$, $b \neq 0$:* the **Artin–Schreier-type** polynomial $X^2 + bX - c$
  has derivative $2X + b = b \neq 0$, a unit, hence is separable, hence has a root
  (mathlib's `IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C`). ∎

**(c) Nondegeneracy in characteristic 2** (`a₁_ne_zero_or_a₃_ne_zero`): if
$\operatorname{char} = 2$ and $a_1 = a_3 = 0$, then $b_2 = a_1^2 + 4a_2 = 0$,
$b_4 = 2a_4 + a_1a_3 = 0$, $b_6 = a_3^2 + 4a_6 = 0$, whence $\Delta = 0$ — impossible for
an elliptic curve. So the "bad" set $\{x : a_1 x + a_3 = 0\}$ in case (b) is the root set
of a *nonzero* linear polynomial, hence finite.

Putting these together: whenever $2 \neq 0$ or $a_1x + a_3 \neq 0$, the element $x$ is
the $x$-coordinate of a point $(x, y_x) \in E(F)$ (`Affine.exists_nonsingular`, packaging
(b) with the fact that every equation point on an elliptic curve is nonsingular). By (c)
the set of such $x$ is infinite (all of $F$ in characteristic $\neq 2$; cofinite in
characteristic 2), and distinct $x$'s give distinct points. Hence $E(F)$ is infinite. ∎

The same section proves the identity (2.1), the nonvanishing
$\psi_2^2 \neq 0$ for elliptic curves (`twoTorsionPolynomial_toPoly_ne_zero`: in
characteristic $\neq 2$ the leading coefficient is $4 \neq 0$; in characteristic 2 one of
$b_2 = a_1^2$, $b_6 = a_3^2$ is nonzero by (c)), and compatibility of
$\psi_2^2$ with base change (`map_twoTorsionPolynomial`).

---

## 6. Section §1: Galois stability and the kernel polynomial over $K$

For finite $C \subseteq E(K)$:

* `xCoordSet` is $x(C \smallsetminus \{\mathcal O\}) \subseteq K$; it is finite
  (`finite_xCoordSet`, image of the finite set $C$ under coordinate extraction), so
  `kernelPolynomial` $h = \prod_{x} (X - x)$ is well defined, and monic
  (`kernelPolynomial_monic`).

* **Counting** (`natCard_eq_of_two_torsion_free`): if $C$ has trivial 2-torsion, then
  $\#C = 2\deg h + 1$. Proof: $\deg h$ is the number of distinct $x$-coordinates; the
  fiber of the $x$-coordinate map over each such $x$ is exactly the pair
  $\{Q, -Q\}$ — mathlib's `X_eq_iff` says two affine points share an $x$-coordinate iff
  they are equal or negatives, and $Q \neq -Q$ because $Q + Q \neq \mathcal O$. Summing
  fiber sizes and adding back $\mathcal O$ gives the count. ∎

* **Galois-fixedness** (`kernelPolynomial_map_galois`): if $C$ is Galois-stable then
  $h^\sigma = h$ for every $\sigma \in \operatorname{Gal}(K/k)$. Proof: $\sigma$ maps
  points of $C$ to points of $C$ (stability) and acts on coordinates, so it maps
  `xCoordSet` into itself; applying this to $\sigma^{-1}$ as well shows $\sigma$
  *permutes* `xCoordSet`; hence it permutes the linear factors of $h$ and fixes the
  product. This single lemma is "all of equivariance in one line". ∎

---

## 7. Section §2: descent — one coefficient lemma

`IsKernelPolynomial K E C h₀` says: $h_0 \in k[X]$ is monic and its image in $K[X]$ is the
kernel polynomial of $C$.

* **Existence** (`exists_isKernelPolynomial`): every coefficient of $h$ is fixed by all of
  $\operatorname{Gal}(K/k)$ (by §6), and the fixed field of a separable closure is $k$,
  so each coefficient lies in the image of $k$; by `Polynomial.lifts_iff_coeff_lifts` the
  polynomial descends, and monicity descends along the (injective) map $k[X] \to K[X]$. ∎

* **Uniqueness** (`IsKernelPolynomial.unique`): $k[X] \to K[X]$ is injective. ∎

This replaces, in one stroke, the descent of the quotient *curve* and the equivariance
bookkeeping for the quotient *map* that the previous architecture needed.

---

## 8. Section §3: the Kohel construction over $k$

Everything here is polynomial arithmetic in an abstract monic $h \in k[X]$; the connection
to $C$ enters only through `IsKernelPolynomial` hypotheses where needed.

### 8.1 Elementary symmetric functions, with guards

If $h = \prod_{i=1}^n (X - x_i)$ is monic of degree $n$, then the elementary symmetric
functions of the roots are signed coefficients:
$e_1 = -[X^{n-1}]h$, $e_2 = [X^{n-2}]h$, $e_3 = -[X^{n-3}]h$. The file defines

```
velSᵢ h = if i ≤ h.natDegree then ±(h.coeff (h.natDegree - i)) else 0
```

The guards matter: without them, truncated natural-number subtraction
(`natDegree − i = 0` when `natDegree < i`) silently returns a *wrong, nonzero* value where
the honest $e_i$ is $0$ — e.g. for $h = X - x_1$ one would get $e_2 = -x_1 \ne 0$ — and the
specification lemmas below would be **false** for kernels of order $\leq 5$. With the
guards, `velSᵢ h` is the honest $e_i$ in every degree.

### 8.2 The 2-torsion factor

$$\texttt{twoTorsionFactor}\ E\ h \;=\; \text{monic normalization of}\
\gcd\bigl(h,\ \psi_2^2\bigr), \qquad
\texttt{oddFactor}\ E\ h \;=\; h \,/\, \texttt{twoTorsionFactor}\ E\ h .$$

By identity (2.1), the roots of the gcd are exactly the kernel $x$-coordinates of
2-torsion points; since $h$ is squarefree, the gcd is the product of those $(X - x_0)$
each once. (The monic normalization is done by hand — dividing by the leading
coefficient — because mathlib has no `NormalizedGCDMonoid` instance for $k[X]$ over a
field; `EuclideanDomain.gcd` is used.) Note the possible degrees: $C \cap E[2]$ is a
subgroup of $E[2]$, of order 1, 2 or 4, so the factor has degree 0, 1 or 3.

### 8.3 Vélu's sums $t$ and $w$: the derivation

Vélu (1971; see also Washington, *Elliptic curves*, §12.3) attaches to each nonzero
$Q = (x_Q, y_Q) \in C$ the quantities

$$g^x_Q = 3x_Q^2 + 2a_2 x_Q + a_4 - a_1 y_Q, \qquad
g^y_Q = -(2y_Q + a_1 x_Q + a_3),$$

(the partial derivatives of the Weierstrass equation at $Q$; note $g^y_Q = 0$ iff $Q$ is
2-torsion), and, summing over representatives of $(C \smallsetminus \{\mathcal O\})/\pm$
with $v_Q = 2g^x_Q - a_1 g^y_Q$, $u_Q = (g^y_Q)^2$ for non-2-torsion $Q$ and
$v_Q = g^x_Q$, $u_Q = 0$ for 2-torsion $Q$:

$$t = \sum_Q v_Q, \qquad w = \sum_Q \bigl(u_Q + x_Q v_Q\bigr).$$

**Pairing computation (non-2-torsion pairs).** Using
$y_{-Q} = \operatorname{negY}(x_Q, y_Q) = -y_Q - a_1x_Q - a_3$:

$$v_Q \;=\; g^x_Q + g^x_{-Q} \;=\; 6x_Q^2 + (a_1^2 + 4a_2)x_Q + (2a_4 + a_1a_3)
\;=\; 6x_Q^2 + b_2 x_Q + b_4,$$

and, by identity (2.1), $u_Q = (g^y_Q)^2 = \psi_2^2(x_Q) = 4x_Q^3 + b_2x_Q^2 + 2b_4x_Q + b_6$, so

$$u_Q + x_Q v_Q = 10x_Q^3 + 2b_2 x_Q^2 + 3 b_4 x_Q + b_6 .$$

Both are polynomials in $x_Q$ alone, with each distinct $x$-coordinate appearing once — so
the sums over the paired part are **power sums of the roots of the odd factor**. With
$p_1 = s_1$, $p_2 = s_1^2 - 2s_2$, $p_3 = s_1^3 - 3s_1s_2 + 3s_3$ (Newton) and
$n = \deg$ of the odd factor:

$$t_{\mathrm{odd}} = 6(s_1^2 - 2s_2) + b_2 s_1 + n\, b_4, \qquad
w_{\mathrm{odd}} = 10(s_1^3 - 3s_1s_2 + 3s_3) + 2b_2(s_1^2 - 2s_2) + 3b_4 s_1 + n\, b_6 .$$

These are the **real definitions** `velTOdd`, `velWOdd`.

**2-torsion contributions** (`velTEven`, `velWEven`), evaluated on the 2-torsion factor
$g$ of degree $m$ with roots $x_0$:

* In characteristic $\neq 2$: a 2-torsion point above $x_0$ has
  $y_0 = -(a_1x_0 + a_3)/2$, so
  $v_Q = g^x_Q = 3x_0^2 + \tfrac{b_2}{2}x_0 + \tfrac{b_4}{2}
  = \tfrac12\bigl(6x_0^2 + b_2x_0 + b_4\bigr)$ — *half the paired contribution* — and
  $u_Q = 0$, so $u_Q + x_0v_Q = x_0 v_Q$. Summing over the roots of $g$:

  $$t_{\mathrm{even}} = \tfrac12\bigl(6(s_1^2{-}2s_2) + b_2 s_1 + m\,b_4\bigr), \qquad
  w_{\mathrm{even}} = \tfrac12\bigl(6p_3 + b_2 p_2 + b_4 p_1\bigr),$$

  power sums in the coefficients of $g$. These branches are **real definitions** in the
  file.

* In characteristic $2$: the 2-torsion condition degenerates to $a_1x_0 + a_3 = 0$
  ($y$-independent!), so $E[2](k^{\mathrm{sep}})$ has order $\leq 2$ — at most one
  nontrivial 2-torsion point, with a unique $y_0$ above it — and a genuine 2-torsion
  factor has **degree $\leq 1$**. For $g = X - x_0$ the contribution is
  $x_0^2 + a_4 + a_1y_0$ where $y_0^2 = x_0^3 + a_2x_0^2 + a_4x_0 + a_6$ (the Weierstrass
  equation at $a_1x_0 + a_3 = 0$); thus $a_1y_0$ is *the* (unique, Frobenius being
  injective) square root of $a_1^2(x_0^3 + a_2x_0^2 + a_4x_0 + a_6)$, taken in the file
  with the choice-based `choiceSqrt`. It lies in $k$ because the point above $x_0$ is
  unique, hence Galois-fixed — but it is not polynomial in the coefficients, which is why
  a square-root extraction is unavoidable. Degrees $\geq 2$ cannot arise from
  Galois-stable kernels in characteristic 2 and get the junk value 0. With this, `velT`
  and `velW` are **fully defined (sorry-free) in every characteristic**; their
  correctness is pinned by the equation leaf (§9.3).

Finally $\texttt{velT} = t_{\mathrm{odd}}(\text{odd factor}) +
t_{\mathrm{even}}(\text{2-torsion factor})$, likewise `velW`.

### 8.4 The quotient curve

Vélu's theorem: $E/C$ has the Weierstrass model

$$E' :\quad y^2 + a_1xy + a_3y = x^3 + a_2x^2 + (a_4 - 5t)\,x + \bigl(a_6 - b_2 t - 7w\bigr),$$

i.e. `quotientCurve E h` keeps $a_1, a_2, a_3$ and modifies $a_4, a_6$ as above. The
sanity check `quotientCurve_one : quotientCurve E 1 = E` (quotient by the trivial
subgroup, $h = 1$) is proved and exercises the whole definitional chain:
$\gcd(1, \psi_2^2) = 1$, odd factor $= 1$, all $s_i = 0$ (this is where the §8.1 guards
earn their keep), $t = w = 0$.

### 8.5 The specification lemmas

`IsKernelPolynomial.twoTorsionFactor_eq_one` (**proved**): *if $C$ is two-torsion-free
then the 2-torsion factor of its kernel polynomial is $1$.* Proof sketch: it suffices that
$d = \gcd(h, \psi_2^2)$ is a unit. If not, $d$ is a nonzero (as $\psi_2^2 \neq 0$)
non-unit, so $\deg d \geq 1$; its image in $K[X]$ divides the kernel polynomial, which
splits into linear factors by construction, so $d$ has a root $x_0 \in K$, which is (i)
the $x$-coordinate of some $Q = (x_0, y) \in C$, and (ii) a root of $\psi_2^2$. By
identity (2.1), $(2y + a_1x_0 + a_3)^2 = 0$, so $y = \operatorname{negY}(x_0,y)$, so
$Q = -Q$, i.e. $Q + Q = \mathcal O$ with $Q \neq \mathcal O$ — contradicting
two-torsion-freeness. ∎

Consequently (`velT_spec`, `velW_spec`, **proved**): for two-torsion-free $C$, `velT E h`
*equals the pure power-sum formula on all of $h$* — the 2-torsion correction vanishes by
the guard and the odd factor is $h$ itself. These lemmas pin the sorried correction
branches: any future filling of `velTEven`/`velWEven` is consistent with them by
construction.

`isElliptic_quotientCurve` (leaf, `sorry`): $\Delta' \neq 0$ for the quotient model. On
paper this is part of Vélu's theorem (the quotient of an elliptic curve by a finite
subgroup is elliptic); there is no simple closed-form discriminant identity, and the
classical proofs go through the isogeny/function-field picture.

---

## 9. Sections §4–§5: the isogeny structure and the quotient map

### 9.1 The `Isogeny` structure

As described in §3. Note the structure does **not** bake in ellipticity — nonsingular
points and their group law exist for any Weierstrass curve — and does not mention
$C$ or $h$: it is the general notion of "a $k$-rational map of curves inducing a surjective
finite-kernel homomorphism on $K$-points".

### 9.2 Galois equivariance is a theorem (`Isogeny.map_galoisAction`, **proved**)

*For any isogeny $\varphi$ in the above sense and any
$\sigma \in \operatorname{Gal}(K/k)$:
$\varphi(\sigma \cdot P) = \sigma \cdot \varphi(P)$.*

This is the design payoff of carrying the rational maps over $k$. Proof:

1. Both $\varphi \circ \sigma$ and $\sigma \circ \varphi$ are homomorphisms
   $E(K) \to E'(K)$.
2. At an affine point $P = (x,y)$ where the denominator of $\varphi_x$ does not vanish:
   since the coefficients lie in $k$, $\sigma$ commutes with evaluation
   (`algEquiv_eval₂_algebraMap`: $\sigma(p(x)) = p(\sigma x)$ for $p \in k[X]$), so the
   denominator also does not vanish at $\sigma x$; the coherence clause applies at both
   $P$ and $\sigma \cdot P$, and the two images have coordinates
   $\varphi_\bullet(\sigma x) = \sigma(\varphi_\bullet(x))$ — equal. The point at infinity
   maps to itself on both sides.
3. The exceptional set is contained in the set of points above the (finitely many) roots
   of the denominator, which is finite by §5.3.
4. $E(K)$ is infinite (§5.4), so by the cofinite-agreement lemma (§5.1) the two
   homomorphisms are equal. ∎

Corollary (`Isogeny.ker_galoisStable`, **proved**): kernels of $k$-isogenies are
Galois-stable — so the notion of subgroup quantified over in the main theorem is exactly
the class of subgroups that *can* arise as kernels.

### 9.3 The quotient point map by translate sums (§5 of the file)

Rather than waiting for the rational maps, the point map is **defined** (following Vélu's
original description, and the previous version of this file) by *translate sums* computed
with the group law of $E$ over $K$:

$$X(P) = x(P) + \sum_{Q \in C \smallsetminus \{\mathcal O\}} \bigl(x(P+Q) - x(Q)\bigr),
\qquad
Y(P) = y(P) + \sum_{Q \in C \smallsetminus \{\mathcal O\}} \bigl(y(P+Q) - y(Q)\bigr)$$

(`quotientX`, `quotientY`; the coordinate extractors take the junk value 0 at
$\mathcal O$, harmless since the formulas are only used for $P \notin C$). Vélu's rational
expressions are the closed forms of these sums; here they serve as the *definition*, so
the map is honest data. Then:

* `quotientPointFun`: $P \mapsto (X(P), Y(P))$ for $P \notin C$, and $P \mapsto \mathcal O$
  for $P \in C$; the fact that $(X(P), Y(P))$ is a point of the quotient curve is the leaf
  `equation_quotientX_quotientY` — the computational heart of Vélu's theorem (it also
  pins the correctness of `velT`/`velW`, since the target curve is built from them).
  *Nonsingularity* is not part of the leaf: the quotient curve is elliptic (leaf
  `isElliptic_quotientCurve`), and every equation point on an elliptic curve is
  nonsingular (`equation_iff_nonsingular`), so `nonsingular_quotientX_quotientY` is a
  proved consequence of the two leaves.

* **$C$-invariance** (`quotientX_add_mem`, `quotientY_add_mem`, **proved**): for
  $Q_0 \in C$, $X(P + Q_0) = X(P)$ and likewise for $Y$. Proof
  (`translate_finsum_add_mem`, for an arbitrary coordinate function $g$): both sides
  equal
  $$\sum_{Q \in C} g(P + Q) \;-\; \sum_{Q \in C\smallsetminus\{\mathcal O\}} g(Q),$$
  because translation by $Q_0$ permutes $C$, matching $C \smallsetminus \{\mathcal O\}$
  with $C \smallsetminus \{Q_0\}$, and reinserting the missing term
  ($g(P + Q_0)$ resp. $g(P + \mathcal O) = g(P)$) completes either sum to the full sum
  over $C$. ∎ This is the well-definedness of the induced map on $E(K)/C$ and the first
  step of the additivity leaf.

* **Additivity** (`quotientPointFun_add`, proved by cases from the narrowed leaf
  `quotientPointFun_add_of_notMem`): if either summand lies in $C$, additivity follows
  from the proved $C$-invariance (e.g. $\varphi(P+R) = \varphi(R+P) = \varphi(R)
  = 0 + \varphi(R)$ for $P \in C$); the essential case is $P, R \notin C$ (which includes
  the subcase $P + R \in C$, i.e. $\varphi(R) = -\varphi(P)$). On paper: by invariance,
  $(X, Y)$ define a morphism from the quotient curve $E/C$ sending $\mathcal O$ to
  $\mathcal O$; a morphism of elliptic curves preserving the origin is automatically a
  group homomorphism (**rigidity**). This is the deepest leaf — rigidity is not in
  mathlib, and the elementary alternative (direct verification with the group-law
  formulas) is a large computation.

* `quotientPointHom` (**real definition**): the bundle of `quotientPointFun` with
  additivity.

* **Kernel** (`ker_quotientPointHom`, **proved**): $\ker = C$ exactly — points of $C$ go
  to $\mathcal O$ by definition; points outside go to *affine* points, which are nonzero. ∎

### 9.4 Surjectivity, by group theory (proved modulo one leaf)

`surjective_quotientPointHom` (**proved**) reduces surjectivity to the leaf
`finite_compl_range_quotientPointHom`: *all but finitely many points of the quotient curve
are in the image.* Given that, the range is a subgroup with finite complement in the
group of $K$-points of the quotient curve — which is infinite by §5.4 (using the leaf
`isElliptic_quotientCurve` for ellipticity of the target) — hence is everything by §5.2. ∎

The remaining leaf is genuinely weaker than surjectivity: mathematically, the quotient
isogeny is *separable* (its kernel consists of $\#C$ honest points), so away from the
finitely many branch points the fiber equations are separable and their solutions over
$K = k^{\mathrm{sep}}$ are $K$-rational; the ramified fibers never need to be analyzed.

### 9.5 The rational maps by choice, and assembly

The remaining content about the *shape* of the quotient map is consolidated into a single
existence statement, the **rationality leaf** `exists_isQuotientPhiData`: *there is a
triple of rational functions over $k$ (the $x$-map with denominator $h^2$, the $y$-maps
with denominator $h^3$) that computes the quotient point map away from the poles* (the
predicate `IsQuotientPhiData`). The three maps `quotientPhiX/YLin/YConst` are then
**defined** by choice from this leaf (`quotientPhiData`), which makes the coherence
statement `quotientPointHom_some` a *theorem* (`choose_spec`). This is a genuine logical
consolidation, not bookkeeping: unspecified sorried data carries no information — it was
pinned only by the coherence claim — so the honest content of "three maps + coherence"
*is* the existence statement. Replacing the choice extraction by Kohel's explicit
numerators (and proving the leaf with them) is the intended future strengthening.

`quotientIsogeny` (**real definition**) packages: the chosen rational maps, the (real)
point map, the (proved) coherence, the proved surjectivity, and finiteness of the
kernel — which is *free* from $\ker = C$ and $\#C < \infty$. `ker_quotientIsogeny` is then
the kernel leaf verbatim, and the **main theorem** `exists_quotientCurve_isogeny` is a
three-line assembly: descend $h$ (§7), take $E' = $ `quotientCurve E h` (elliptic by the
leaf) and $\varphi = $ `quotientIsogeny`, finish with $\ker \varphi = C$.

---

## 10. The honest list: the five remaining `sorry`s and their mathematical content

| Leaf | Content | Reference / route |
|---|---|---|
| `equation_quotientX_quotientY` | the translate sums $(X(P), Y(P))$ satisfy the quotient Weierstrass equation — the computational heart of Vélu's theorem; subsumes correctness of the $t, w$ formulas (smoothness is *not* included: it follows from the next leaf via `equation_iff_nonsingular`) | Vélu 1971 |
| `isElliptic_quotientCurve` | $\Delta \neq 0$ for the quotient model | part of Vélu's theorem |
| `quotientPointFun_add_of_notMem` | additivity of the point map for $P, R \notin C$: rigidity (origin-preserving morphism of elliptic curves is a homomorphism); the kernel cases and the $C$-invariance step are proved | Silverman III.4.8 |
| `exists_isQuotientPhiData` | the point map is, off the poles, induced by rational functions over $k$ (denominators $h^2$, $h^3$); for the odd part the classical closed form of the $x$-map is $X = x + 2(nx - s_1) - (6x^2 + b_2x + b_4)\frac{h'}{h} + \psi_2^2(x)\Bigl[\bigl(\frac{h'}{h}\bigr)^2 - \frac{h''}{h}\Bigr]$ (from the partial-fraction expansion $\sum_Q \frac{v_Q}{x - x_Q} + \frac{u_Q}{(x-x_Q)^2}$ via $\sum \frac{1}{x-x_Q} = \frac{h'}{h}$), with a separate 2-torsion term; the file extracts the maps from this leaf by choice rather than risking an uncheckable sign error in explicit formulas | Vélu 1971; Kohel §2.4; Washington §12.3 |
| `finite_compl_range_quotientPointHom` | cofinitely many points of $E/C$ are hit ($K$-rationality of generic fibers of a separable isogeny over $k^{\mathrm{sep}}$) | Silverman III.4.10-ish |

Everything not in this table is proved — in particular `velT`/`velW` are now sorry-free
definitions in every characteristic, and the coherence, kernel, surjectivity-from-cofinite
and Galois-equivariance statements are theorems. Several proved statements are plausibly
worth upstreaming to mathlib: `Affine.Point.infinite`, `Affine.exists_nonsingular`,
`infinite_of_isSepClosed`,
`exists_quadratic_root`, `AddMonoidHom.eq_of_setOf_ne_finite`,
`AddSubgroup.eq_top_of_compl_finite`, `twoTorsionPolynomial_toPoly_eval`, and
`map_twoTorsionPolynomial`.

These five leaves are where formalization genuinely requires theory that mathlib does not
yet have: rigidity needs the curve-morphism/Picard formalism (or a very large direct
group-law computation), the equation identity is Vélu's core computation (classically done
via formal expansions at the origin), and generic-fiber rationality needs
separability-degree arguments for isogenies. For calibration: mathlib's group law on a
*single* elliptic curve was itself a multi-year project.

---

## 11. References

* J. Vélu, *Isogénies entre courbes elliptiques*, C. R. Acad. Sci. Paris **273** (1971),
  238–241.
* D. Kohel, *Endomorphism rings of elliptic curves over finite fields*, PhD thesis,
  UC Berkeley, 1996 — §2.4 for kernel polynomials and the 2-torsion split.
* L. C. Washington, *Elliptic Curves: Number Theory and Cryptography*, 2nd ed., CRC
  Press — Theorem 12.16 (Vélu's formulas as used here).
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer GTM 106 —
  III.§4 for isogenies, rigidity (III.4.8), and separability.
