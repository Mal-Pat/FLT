/-
Copyright (c) 2026 William Coram. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William Coram
-/
module

public import FLT.KnownIn1980s.EllipticCurves.TateCurveConstruction
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!

# Blueprint for the Tate curve identity `TateCurve.weierstrass_equation`

The goal of this file is to break the proof of `TateCurve.weierstrass_equation` (stated,
with a `sorry`, in `TateCurveConstruction.lean`) into manageable sorried pieces. The
target is the identity

`Y² + XY = X³ + a₄X + a₆`   in `ℚ(u)⟦q⟧`,

where `X`, `Y`, `a₄`, `a₆` are the formal power series defined in
`TateCurveConstruction.lean`. We follow [Silverman, *Advanced topics in the arithmetic of
elliptic curves*], specifically Theorem V.1.1 and its supporting results Theorem I.6.2
(the `q`-expansions of `℘` and `℘'`) and Theorem I.7.1 (the `q`-expansions of `g₂` and
`g₃`). See also the remark "In other words, we want to verify that this identity holds in
the ring `ℚ(u)[[q]]`" in Silverman's proof of Theorem V.3.1(c).

Silverman's argument is complex-analytic, so an extra step (which Silverman leaves
implicit) is needed to descend from an identity of convergent series of complex numbers
to the identity of *formal* power series over `ℚ(u)`: the coefficients of both sides are
rational functions of `u`, and the analytic identity shows that they agree at infinitely
many complex values of `u`, hence they agree in `ℚ(u)`.

## Strategy

Fix `τ` in the upper half plane and `z ∈ ℂ`, and set `q = e(τ)`, `u = e(z)`, where
`e(w) = exp(2πiw)`; let `Λ_τ = ℤτ + ℤ` (the `PeriodPair.lattice` of the pair `(τ, 1)`).

1. *`q`-expansions* (Silverman I.6.2, I.7.1). Prove
   * `℘(z; Λ_τ) = (2πi)²(1/12 + Xₐ(u, q))` (`weierstrassP_q_expansion`),
   * `℘'(z; Λ_τ) = (2πi)³(Xₐ(u, q) + 2Yₐ(u, q))` (`derivWeierstrassP_q_expansion`),
   * `g₂(Λ_τ) = (2πi)⁴(1 + 240s₃(q))/12` (`g₂_q_expansion`),
   * `g₃(Λ_τ) = -(2πi)⁶(1 - 504s₅(q))/216` (`g₃_q_expansion`),

   where `Xₐ`, `Yₐ`, `sₖ` are the analytic functions defined below (sums over `n : ℤ`,
   resp. the convergent version of `TateCurve.s`). The main tool is the "row sum"
   identity `∑_{m : ℤ} (w + m)⁻ᵏ = ((-2πi)ᵏ/(k-1)!) ∑_{d ≥ 1} dᵏ⁻¹ e(w)ᵈ`, obtained by
   differentiating the classical partial-fraction expansion of the cotangent; this is
   `EisensteinSeries.qExpansion_identity` in Mathlib (see also `cot_series_rep` and
   `pi_mul_cot_pi_q_exp`).
2. *The analytic Weierstrass equation* (Silverman V.1.1(a)). Substitute the expansions
   of step 1 into the differential equation `℘'² = 4℘³ - g₂℘ - g₃` (Mathlib's
   `PeriodPair.derivWeierstrassP_sq`) and simplify; after dividing by `(2πi)⁶` and by
   `4`, everything cancels to give `analytic_weierstrass`:

   `Yₐ² + XₐYₐ = Xₐ³ - 5s₃Xₐ - (5s₃ + 7s₅)/12`.
3. *Rearrangement*. For `0 < ‖q‖ < ‖u‖ < 1`, expand each term of the sums over `n : ℤ`
   defining `Xₐ`, `Yₐ` as a geometric-type series (`v/(1-v)² = ∑ m vᵐ`,
   `v²/(1-v)³ = ∑ (m choose 2) vᵐ` for `‖v‖ < 1`), and rearrange the resulting
   absolutely convergent double series by powers of `q`. The coefficients that appear
   are exactly the coefficients of the formal series `X` and `Y` evaluated at `u`
   (`hasSum_X_eval`, `hasSum_Y_eval`).
4. *Descent*. If `F ∈ ℚ(u)⟦q⟧` is such that, for infinitely many `u₀ ∈ ℂ`, the series
   `∑ₙ Fₙ(u₀)q₀ⁿ` converges with sum `0` for all sufficiently small nonzero `q₀`, then
   `F = 0` (`eq_zero_of_forall_hasSum_zero`): indeed each `Fₙ(u₀)` vanishes by
   uniqueness of coefficients of convergent power series, and a rational function with
   infinitely many zeros is zero. Applying this to
   `F = Y² + XY - X³ - a₄X - a₆` with `u₀` ranging over `(1/2, 1) ⊆ ℝ ⊆ ℂ`, steps 2
   and 3 provide the vanishing hypothesis, and `TateCurve.weierstrass_equation` follows.

## Remarks

* The identity has been checked modulo `q³` in `TateCurveConstructionExperiment.lean`,
  so there should be no typos in the statement.
* There is also the possibility of a purely algebraic proof, avoiding complex analysis
  entirely; see
  https://mathoverflow.net/questions/469021/low-level-proof-of-identity-related-to-weierstrass-p-function
  This file does not take that route.
* Everything in this file is stated for the concrete period pair `(τ, 1)`. Mathlib's
  `PeriodPair.g₂`, `PeriodPair.g₃` are defined via the lattice sums `PeriodPair.G`;
  for `g₂_q_expansion` and `g₃_q_expansion` it may be most economical to relate these
  to the level one Eisenstein series and quote
  `EisensteinSeries.E_qExpansion_coeff` (whose coefficients are exactly the `σ₃`, `σ₅`
  divisor sums), together with `riemannZeta_four` and `riemannZeta_two_mul_nat`.

-/

@[expose] public section

open scoped PowerSeries -- `R⟦X⟧` notation for `PowerSeries R`

open scoped ArithmeticFunction.sigma -- `σ k n` notation for the sum of the `k`th
                                     -- powers of the positive divisors of `n`

open scoped PeriodPair -- `℘[L]` and `℘'[L]` notation for the Weierstrass `℘`-function
                       -- of the lattice attached to a pair of periods, and its derivative

open Complex

noncomputable section

namespace TateCurve

namespace Blueprint

/-! ## The analytic actors -/

/-- `e z = exp (2πiz)`. We will take `u = e z` and `q = e τ`. -/
def e (z : ℂ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * I * z)

/-- `‖e w‖ = exp(-2π · im w)`; in particular `e` maps the upper half plane into the unit
disc. -/
private lemma norm_e (w : ℂ) : ‖e w‖ = Real.exp (-(2 * Real.pi) * w.im) := by
  unfold e
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- The pair of periods `(τ, 1)`, for `τ` not real. Its `PeriodPair.lattice` is
`Λ_τ = ℤτ + ℤ`. -/
def periodPair (τ : ℂ) (hτ : τ.im ≠ 0) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := by
    rw [linearIndependent_fin2]
    refine ⟨one_ne_zero, fun a h ↦ hτ ?_⟩
    simpa using (congrArg Complex.im h).symm

/-- The convergent power series `sₖ(q) = ∑_{n ≥ 1} σₖ(n)qⁿ`, for `‖q‖ < 1` (junk value
otherwise); the evaluation of the formal series `TateCurve.s k` at `q`. Convergence
follows from the crude estimate `σₖ(n) ≤ n^(k+1)`. -/
def sAn (k : ℕ) (q : ℂ) : ℂ := ∑' n : ℕ, (σ k n : ℂ) * q ^ n

/-- The analytic function `Xₐ(u, q) = ∑_{n : ℤ} qⁿu/(1 - qⁿu)² - 2s₁(q)`, defined for
`0 < ‖q‖ < 1` and `u ∉ qᶻ` (junk value otherwise). This is the function called `X(u, q)`
in [Silverman, *Advanced topics*, Theorem V.1.1]. The sum converges absolutely: the
terms for `n → ∞` are `O(‖q‖ⁿ)`, and likewise for `n → -∞` after rewriting
`v/(1-v)² = v⁻¹/(1-v⁻¹)²` with `v = qⁿu`. -/
def XAn (u q : ℂ) : ℂ := (∑' n : ℤ, q ^ n * u / (1 - q ^ n * u) ^ 2) - 2 * sAn 1 q

/-- The analytic function `Yₐ(u, q) = ∑_{n : ℤ} (qⁿu)²/(1 - qⁿu)³ + s₁(q)`, defined for
`0 < ‖q‖ < 1` and `u ∉ qᶻ` (junk value otherwise). This is the function called `Y(u, q)`
in [Silverman, *Advanced topics*, Theorem V.1.1]. -/
def YAn (u q : ℂ) : ℂ := (∑' n : ℤ, (q ^ n * u) ^ 2 / (1 - q ^ n * u) ^ 3) + sAn 1 q

/-! ## `q`-expansions

The basic tool is the "row sum" identity, obtained from the partial-fraction expansion
of the cotangent (`cot_series_rep`, `pi_mul_cot_pi_q_exp` in Mathlib) by repeated
differentiation; for exponents `k ≥ 2` and `w` in the upper half plane this is
`EisensteinSeries.qExpansion_identity` in Mathlib. We state the two special cases we
need, with the Lambert-type sums on the right-hand side in closed form
(`∑_{d ≥ 1} d vᵈ = v/(1-v)²` and `∑_{d ≥ 1} d² vᵈ = v(1+v)/(1-v)³` for `‖v‖ < 1`,
by differentiating the geometric series). -/

/-- Row sum, exponent `2`: for `w` in the upper half plane,
`∑_{m : ℤ} (w + m)⁻² = (2πi)² e(w)/(1 - e(w))²`.
This is the case `k = 1` of `EisensteinSeries.qExpansion_identity` together with the
closed form of the Lambert sum. -/
theorem sum_int_inv_sq (w : ℂ) (hw : 0 < w.im) :
    ∑' m : ℤ, ((w + m) ^ 2)⁻¹ = (2 * (Real.pi : ℂ) * I) ^ 2 * (e w / (1 - e w) ^ 2) := by
  have hew : ‖e w‖ < 1 := by
    rw [norm_e, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos, hw]
  have hqid := EisensteinSeries.qExpansion_identity (k := 1) le_rfl ⟨w, hw⟩
  simp only [Nat.factorial_one, Nat.cast_one, div_one, pow_one] at hqid
  have hlam := tsum_coe_mul_geometric_of_norm_lt_one hew
  unfold e at *
  rw [hlam] at hqid
  rw [show (∑' m : ℤ, ((w + (m : ℂ)) ^ 2)⁻¹) = ∑' n : ℤ, 1 / (w + (n : ℂ)) ^ (1 + 1) by
    simp [one_div], hqid]
  ring

/-- Row sum, exponent `3`: for `w` in the upper half plane,
`∑_{m : ℤ} (w + m)⁻³ = -(2πi)³/2 ⬝ e(w)(1 + e(w))/(1 - e(w))³`.
This is the case `k = 2` of `EisensteinSeries.qExpansion_identity` together with the
closed form of the Lambert sum `∑_{n ≥ 1} n²vⁿ = v(1+v)/(1-v)³`.

Note: the sign here is `-(2πi)³/2`, corrected from the `+(2πi)³/2` originally stated in
this blueprint. Mathlib's `EisensteinSeries.qExpansion_identity` gives the factor
`(-2πi)^(k+1)/k!`, which for the odd exponent `k + 1 = 3` is `-(2πi)³/2`; the `+` sign
would make the statement false (only `sum_int_inv_sq`, with the even exponent `2`, is
sign-independent). Any downstream use in `derivWeierstrassP_q_expansion` must account for
this sign. -/
theorem sum_int_inv_cube (w : ℂ) (hw : 0 < w.im) :
    ∑' m : ℤ, ((w + m) ^ 3)⁻¹ =
      -(2 * (Real.pi : ℂ) * I) ^ 3 / 2 * (e w * (1 + e w) / (1 - e w) ^ 3) := by
  have hew : ‖e w‖ < 1 := by
    rw [norm_e, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos, hw]
  have hne : (1 : ℂ) - e w ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h] at hew; simp at hew
  have hn2 : HasSum (fun n : ℕ => (n : ℂ) ^ 2 * e w ^ n)
      (e w * (1 + e w) / (1 - e w) ^ 3) := by
    have hc := hasSum_choose_mul_geometric_of_norm_lt_one 2 hew
    have hn := hasSum_coe_mul_geometric_of_norm_lt_one hew
    have hg := hasSum_geometric_of_norm_lt_one hew
    have hcomb := ((hc.mul_left 2).sub (hn.mul_left 3)).sub (hg.mul_left 2)
    have hfun : (fun n : ℕ => (n : ℂ) ^ 2 * e w ^ n)
        = fun n => 2 * ((Nat.choose (n + 2) 2 : ℂ) * e w ^ n) - 3 * ((n : ℂ) * e w ^ n)
            - 2 * e w ^ n := by
      funext n; rw [Nat.cast_choose_two]; push_cast; ring
    have hval : e w * (1 + e w) / (1 - e w) ^ 3
        = 2 * (1 / (1 - e w) ^ (2 + 1)) - 3 * (e w / (1 - e w) ^ 2) - 2 * (1 - e w)⁻¹ := by
      field_simp; ring
    rw [hfun, hval]; exact hcomb
  have hqid := EisensteinSeries.qExpansion_identity (k := 2) (by norm_num) ⟨w, hw⟩
  simp only [Nat.factorial_two, Nat.cast_ofNat] at hqid
  unfold e at *
  rw [hn2.tsum_eq] at hqid
  rw [show (∑' m : ℤ, ((w + (m : ℂ)) ^ 3)⁻¹) = ∑' n : ℤ, 1 / (w + (n : ℂ)) ^ (2 + 1) by
    simp [one_div], hqid]
  ring

/-- The `q`-expansion of the Weierstrass `℘`-function (Silverman, *Advanced topics*,
Theorem I.6.2): for `τ` in the upper half plane and `z ∉ Λ_τ` with `0 < im z`,

`℘(z; Λ_τ) = (2πi)² (1/12 + Xₐ(e z, e τ))`.

Proof sketch: group the absolutely convergent sum defining `℘` into rows `ω = nτ + m`,
`n : ℤ`. The row `n = 0` (paired with the `z⁻²` term) gives
`(2πi)² e(z)/(1-e(z))² - 2ζ(2)` by `sum_int_inv_sq`; a row `n ≠ 0` splits as
`∑_m (z - nτ - m)⁻² - ∑_m (nτ + m)⁻²`, both absolutely convergent, and evaluates via
`sum_int_inv_sq` (using the evenness of `w ↦ ∑_m (w + m)⁻²` to reduce to `im w > 0`).
Summing the second parts over `n ≠ 0` gives `-2(2πi)²s₁(q)` after a Fubini
rearrangement, and `-2ζ(2) = (2πi)²/12` by `riemannZeta_two`. -/
theorem weierstrassP_q_expansion (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) (hz : 0 < z.im)
    (hzΛ : z ∉ (periodPair τ hτ.ne').lattice) :
    ℘[periodPair τ hτ.ne'] z =
      (2 * (Real.pi : ℂ) * I) ^ 2 * (1 / 12 + XAn (e z) (e τ)) :=
  sorry

/-- The `q`-expansion of `℘'` (Silverman, *Advanced topics*, Theorem I.6.2): under the
hypotheses of `weierstrassP_q_expansion`,

`℘'(z; Λ_τ) = (2πi)³ (Xₐ(e z, e τ) + 2Yₐ(e z, e τ))`.

Proof sketch: either differentiate `weierstrassP_q_expansion` term by term (using
`PeriodPair.deriv_weierstrassP` and `d/dz = 2πi u d/du`), or, more simply, group the
absolutely convergent sum `℘'(z) = -2∑_ω (z - ω)⁻³` into rows and apply
`sum_int_inv_cube` (no regularising terms are needed here). The identity
`v/(1-v)² + 2v²/(1-v)³ = v(1+v)/(1-v)³` recombines the result into `Xₐ + 2Yₐ`. -/
theorem derivWeierstrassP_q_expansion (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) (hz : 0 < z.im)
    (hzΛ : z ∉ (periodPair τ hτ.ne').lattice) :
    ℘'[periodPair τ hτ.ne'] z =
      (2 * (Real.pi : ℂ) * I) ^ 3 * (XAn (e z) (e τ) + 2 * YAn (e z) (e τ)) :=
  sorry

/-- The `q`-expansion of `g₂` (Silverman, *Advanced topics*, Theorem I.7.1):

`g₂(Λ_τ) = (2πi)⁴/12 ⬝ (1 + 240s₃(q))`.

Proof sketch: `g₂ = 60G₄` with `G₄ = ∑'_{0 ≠ ω ∈ Λ_τ} ω⁻⁴ = 2ζ(4) + 2∑_{n ≥ 1}∑_m
(nτ + m)⁻⁴`; apply the row sum identity (`EisensteinSeries.qExpansion_identity` with
`k = 3`), rearrange the double sum into `∑_N σ₃(N)qᴺ` (Fubini), and use
`ζ(4) = π⁴/90` (`riemannZeta_four`). Alternatively, relate `PeriodPair.G` to the level
one Eisenstein series and quote `EisensteinSeries.E_qExpansion_coeff`. -/
theorem g₂_q_expansion (τ : ℂ) (hτ : 0 < τ.im) :
    (periodPair τ hτ.ne').g₂ =
      (2 * (Real.pi : ℂ) * I) ^ 4 / 12 * (1 + 240 * sAn 3 (e τ)) :=
  sorry

/-- The `q`-expansion of `g₃` (Silverman, *Advanced topics*, Theorem I.7.1):

`g₃(Λ_τ) = -(2πi)⁶/216 ⬝ (1 - 504s₅(q))`.

Proof sketch: identical to `g₂_q_expansion`, with `g₃ = 140G₆`, the row sum identity
with `k = 5`, and `ζ(6) = π⁶/945`. -/
theorem g₃_q_expansion (τ : ℂ) (hτ : 0 < τ.im) :
    (periodPair τ hτ.ne').g₃ =
      -(2 * (Real.pi : ℂ) * I) ^ 6 / 216 * (1 - 504 * sAn 5 (e τ)) :=
  sorry

/-! ## The analytic Weierstrass equation -/

/-- `2πi ≠ 0`. -/
private lemma twoPiI_ne_zero : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero

/-- The complex logarithm inverts `e` away from `0`: `e (log w / 2πi) = w`. -/
private lemma e_eq (w : ℂ) (hw : w ≠ 0) : e (Complex.log w / (2 * (Real.pi : ℂ) * I)) = w := by
  unfold e
  rw [mul_div_cancel₀ _ twoPiI_ne_zero]
  exact Complex.exp_log hw

/-- From `0 < ‖q‖ < ‖u‖ < 1` we may choose `z, τ` with `e z = u`, `e τ = q` and
`0 < im z < im τ`. Here `im w = -log‖e w‖/(2π)` is strictly decreasing in `‖e w‖`. -/
private lemma exists_z_tau {u q : ℂ} (h0 : 0 < ‖q‖) (h1 : ‖q‖ < ‖u‖) (h2 : ‖u‖ < 1) :
    ∃ z τ : ℂ, e z = u ∧ e τ = q ∧ 0 < z.im ∧ 0 < τ.im ∧ z.im < τ.im := by
  have hq0 : q ≠ 0 := norm_pos_iff.1 h0
  have hu0 : u ≠ 0 := norm_pos_iff.1 (h0.trans h1)
  set z := Complex.log u / (2 * (Real.pi : ℂ) * I) with hzdef
  set τ := Complex.log q / (2 * (Real.pi : ℂ) * I) with hτdef
  have hez : e z = u := e_eq u hu0
  have heτ : e τ = q := e_eq q hq0
  have hnu : Real.exp (-(2 * Real.pi) * z.im) = ‖u‖ := by rw [← norm_e z, hez]
  have hnq : Real.exp (-(2 * Real.pi) * τ.im) = ‖q‖ := by rw [← norm_e τ, heτ]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hzim : 0 < z.im := by
    have h : Real.exp (-(2 * Real.pi) * z.im) < 1 := by rw [hnu]; exact h2
    nlinarith [Real.exp_lt_one_iff.mp h, hpi]
  have hτim : 0 < τ.im := by
    have h : Real.exp (-(2 * Real.pi) * τ.im) < 1 := by rw [hnq]; exact h1.trans h2
    nlinarith [Real.exp_lt_one_iff.mp h, hpi]
  have hlt : z.im < τ.im := by
    have h : Real.exp (-(2 * Real.pi) * τ.im) < Real.exp (-(2 * Real.pi) * z.im) := by
      rw [hnq, hnu]; exact h1
    nlinarith [Real.exp_lt_exp.mp h, hpi]
  exact ⟨z, τ, hez, heτ, hzim, hτim, hlt⟩

/-- With `0 < im z < im τ`, the point `z` is not in the lattice `ℤτ + ℤ`: a relation
`z = mτ + n` would force `im z = m · im τ` with `0 < m < 1`, impossible for `m : ℤ`. -/
private lemma notMem_lattice {z τ : ℂ} (hτ : 0 < τ.im) (hz : 0 < z.im) (hlt : z.im < τ.im) :
    z ∉ (periodPair τ hτ.ne').lattice := by
  rw [PeriodPair.mem_lattice]
  rintro ⟨m, n, hmn⟩
  have him : z.im = (m : ℝ) * τ.im := by
    have h := congrArg Complex.im hmn
    simp only [periodPair, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, mul_one] at h
    linarith [h]
  have hm_pos : 0 < (m : ℝ) := by nlinarith [him, hz, hτ]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    have hm0 : (0 : ℤ) < m := by exact_mod_cast hm_pos
    exact_mod_cast (by omega : (1 : ℤ) ≤ m)
  nlinarith [him, hlt, hτ, hm1]

/-- The analytic form of the main theorem (Silverman, *Advanced topics*,
Theorem V.1.1(a)): for `0 < ‖q‖ < ‖u‖ < 1`,

`Yₐ² + XₐYₐ = Xₐ³ - 5s₃(q)Xₐ - (5s₃(q) + 7s₅(q))/12`.

Proof sketch: the hypotheses ensure `u ∉ qᶻ`, and we may choose `z`, `τ` with
`e z = u`, `e τ = q`, `0 < im z < im τ` (so `z ∉ Λ_τ`). By `weierstrassP_q_expansion`
and `derivWeierstrassP_q_expansion`, `℘(z) = (2πi)²(x + 1/12)` and
`℘'(z) = (2πi)³(x + 2y)` where `x = Xₐ(u, q)`, `y = Yₐ(u, q)`. Substitute these,
`g₂_q_expansion` and `g₃_q_expansion` into the differential equation
`℘'² = 4℘³ - g₂℘ - g₃` (`PeriodPair.derivWeierstrassP_sq`) and divide by `(2πi)⁶`:

`(x + 2y)² = 4(x + 1/12)³ - (1 + 240s₃)/12 ⬝ (x + 1/12) + (1 - 504s₅)/216`.

Expanding, the `x²` and `x/12` terms and the constants `4/12³ - 1/144 + 1/216 = 0`
cancel, and dividing by `4` gives the claim. -/
theorem analytic_weierstrass {u q : ℂ} (h0 : 0 < ‖q‖) (h1 : ‖q‖ < ‖u‖) (h2 : ‖u‖ < 1) :
    YAn u q ^ 2 + XAn u q * YAn u q =
      XAn u q ^ 3 - 5 * sAn 3 q * XAn u q - (5 * sAn 3 q + 7 * sAn 5 q) / 12 := by
  obtain ⟨z, τ, hez, heτ, hzim, hτim, hlt⟩ := exists_z_tau h0 h1 h2
  rw [← hez, ← heτ]
  have hzΛ : z ∉ (periodPair τ hτim.ne').lattice := notMem_lattice hτim hzim hlt
  have hP_exp := weierstrassP_q_expansion τ hτim z hzim hzΛ
  have hd_exp := derivWeierstrassP_q_expansion τ hτim z hzim hzΛ
  have hg2 := g₂_q_expansion τ hτim
  have hg3 := g₃_q_expansion τ hτim
  have hsq := (periodPair τ hτim.ne').derivWeierstrassP_sq z hzΛ
  rw [hd_exp, hP_exp, hg2, hg3] at hsq
  set P := (2 * (Real.pi : ℂ) * I) with hPdef
  set x := XAn (e z) (e τ) with hxdef
  set y := YAn (e z) (e τ) with hydef
  set s3 := sAn 3 (e τ) with hs3def
  set s5 := sAn 5 (e τ) with hs5def
  have hP : P ≠ 0 := twoPiI_ne_zero
  have h4P6 : (4 : ℂ) * P ^ 6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hP)
  have hgoal : 4 * P ^ 6 * (y ^ 2 + x * y)
      = 4 * P ^ 6 * (x ^ 3 - 5 * s3 * x - (5 * s3 + 7 * s5) / 12) := by
    linear_combination hsq
  exact mul_left_cancel₀ h4P6 hgoal

/-! ## Rearrangement: the analytic functions are the sums of the formal series

We now connect the analytic functions `Xₐ`, `Yₐ` with the formal power series
`TateCurve.X`, `TateCurve.Y`: evaluating the coefficients of the latter at `u` and
summing against powers of `q` recovers the former. -/

/-- Evaluation of a rational function in `ℚ(u)` at a complex number, with junk value `0`
at the (finitely many) poles. -/
def evalAt (u : ℂ) (r : RatFunc ℚ) : ℂ := r.eval (algebraMap ℚ ℂ) u

/-- Rearrangement for `X` (extracted from Silverman's proof of *Advanced topics*,
Theorem V.3.1(c)): for `0 < ‖q‖ < ‖u‖ < 1`, the coefficients of the formal series
`TateCurve.X` evaluated at `u` sum to `Xₐ(u, q)`.

Proof sketch: first `u ∉ qᶻ`, since `u = qⁿ` contradicts `‖q‖ < ‖u‖ < 1` for every
`n : ℤ`; also the coefficient of `qᴺ` is bounded by `4σ₁(N)‖u‖⁻ᴺ ≤ 4N²‖u‖⁻ᴺ`, giving
absolute convergence. Expand each term of `Xₐ`: for `n ≥ 1`,
`qⁿu/(1 - qⁿu)² = ∑_{m ≥ 1} m qⁿᵐuᵐ` (geometric series, `‖qⁿu‖ < 1`); for `n ≤ -1`
with `N = -n`, the rational-function identity `v/(1-v)² = v⁻¹/(1-v⁻¹)²` gives
`qⁿu/(1 - qⁿu)² = ∑_{m ≥ 1} m qᴺᵐu⁻ᵐ` (`‖qᴺu⁻¹‖ < 1`); and
`-2s₁(q) = -2∑_N (∑_{d ∣ N} d) qᴺ`. All double series converge absolutely, so they may
be summed by powers of `q` (Fubini; the reindexing is `(|n|, m) ↦ (N, d) = (|n|m, m)`
with `d ∣ N`), and the coefficient of `qᴺ` is exactly `∑_{d ∣ N} d(uᵈ + u⁻ᵈ - 2)`. -/
theorem hasSum_X_eval {u q : ℂ} (h0 : 0 < ‖q‖) (h1 : ‖q‖ < ‖u‖) (h2 : ‖u‖ < 1) :
    HasSum (fun n : ℕ ↦ evalAt u ((PowerSeries.coeff n) X) * q ^ n) (XAn u q) :=
  sorry

/-- Rearrangement for `Y`: for `0 < ‖q‖ < ‖u‖ < 1`, the coefficients of the formal
series `TateCurve.Y` evaluated at `u` sum to `Yₐ(u, q)`.

Proof sketch: as for `hasSum_X_eval`, using `v²/(1-v)³ = ∑_{m ≥ 1} (m choose 2) vᵐ` for
the rows `n ≥ 1`, the rational-function identity `v²/(1-v)³ = -v⁻¹/(1-v⁻¹)³` together
with `v/(1-v)³ = ∑_{m ≥ 1} ((m+1) choose 2) vᵐ` for the rows `n ≤ -1`, and
`s₁(q) = ∑_N (∑_{d ∣ N} d) qᴺ` for the correction term. -/
theorem hasSum_Y_eval {u q : ℂ} (h0 : 0 < ‖q‖) (h1 : ‖q‖ < ‖u‖) (h2 : ‖u‖ < 1) :
    HasSum (fun n : ℕ ↦ evalAt u ((PowerSeries.coeff n) Y) * q ^ n) (YAn u q) :=
  sorry

/-! ### Coefficients of `a₄`, `a₆` and their evaluations

Helper lemmas computing `evalAt u ((coeff n) a₄)` and `evalAt u ((coeff n) a₆)`
explicitly (they are constants in `ℚ(u)`), together with the convergence of the
Lambert-type series `sₖ`. -/

/-- A natural-number cast in `ℚ(u)⟦q⟧` is `PowerSeries.C` of the corresponding constant. -/
private lemma natCast_eq_C (m : ℕ) :
    (m : (RatFunc ℚ)⟦X⟧) = PowerSeries.C (m : RatFunc ℚ) := by
  rw [show (m : (RatFunc ℚ)⟦X⟧) = algebraMap (RatFunc ℚ) (RatFunc ℚ)⟦X⟧ (m : RatFunc ℚ) from
    (map_natCast (algebraMap (RatFunc ℚ) (RatFunc ℚ)⟦X⟧) m).symm]
  rw [PowerSeries.algebraMap_apply]; simp

private lemma coeff_s (k n : ℕ) : (PowerSeries.coeff n) (s k) = ((σ k) n : RatFunc ℚ) := by
  simp [s]

private lemma coeff_five_mul_s (k n : ℕ) :
    (PowerSeries.coeff n) ((5 : (RatFunc ℚ)⟦X⟧) * s k)
      = (5 : RatFunc ℚ) * ((σ k) n : RatFunc ℚ) := by
  rw [show (5 : (RatFunc ℚ)⟦X⟧) = PowerSeries.C (5 : RatFunc ℚ) from natCast_eq_C 5,
    PowerSeries.coeff_C_mul, coeff_s]

private lemma coeff_seven_mul_s (k n : ℕ) :
    (PowerSeries.coeff n) ((7 : (RatFunc ℚ)⟦X⟧) * s k)
      = (7 : RatFunc ℚ) * ((σ k) n : RatFunc ℚ) := by
  rw [show (7 : (RatFunc ℚ)⟦X⟧) = PowerSeries.C (7 : RatFunc ℚ) from natCast_eq_C 7,
    PowerSeries.coeff_C_mul, coeff_s]

private lemma coeff_a₄ (n : ℕ) :
    (PowerSeries.coeff n) a₄ = (-5 : RatFunc ℚ) * ((σ 3) n : RatFunc ℚ) := by
  rw [a₄, show (-5 : (RatFunc ℚ)⟦X⟧) = PowerSeries.C (-5 : RatFunc ℚ) by rw [map_neg, map_ofNat],
    PowerSeries.coeff_C_mul, coeff_s]

private lemma coeff_a₆ (n : ℕ) :
    (PowerSeries.coeff n) a₆ =
      (12 : RatFunc ℚ)⁻¹ * -((5 : RatFunc ℚ) * ((σ 3) n : RatFunc ℚ) +
        (7 : RatFunc ℚ) * ((σ 5) n : RatFunc ℚ)) := by
  rw [a₆]
  simp only [PowerSeries.coeff_smul, map_neg, map_add]
  rw [coeff_five_mul_s, coeff_seven_mul_s]; ring

/-- Evaluating `RatFunc.C c` at `u` gives the constant `c`. -/
private lemma evalAt_C (u : ℂ) (c : ℚ) : evalAt u (RatFunc.C c) = (c : ℂ) := by
  rw [evalAt, RatFunc.eval_C]; simp

private lemma evalAt_coeff_a₄ (u : ℂ) (n : ℕ) :
    evalAt u ((PowerSeries.coeff n) a₄) = -5 * (σ 3 n : ℂ) := by
  have hc : (PowerSeries.coeff n) a₄ = RatFunc.C ((-5 : ℚ) * (σ 3 n : ℚ)) := by
    rw [coeff_a₄]; simp only [map_mul, map_neg, map_ofNat, map_natCast]
  rw [hc, evalAt_C]; push_cast; ring

private lemma evalAt_coeff_a₆ (u : ℂ) (n : ℕ) :
    evalAt u ((PowerSeries.coeff n) a₆) = 12⁻¹ * -(5 * (σ 3 n : ℂ) + 7 * (σ 5 n : ℂ)) := by
  have hc : (PowerSeries.coeff n) a₆
      = RatFunc.C ((12 : ℚ)⁻¹ * -(5 * (σ 3 n : ℚ) + 7 * (σ 5 n : ℚ))) := by
    rw [coeff_a₆]
    simp only [map_mul, map_inv₀, map_neg, map_add, map_ofNat, map_natCast]
  rw [hc, evalAt_C]; push_cast; ring

/-- The Lambert-type series `∑ σₖ(n)qⁿ` converges absolutely for `‖q‖ < 1`; this is the
convergence underlying the definition of `sAn`. The crude bound `σₖ(n) ≤ n^(k+1)` reduces
it to `∑ n^(k+1)‖q‖ⁿ < ∞`. -/
theorem summable_sigma_mul_pow (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (σ k n : ℂ) * q ^ n) := by
  apply Summable.of_norm
  have hb : Summable (fun n : ℕ => (n : ℝ) ^ (k + 1) * ‖q‖ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one (k + 1)
      (by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)])
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hb
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  gcongr
  exact_mod_cast ArithmeticFunction.sigma_le_pow_succ k n

/-- `HasSum` form of `summable_sigma_mul_pow`: `sAn k q = ∑ₙ σₖ(n)qⁿ`. -/
theorem hasSum_sigma_mul_pow (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (σ k n : ℂ) * q ^ n) (sAn k q) :=
  (summable_sigma_mul_pow k hq).hasSum

/-- The coefficients of the formal series `a₄` evaluated at any `u` sum to `-5s₃(q)`
for `‖q‖ < 1`. (The coefficients are constants, so this is just the convergence of
`∑ σ₃(n)qⁿ`.) -/
theorem hasSum_a₄_eval (u : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ evalAt u ((PowerSeries.coeff n) a₄) * q ^ n) (-5 * sAn 3 q) := by
  have key : (fun n : ℕ => evalAt u ((PowerSeries.coeff n) a₄) * q ^ n)
      = (fun n : ℕ => -5 * ((σ 3 n : ℂ) * q ^ n)) := by
    funext n; rw [evalAt_coeff_a₄]; ring
  rw [key]; exact (hasSum_sigma_mul_pow 3 hq).mul_left (-5)

/-- The coefficients of the formal series `a₆` evaluated at any `u` sum to
`-(5s₃(q) + 7s₅(q))/12` for `‖q‖ < 1`. -/
theorem hasSum_a₆_eval (u : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ evalAt u ((PowerSeries.coeff n) a₆) * q ^ n)
      (-(5 * sAn 3 q + 7 * sAn 5 q) / 12) := by
  have key : (fun n : ℕ => evalAt u ((PowerSeries.coeff n) a₆) * q ^ n)
      = (fun n : ℕ => (-(1 : ℂ) / 12) *
          (5 * ((σ 3 n : ℂ) * q ^ n) + 7 * ((σ 5 n : ℂ) * q ^ n))) := by
    funext n; rw [evalAt_coeff_a₆]; ring
  rw [key, show (-(5 * sAn 3 q + 7 * sAn 5 q) / 12)
      = (-(1 : ℂ) / 12) * (5 * sAn 3 q + 7 * sAn 5 q) by ring]
  exact (((hasSum_sigma_mul_pow 3 hq).mul_left 5).add
    ((hasSum_sigma_mul_pow 5 hq).mul_left 7)).mul_left (-(1 : ℂ) / 12)

/-! ## Descent to the formal power series ring -/

/-- Descent crux (uniqueness of coefficients of convergent complex power series): if a
complex power series `∑ₙ cₙq₀ⁿ` converges to `0` for every nonzero `q₀` with `‖q₀‖ < r`,
then all coefficients `cₙ` vanish.

Proof: form the one-variable formal series `p = ∑ cₙ Xⁿ`. Convergence at points of norm
`< r` bounds its radius of convergence below by `r/2 > 0`, so `p.sum` is analytic at `0`
(`FormalMultilinearSeries.hasFPowerSeriesOnBall`) and equals `∑ₙ cₙq₀ⁿ = 0` on the
punctured disc. By the identity theorem
(`AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`) `p.sum` vanishes on a full
neighbourhood of `0`, so `p = 0` (`HasFPowerSeriesAt.eq_zero_of_eventually`), whence each
`cₙ = p.coeff n = 0`. -/
theorem eq_zero_of_hasSum_zero {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < r → HasSum (fun n : ℕ => c n * q ^ n) 0) :
    ∀ n, c n = 0 := by
  set p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c with hp
  have hρ0 : (0 : ℝ) < r / 2 := by linarith
  set ρ : NNReal := ⟨r / 2, hρ0.le⟩ with hρdef
  have hρc : ‖((ρ : ℝ) : ℂ)‖ = (ρ : ℝ) := by
    rw [Complex.norm_real]; exact abs_of_nonneg hρ0.le
  have hρval : (ρ : ℝ) = r / 2 := rfl
  have hsum0 : HasSum (fun n => c n * ((ρ : ℝ) : ℂ) ^ n) 0 :=
    h _ (by rw [hρc, hρval]; exact hρ0) (by rw [hρc, hρval]; linarith)
  have hsummable : Summable (fun n => ‖p n‖ * (ρ : ℝ) ^ n) := by
    have hs : Summable (fun n => ‖c n * ((ρ : ℝ) : ℂ) ^ n‖) := summable_norm_iff.2 hsum0.summable
    refine hs.congr (fun n => ?_)
    rw [hp, FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, hρc]
  have hpos : 0 < p.radius := by
    have hρpos : (0 : NNReal) < ρ := by rw [← NNReal.coe_pos]; exact hρ0
    exact lt_of_lt_of_le (ENNReal.coe_pos.2 hρpos) (p.le_radius_of_summable_norm hsummable)
  have hFP : HasFPowerSeriesOnBall p.sum p 0 p.radius := p.hasFPowerSeriesOnBall hpos
  have hana : AnalyticAt ℂ p.sum 0 := hFP.analyticAt
  have hpunc : ∀ᶠ q in nhdsWithin (0 : ℂ) {0}ᶜ, p.sum q = 0 := by
    have hlt : ∀ᶠ q in nhdsWithin (0 : ℂ) {0}ᶜ, ‖q‖ < r :=
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr)
        (fun q hq => by simpa [Complex.dist_eq] using hq)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlt, self_mem_nhdsWithin] with q hqlt hqne
    have hq0 : 0 < ‖q‖ := norm_pos_iff.2 hqne
    have hval : p.sum q = ∑' n, c n * q ^ n := by
      have hps : p.sum q = FormalMultilinearSeries.ofScalarsSum c q := rfl
      rw [hps, FormalMultilinearSeries.ofScalars_sum_eq]
      simp only [smul_eq_mul]
    rw [hval]; exact (h q hq0 hqlt).tsum_eq
  rcases hana.eventually_eq_zero_or_eventually_ne_zero with heq | hne
  · have hp0 : p = 0 := hFP.hasFPowerSeriesAt.eq_zero_of_eventually heq
    intro n
    have hc : (FormalMultilinearSeries.ofScalars ℂ c).coeff n = c n :=
      FormalMultilinearSeries.coeff_ofScalars
    rw [← hc, ← hp, hp0]
    simp [FormalMultilinearSeries.coeff]
  · exact absurd (hpunc.and hne).exists (by rintro ⟨q, hq1, hq2⟩; exact hq2 hq1)

/-- A rational function over `ℚ` whose `evalAt`-values vanish at infinitely many complex
points is zero: away from the finitely many poles (roots of the denominator), vanishing
of `evalAt u F` forces `(num F)(u) = 0`, so the numerator has infinitely many roots and
is zero (`Polynomial.eq_zero_of_infinite_isRoot`). -/
theorem ratFunc_eq_zero_of_infinite_eval_zero (F : RatFunc ℚ) (S : Set ℂ) (hS : S.Infinite)
    (hev : ∀ u ∈ S, evalAt u F = 0) : F = 0 := by
  set g := algebraMap ℚ ℂ with hg
  have hginj : Function.Injective g := (algebraMap ℚ ℂ).injective
  rw [← RatFunc.num_eq_zero_iff]
  by_contra hnum
  have hD0 : F.denom.map g ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff hginj]; exact F.denom_ne_zero
  have hDfin : {x : ℂ | (F.denom.map g).IsRoot x}.Finite := Polynomial.finite_setOf_isRoot hD0
  have hSinf : (S \ {x | (F.denom.map g).IsRoot x}).Infinite := hS.sdiff hDfin
  have hroot : (S \ {x | (F.denom.map g).IsRoot x}) ⊆ {x | (F.num.map g).IsRoot x} := by
    rintro u ⟨huS, huD⟩
    have hden : (F.denom).eval₂ g u ≠ 0 := by
      rw [Polynomial.eval₂_eq_eval_map]; exact huD
    have hz := hev u huS
    simp only [evalAt, RatFunc.eval] at hz
    rw [div_eq_zero_iff] at hz
    rcases hz with h1 | h2
    · change (F.num.map g).IsRoot u
      rw [Polynomial.IsRoot.def, Polynomial.eval_map]; exact h1
    · exact absurd h2 hden
  have hnummap : F.num.map g = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ (hSinf.mono hroot)
  exact hnum ((Polynomial.map_eq_zero_iff hginj).1 hnummap)

/-- The descent lemma: a formal power series `F ∈ ℚ(u)⟦q⟧` vanishes provided that, for
infinitely many `u₀ : ℂ`, the evaluated series `∑ₙ Fₙ(u₀)q₀ⁿ` converges with sum `0`
for all sufficiently small nonzero `q₀`.

Proof sketch: fix `u₀`. The function `q₀ ↦ ∑ₙ Fₙ(u₀)q₀ⁿ` is analytic on `‖q₀‖ < r`
(a power series converging pointwise on a disc is analytic there) and vanishes on the
punctured disc, hence at `0` by continuity; by uniqueness of power series coefficients,
`Fₙ(u₀) = 0` for all `n` (`eq_zero_of_hasSum_zero`). So for each `n` the rational function
`Fₙ` vanishes at infinitely many points of `ℂ` (junk values at the finitely many poles of
`Fₙ` do not matter, as removing them leaves an infinite set), hence its numerator has
infinitely many roots and `Fₙ = 0` (`ratFunc_eq_zero_of_infinite_eval_zero`). -/
theorem eq_zero_of_forall_hasSum_zero (F : (RatFunc ℚ)⟦X⟧) (S : Set ℂ) (hS : S.Infinite)
    (h : ∀ u ∈ S, ∃ r > 0, ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < r →
      HasSum (fun n : ℕ ↦ evalAt u ((PowerSeries.coeff n) F) * q ^ n) 0) :
    F = 0 := by
  ext n
  rw [map_zero]
  refine ratFunc_eq_zero_of_infinite_eval_zero _ S hS (fun u huS => ?_)
  obtain ⟨r, hr, hsum⟩ := h u huS
  exact eq_zero_of_hasSum_zero hr hsum n

/-!
## Assembly

Proof sketch for `TateCurve.weierstrass_equation` from the above: apply
`eq_zero_of_forall_hasSum_zero` to `F = Y² + XY - X³ - a₄X - a₆` with
`S = (1/2, 1) ⊆ ℝ ⊆ ℂ` and `r = u₀` for each `u₀ ∈ S`. Since evaluation of
coefficients is multiplicative on Cauchy products, and all the evaluated series
converge absolutely for `‖q‖ < u₀` (by the coefficient bounds in `hasSum_X_eval`,
`hasSum_Y_eval` and Mertens-type results on Cauchy products of absolutely convergent
series, e.g. `summable_norm_sum_mul_antidiagonal_of_summable_norm`), the sum of the
evaluated series of `F` at `q₀` with `0 < ‖q₀‖ < u₀` equals

`y² + xy - x³ + 5s₃(q₀)x + (5s₃(q₀) + 7s₅(q₀))/12`

where `x = Xₐ(u₀, q₀)`, `y = Yₐ(u₀, q₀)` (by `hasSum_X_eval`, `hasSum_Y_eval`,
`hasSum_a₄_eval`, `hasSum_a₆_eval`), and this is `0` by `analytic_weierstrass`.
Hence `F = 0`, i.e. `Y² + XY = X³ + a₄X + a₆`.
-/

/-- The evaluated coefficient series of the "Weierstrass combination"
`F = Y² + XY - X³ - a₄X - a₆` sums to `0` for `0 < ‖q‖ < ‖u‖ < 1`.

This is the analytic heart of the assembly. Writing `x = Xₐ(u,q)`, `y = Yₐ(u,q)`, the
evaluated series of `X`, `Y`, `a₄`, `a₆` sum to `x`, `y`, `-5s₃(q)`,
`-(5s₃(q)+7s₅(q))/12` (`hasSum_X_eval`, `hasSum_Y_eval`, `hasSum_a₄_eval`,
`hasSum_a₆_eval`). Since (for `u` off the poles, i.e. `u ∉ {0} ∪ qᶻ`) evaluation at `u`
is a ring homomorphism on the coefficients and the evaluated series converge absolutely,
the Cauchy-product (Mertens) rule
`summable_norm_sum_mul_antidiagonal_of_summable_norm` gives that the evaluated series of
`F` sums to `y² + xy - x³ - (-5s₃)x - (-(5s₃+7s₅)/12) = y² + xy - x³ + 5s₃x +
(5s₃+7s₅)/12`, which is `0` by `analytic_weierstrass`. -/
theorem hasSum_weierstrass_eval {u q : ℂ} (h0 : 0 < ‖q‖) (h1 : ‖q‖ < ‖u‖) (h2 : ‖u‖ < 1) :
    HasSum (fun n : ℕ ↦ evalAt u
      ((PowerSeries.coeff n) (Y ^ 2 + X * Y - X ^ 3 - a₄ * X - a₆)) * q ^ n) 0 :=
  sorry

/-- The point `(X(u,q), Y(u,q))` satisfies the Weierstrass equation
`y² + xy = x³ + a₄x + a₆` of the Tate curve, as an identity in `ℚ(u)⟦q⟧`.

Proof: by `eq_zero_of_forall_hasSum_zero` it suffices that the combination
`F = Y² + XY - X³ - a₄X - a₆` has vanishing evaluated series at the infinitely many real
points `u ∈ (1/2, 1)`; for such `u` and `0 < ‖q‖ < u = ‖u‖ < 1` this is
`hasSum_weierstrass_eval`. -/
theorem weierstrass_equation : Y ^ 2 + X * Y = X ^ 3 + a₄ * X + a₆ := by
  have hF : (Y ^ 2 + X * Y - X ^ 3 - a₄ * X - a₆ : (RatFunc ℚ)⟦X⟧) = 0 := by
    refine eq_zero_of_forall_hasSum_zero _ (Complex.ofReal '' Set.Ioo (1 / 2 : ℝ) 1) ?_ ?_
    · exact (Set.infinite_image_iff Complex.ofReal_injective.injOn).2
        (Set.Ioo_infinite (by norm_num))
    · rintro u ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have hnu : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real]; exact abs_of_pos (by linarith)
      exact ⟨t, by linarith, fun q hq0 hqt =>
        hasSum_weierstrass_eval hq0 (by rw [hnu]; exact hqt) (by rw [hnu]; exact ht2)⟩
  linear_combination hF

end Blueprint

end TateCurve
