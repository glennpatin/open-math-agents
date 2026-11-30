import research.BSDShortTwist
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Frobenius traces of explicit quadratic twists

On an odd finite field, the good-reduction trace of a short elliptic curve
changes by the quadratic character of the twist parameter. Both traces use
the actual Mathlib point groups counted by the local Euler polynomial.
-/

namespace OMA.BSDTwistLocal

open WeierstrassCurve.Affine OMA.BSDShortTwist
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] (E : WeierstrassCurve.Affine k) [E.IsShortNF] [E.IsElliptic]

/-- The integer q + 1 − #E(k) used at a good prime. -/
noncomputable def trace (E : WeierstrassCurve.Affine k) : ℤ :=
  (Nat.card k : ℤ) + 1 - Nat.card E.Point

private def cubic (x : k) : k := x^3 + E.a₄*x + E.a₆

/-- Count the affine fibers of the x coordinate by the quadratic character,
including the point at infinity and the fibers with y = 0. -/
theorem trace_eq_char_sum (hk : ringChar k ≠ 2) :
    trace E = -∑ x : k, quadraticChar k (x^3 + E.a₄*x + E.a₆) := by
  classical
  have he (x y : k) : E.Equation x y ↔ y^2 = cubic E x := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [cubic]
  let fiberEquiv : {z : k × k // E.Equation z.1 z.2} ≃ (Σ x : k, {y : k // y^2 = cubic E x}) :=
    { toFun := fun z => ⟨z.1.1, z.1.2, (he _ _).mp z.2⟩
      invFun := fun z => ⟨(z.1, z.2.1), (he _ _).mpr z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc : Nat.card E.Point = (∑ x : k, Fintype.card {y : k // y^2 = cubic E x}) + 1 := by
    rw [Nat.card_congr (E.pointEquiv.trans fiberEquiv.optionCongr), Nat.card_eq_fintype_card,
      Fintype.card_option, Fintype.card_sigma]
  have hcount (x : k) : (Fintype.card {y : k // y^2 = cubic E x} : ℤ) =
      quadraticChar k (cubic E x) + 1 := by
    have H := quadraticChar_card_sqrts hk (cubic E x)
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card] at H
    rw [← Nat.card_eq_fintype_card]
    convert! H using 1
  rw [trace, hc, Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.card_eq_fintype_card]
  simp_rw [hcount]
  rw [Finset.sum_add_distrib]
  simp [cubic]

/-- Twisting multiplies the Frobenius trace by the quadratic character. -/
theorem trace_twist (hk : ringChar k ≠ 2) {d : k} (hd : d ≠ 0) :
    trace (twist E d) = quadraticChar k d * trace E := by
  classical
  let : (twist E d).IsShortNF := ⟨rfl, rfl, rfl⟩
  let := twist_elliptic E hd
  rw [trace_eq_char_sum _ hk, trace_eq_char_sum _ hk, mul_neg, Finset.mul_sum]
  apply congrArg Neg.neg
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ d hd) _ _ ?_
  intro x
  change quadraticChar k d * quadraticChar k (x^3 + E.a₄*x + E.a₆) =
    quadraticChar k ((d*x)^3 + (d^2*E.a₄)*(d*x) + d^3*E.a₆)
  rw [show (d*x)^3 + (d^2*E.a₄)*(d*x) + d^3*E.a₆ = d^3 * (x^3 + E.a₄*x + E.a₆) by ring,
    map_mul, show d^3 = d^2*d by ring, map_mul, quadraticChar_sq_one' hd, one_mul]


/-- Good-reduction quadratic factor over k. -/
noncomputable def goodPolynomial (W : WeierstrassCurve.Affine k) : Polynomial ℤ :=
  1 - Polynomial.C (trace W) * Polynomial.X + Polynomial.C (Nat.card k : ℤ) * Polynomial.X^2

omit [Fintype k] [DecidableEq k] in
/-- At a good place Mathlib's local polynomial is the factor computed from the
smooth reduction of its chosen minimal model. -/
theorem localPolynomial_of_good (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R k] [IsFractionRing R k] (W : WeierstrassCurve k)
    (hg : (W.minimal R).HasGoodReduction R) :
    W.localPolynomial R = goodPolynomial ((W.minimal R).reduction R).toAffine := by
  classical
  simp only [WeierstrassCurve.localPolynomial, if_pos hg, goodPolynomial, trace]

/-- At a nonsquare parameter the two point counts total 2(q+1). -/
theorem point_count_nonsquare (hk : ringChar k ≠ 2) {d : k} (hd : ¬ IsSquare d) :
    (Nat.card E.Point : ℤ) + Nat.card (twist E d).Point = 2 * (Nat.card k + 1 : ℤ) := by
  have h₀ : d ≠ 0 := by rintro rfl; exact hd IsSquare.zero
  have h := trace_twist E hk h₀
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr hd, neg_one_mul, trace, trace] at h
  linarith

/-- A square residue parameter leaves the good Euler polynomial unchanged. -/
theorem goodPolynomial_twist_square (hk : ringChar k ≠ 2) {d : k} (hd : d ≠ 0) (hs : IsSquare d) :
    goodPolynomial (twist E d) = goodPolynomial E := by
  simp only [goodPolynomial, trace_twist E hk hd, (quadraticChar_one_iff_isSquare hd).mpr hs, one_mul]

/-- For a nonsquare parameter the product is a polynomial in X² whose
linear-in-X² coefficient is −(a²−2q). -/
theorem goodPolynomial_product_nonsquare (hk : ringChar k ≠ 2) {d : k} (hd : ¬ IsSquare d) :
    goodPolynomial E * goodPolynomial (twist E d) =
      1 - Polynomial.C ((trace E)^2 - 2*(Nat.card k : ℤ)) * Polynomial.X^2 +
        Polynomial.C ((Nat.card k : ℤ)^2) * Polynomial.X^4 := by
  have h₀ : d ≠ 0 := by rintro rfl; exact hd IsSquare.zero
  simp only [goodPolynomial, trace_twist E hk h₀, quadraticChar_neg_one_iff_not_isSquare.mpr hd,
    neg_one_mul, map_neg, map_sub, map_pow, map_mul, map_ofNat]
  ring

end OMA.BSDTwistLocal
