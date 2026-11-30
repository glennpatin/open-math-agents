import research.BSDQuadraticDescent
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Explicit scaling on short Weierstrass models

For a separable quadratic extension in characteristic zero, the rank gained
by a short Weierstrass curve is the rank of its explicit quadratic twist,
assuming the upstairs point group is finitely generated. The final theorem
applies this identity to the half-unit band for weak BSD.

The change of coordinates $(x,y)\mapsto(u^2x,u^3y)$ respects the elliptic
curve group law, including vertical chords and tangent lines.
-/

namespace OMA.BSDShortTwist

open WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W V : WeierstrassCurve.Affine K) [W.IsShortNF] [V.IsShortNF]
variable (u : K) (hu : u ≠ 0) (h₄ : V.a₄ = u ^ 4 * W.a₄) (h₆ : V.a₆ = u ^ 6 * W.a₆)

private theorem nonsingular_short (x y : K) :
    W.Nonsingular x y ↔ y ^ 2 = x ^ 3 + W.a₄ * x + W.a₆ ∧ (3 * x ^ 2 + W.a₄ ≠ 0 ∨ 2 * y ≠ 0) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  simp only [W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF,
    zero_mul, mul_zero, add_zero, zero_sub, neg_ne_zero]

include hu h₄ h₆ in
private theorem scaled_nonsingular (x y : K) :
    V.Nonsingular (u ^ 2 * x) (u ^ 3 * y) ↔ W.Nonsingular x y := by
  rw [nonsingular_short, nonsingular_short, h₄, h₆,
    show (u^3 * y)^2 = u^6 * y^2 by ring,
    show (u^2 * x)^3 + (u^4 * W.a₄) * (u^2 * x) + u^6 * W.a₆ =
      u^6 * (x^3 + W.a₄*x + W.a₆) by ring,
    show 3 * (u^2 * x)^2 + u^4*W.a₄ = u^4 * (3*x^2+W.a₄) by ring,
    show 2*(u^3*y) = u^3*(2*y) by ring]
  simp [hu]

private def scalePoint : W.Point → V.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((scaled_nonsingular W V u hu h₄ h₆ x y).2 h)

variable [DecidableEq K]

include hu h₄ in
private theorem scaled_slope (x₁ x₂ y₁ y₂ : K) :
    V.slope (u^2*x₁) (u^2*x₂) (u^3*y₁) (u^3*y₂) = u * W.slope x₁ x₂ y₁ y₂ := by
  simp only [WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY,
    W.a₁_of_isShortNF, V.a₁_of_isShortNF, W.a₂_of_isShortNF, V.a₂_of_isShortNF,
    W.a₃_of_isShortNF, V.a₃_of_isShortNF, zero_mul, mul_zero, sub_zero, add_zero, h₄]
  rw [← mul_neg, ← mul_neg]
  simp only [mul_right_inj' (pow_ne_zero _ hu)]
  split_ifs <;> try rfl
  · simp
  · rw [show 3 * (u^2*x₁)^2 + u^4*W.a₄ = u^4*(3*x₁^2+W.a₄) by ring, ← mul_sub,
        mul_div_mul_comm, show u^4 / u^3 = u by field_simp]
  · rw [← mul_sub, ← mul_sub, mul_div_mul_comm, show u^3 / u^2 = u by field_simp]

include hu h₄ h₆ in
private theorem scalePoint_add (P Q : W.Point) :
    scalePoint W V u hu h₄ h₆ (P + Q) = scalePoint W V u hu h₄ h₆ P + scalePoint W V u hu h₄ h₆ Q := by
  cases P with
  | zero => simp [← Point.zero_def, scalePoint]
  | some x₁ y₁ H₁ =>
    cases Q with
    | zero => simp [← Point.zero_def, scalePoint]
    | some x₂ y₂ H₂ =>
      have hvertical : (u^2*x₁ = u^2*x₂ ∧ u^3*y₁ = V.negY (u^2*x₂) (u^3*y₂)) ↔
          (x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := by
        simp [WeierstrassCurve.Affine.negY, ← mul_neg, hu]
      by_cases hv : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · rw [Point.add_of_Y_eq hv.1 hv.2]
        change 0 = Point.some _ _ _ + Point.some _ _ _
        exact (Point.add_of_Y_eq (hvertical.mpr hv).1 (hvertical.mpr hv).2).symm
      · simp only [Point.add_some hv, scalePoint, Point.add_some (fun h => hv (hvertical.mp h)),
          Point.some.injEq, scaled_slope W V u hu h₄,
          WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
          W.a₁_of_isShortNF, W.a₂_of_isShortNF, W.a₃_of_isShortNF,
          V.a₁_of_isShortNF, V.a₂_of_isShortNF, V.a₃_of_isShortNF]
        constructor <;> ring

/-- Scaling both coordinates induces an additive equivalence of nonsingular point groups. -/
noncomputable def scaleEquiv : W.Point ≃+ V.Point :=
  AddEquiv.ofBijective
    ({ toFun := scalePoint W V u hu h₄ h₆
       map_zero' := rfl
       map_add' := scalePoint_add W V u hu h₄ h₆ } : W.Point →+ V.Point)
    (by
      constructor
      · rintro (_ | ⟨x,y,h⟩) (_ | ⟨x',y',h'⟩) heq
        · rfl
        · contradiction
        · contradiction
        · simp only [Point.some.injEq]
          exact ⟨mul_left_cancel₀ (pow_ne_zero 2 hu) (Point.some.inj heq).1,
             mul_left_cancel₀ (pow_ne_zero 3 hu) (Point.some.inj heq).2⟩
      · rintro (_ | ⟨x,y,h⟩)
        · exact ⟨0, rfl⟩
        · have hx : u^2 * (x / u^2) = x := by field_simp
          have hy : u^3 * (y / u^3) = y := by field_simp
          have hs := (scaled_nonsingular W V u hu h₄ h₆ (x / u^2) (y / u^3)).1
          refine ⟨.some _ _ (hs (by rwa [hx, hy])), ?_⟩
          change Point.some _ _ _ = _
          simpa only [Point.some.injEq] using And.intro hx hy)

section Quadratic

open OMA.BSDQuadraticDescent Filter Topology

variable {F : Type*} [Field F] [Algebra F K]
variable (E : WeierstrassCurve.Affine F) [E.IsShortNF]

/-- The ordinary short-model twist of y² = x³ + ax + b by d. -/
def twist (d : F) : WeierstrassCurve.Affine F :=
  ⟨0, 0, 0, d ^ 2 * E.a₄, d ^ 3 * E.a₆⟩

private instance twist_short (d : F) : (twist E d).IsShortNF := ⟨rfl, rfl, rfl⟩

/-- The discriminant of the d-twist is multiplied by the sixth power of d. -/
theorem twist_discriminant (d : F) : (twist E d).Δ = d^6 * E.Δ := by
  rw [(twist E d).Δ_of_isShortNF, E.Δ_of_isShortNF]
  change -16 * (4 * (d^2 * E.a₄)^3 + 27 * (d^3 * E.a₆)^2) = _
  ring

theorem twist_elliptic [E.IsElliptic] {d : F} (hd : d ≠ 0) : (twist E d).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, twist_discriminant]
  exact ((isUnit_iff_ne_zero.mpr hd).pow 6).mul E.isUnit_Δ

private instance baseChange_short : (E⁄K).IsShortNF where
  a₁ := by change algebraMap F K E.a₁ = 0; rw [E.a₁_of_isShortNF, map_zero]
  a₂ := by change algebraMap F K E.a₂ = 0; rw [E.a₂_of_isShortNF, map_zero]
  a₃ := by change algebraMap F K E.a₃ = 0; rw [E.a₃_of_isShortNF, map_zero]

variable (σ : K ≃ₐ[F] K) {d : F} {t : K}

/-- The isomorphism from the explicit twist becomes anti-equivariant when
the nontrivial automorphism negates the chosen square root of d. -/
theorem exists_twistEquiv (ht : t ≠ 0) (hsq : t ^ 2 = algebraMap F K d) (hσt : σ t = -t) :
    ∃ e : ((twist E d)⁄K).Point ≃+ (E⁄K).Point,
      ∀ P, onPoints E σ (e P) = -e (onPoints (twist E d) σ P) := by
  let u := t⁻¹
  have hu : u ≠ 0 := inv_ne_zero ht
  have hσu : σ u = -u := by simp [u, hσt]
  have h₄ : (E⁄K).a₄ = u^4 * ((twist E d)⁄K).a₄ := by
    change algebraMap F K E.a₄ = t⁻¹ ^ 4 * algebraMap F K (d^2 * E.a₄)
    rw [map_mul, map_pow, ← hsq]
    field_simp
  have h₆ : (E⁄K).a₆ = u^6 * ((twist E d)⁄K).a₆ := by
    change algebraMap F K E.a₆ = t⁻¹ ^ 6 * algebraMap F K (d^3 * E.a₆)
    rw [map_mul, map_pow, ← hsq]
    field_simp
  refine ⟨scaleEquiv _ _ u hu h₄ h₆, ?_⟩
  rintro (_ | ⟨x,y,h⟩)
  · rfl
  · change Point.some (σ (u^2*x)) (σ (u^3*y)) _ =
        Point.some (u^2*σ x) ((E⁄K).negY _ (u^3*σ y)) _
    simp only [Point.some.injEq, map_mul, map_pow, hσu, WeierstrassCurve.Affine.negY,
      (E⁄K).a₁_of_isShortNF, (E⁄K).a₃_of_isShortNF, zero_mul, sub_zero]
    constructor <;> ring

variable [DecidableEq F] [Algebra.IsQuadraticExtension F K] [Algebra.IsSeparable F K]

/-- The ranks of the base curve and its explicit twist add to the upstairs rank. -/
theorem finrank_explicit_twist [Module.Finite ℤ (E⁄K).Point] (hσ : σ ≠ 1)
    (ht : t ≠ 0) (hsq : t^2 = algebraMap F K d) (hσt : σ t = -t) :
    Module.finrank ℤ (E⁄K).Point =
      Module.finrank ℤ E.Point + Module.finrank ℤ (twist E d).Point := by
  obtain ⟨e, he⟩ := exists_twistEquiv E σ ht hsq hσt
  exact finrank_eq_add_twist E σ (twist E d) e hσ he


omit [DecidableEq F] [DecidableEq K] in
/-- A quadratic extension in characteristic zero supplies a nonsquare twist
parameter and an anti-invariant square root, for any nonidentity automorphism. -/
theorem exists_parameter [CharZero K] (hσ : σ ≠ 1) :
    ∃ d : F, ¬ IsSquare d ∧ ∃ t : K, t ≠ 0 ∧ t ^ 2 = algebraMap F K d ∧ σ t = -t := by
  have hc : Nat.card (K ≃ₐ[F] K) = 2 :=
    (IsGalois.card_aut_eq_finrank F K).trans (Algebra.IsQuadraticExtension.finrank_eq_two F K)
  have hpow : σ ^ 2 = 1 := by simpa only [hc] using (pow_card_eq_one' (x := σ))
  have hi : Function.Involutive σ := fun x =>
    DFunLike.congr_fun (show σ * σ = 1 by simpa only [pow_two] using hpow) x
  obtain ⟨x, hx⟩ : ∃ x, x ≠ σ x := by
    by_contra! h
    exact hσ (AlgEquiv.ext fun x => (h x).symm)
  let t := x - σ x
  have ht : t ≠ 0 := sub_ne_zero.mpr hx
  have hσt : σ t = -t := by simp only [t, map_sub, hi x, neg_sub]
  have hnf : σ t ≠ t := by
    intro h
    have h₂ : 2*t = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (h.symm.trans hσt)
    exact ht ((mul_eq_zero.mp h₂).resolve_left (by norm_num))
  have hr : t^2 ∈ Set.range (algebraMap F K) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := F) _).mpr
    intro τ
    by_cases hτ : τ = 1
    · simp [hτ]
    · have heq := ((Nat.card_eq_two_iff' (1 : K ≃ₐ[F] K)).mp hc).unique hτ hσ
      simp [heq, hσt]
  obtain ⟨d, hd⟩ := hr
  refine ⟨d, ?_, t, ht, hd.symm, hσt⟩
  rintro ⟨c, hc'⟩
  have hs : t^2 = (algebraMap F K c)^2 := by rw [← hd, hc', map_mul, pow_two]
  apply hnf
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · rw [h, σ.commutes]
  · rw [h, map_neg, σ.commutes]

omit [DecidableEq F] [DecidableEq K] [Algebra.IsSeparable F K] in
/-- A square root of a nonsquare generates the given quadratic extension. -/
theorem adjoin_root_eq_top (hd : ¬ IsSquare d) (hsq : t^2 = algebraMap F K d) :
    IntermediateField.adjoin F {t} = ⊤ := by
  have hi := IntermediateField.isSimpleOrder_of_finrank_prime F K
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F K]; decide)
  apply (hi.eq_bot_or_eq_top (IntermediateField.adjoin F {t})).resolve_left
  intro h
  have hm := IntermediateField.mem_adjoin_simple_self F t
  rw [h] at hm
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hm
  apply hd
  refine ⟨c, (algebraMap F K).injective ?_⟩
  simpa only [map_mul, pow_two] using hsq.symm

/-- For every separable quadratic extension in characteristic zero there is a
nonsquare d in the base field whose explicit twist accounts for the rank gain. -/
theorem exists_rank_twist [CharZero K] [Module.Finite ℤ (E⁄K).Point] :
    ∃ d : F, ¬ IsSquare d ∧
      Module.finrank ℤ (E⁄K).Point = Module.finrank ℤ E.Point + Module.finrank ℤ (twist E d).Point := by
  have hc : Nat.card (K ≃ₐ[F] K) = 2 :=
    (IsGalois.card_aut_eq_finrank F K).trans (Algebra.IsQuadraticExtension.finrank_eq_two F K)
  obtain ⟨σ, hσ, _⟩ := (Nat.card_eq_two_iff' (1 : K ≃ₐ[F] K)).mp hc
  obtain ⟨d, hd, t, ht, hsq, hσt⟩ := exists_parameter σ hσ
  exact ⟨d, hd, finrank_explicit_twist E σ hσ ht hsq hσt⟩

variable [NumberField F] [NumberField K]

/-- Quadratic base change for the half-unit BSD band, for an explicit twist. -/
theorem band_explicit_twist [Module.Finite ℤ (E⁄K).Point] (hσ : σ ≠ 1)
    (ht : t ≠ 0) (hsq : t^2 = algebraMap F K d) (hσt : σ t = -t)
    {L A B : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E⁄K) L)
    (hA : HasseWeil.HasMeromorphicContinuation E A)
    (hB : HasseWeil.HasMeromorphicContinuation (twist E d) B)
    (hfac : ∀ s : ℂ, 3 / 2 < s.re → (E⁄K).LSeries s = E.LSeries s * (twist E d).LSeries s)
    (ha : meromorphicOrderAt A 1 = Module.finrank ℤ E.Point)
    (hb : meromorphicOrderAt B 1 = Module.finrank ℤ (twist E d).Point) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L x).re - (Module.finrank ℤ (E⁄K).Point : ℝ)| ≤ 1/2 := by
  obtain ⟨e, he⟩ := exists_twistEquiv E σ ht hsq hσt
  exact band_of_quadratic_twist E σ (twist E d) e hσ he hL hA hB hfac ha hb


/-- For any quadratic extension of number fields the parameter, the twist, and
the rank decomposition are obtained from the extension itself. Once the two
base-field rank equalities and the Euler-product factorization are supplied,
the product continues the upstairs L-series and every continuation obeys H2. -/
theorem quadratic_twist_criterion [E.IsElliptic] [Module.Finite ℤ (E⁄K).Point] :
    ∃ d : F, ¬ IsSquare d ∧
      (∃ t : K, t^2 = algebraMap F K d ∧ IntermediateField.adjoin F {t} = ⊤) ∧
      (twist E d).IsElliptic ∧
      Module.finrank ℤ (E⁄K).Point = Module.finrank ℤ E.Point + Module.finrank ℤ (twist E d).Point ∧
      ∀ A B : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E A →
        HasseWeil.HasMeromorphicContinuation (twist E d) B →
        (∀ s : ℂ, 3 / 2 < s.re → (E⁄K).LSeries s = E.LSeries s * (twist E d).LSeries s) →
        meromorphicOrderAt A 1 = Module.finrank ℤ E.Point →
        meromorphicOrderAt B 1 = Module.finrank ℤ (twist E d).Point →
        HasseWeil.HasMeromorphicContinuation (E⁄K) (A * B) ∧
        ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation (E⁄K) L →
          ∃ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
            |(((x : ℂ) - 1) * logDeriv L x).re - (Module.finrank ℤ (E⁄K).Point : ℝ)| ≤ 1/2 := by
  have hc : Nat.card (K ≃ₐ[F] K) = 2 :=
    (IsGalois.card_aut_eq_finrank F K).trans (Algebra.IsQuadraticExtension.finrank_eq_two F K)
  obtain ⟨σ, hσ, _⟩ := (Nat.card_eq_two_iff' (1 : K ≃ₐ[F] K)).mp hc
  obtain ⟨d, hd, t, ht, hsq, hσt⟩ := exists_parameter σ hσ
  have hd₀ : d ≠ 0 := by rintro rfl; exact hd ⟨0, by simp⟩
  refine ⟨d, hd, ⟨t, hsq, adjoin_root_eq_top hd hsq⟩, twist_elliptic E hd₀,
    finrank_explicit_twist E σ hσ ht hsq hσt, ?_⟩
  intro A B hA hB hfac ha hb
  exact ⟨continuation_product E (twist E d) hA hB hfac, fun L hL =>
    (band_explicit_twist E σ hσ ht hsq hσt hL hA hB hfac ha hb).frequently⟩

end Quadratic

end OMA.BSDShortTwist
