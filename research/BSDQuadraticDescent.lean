import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import FormalConjectures.Wikipedia.HasseWeil
import Mathlib.FieldTheory.Galois.Basic

/-!
# Fixed and anti-fixed Mordell–Weil ranks

An integral involution splits the rank of a finitely generated abelian group even
in the presence of 2-torsion. This applies to conjugation on rational points after
base change. The analytic application compares the order of a factored
meromorphic germ with that integral rank.
-/

namespace OMA.BSDQuadraticDescent

open Filter Topology

variable {M : Type*} [AddCommGroup M]

/-- The integral points fixed by the involution. -/
def fixed (σ : M →ₗ[ℤ] M) : Submodule ℤ M := (σ - LinearMap.id).ker

/-- The integral points on which the involution acts by negation. -/
def antiFixed (σ : M →ₗ[ℤ] M) : Submodule ℤ M := (σ + LinearMap.id).ker

theorem finrank_split [Module.Finite ℤ M] (σ : M →ₗ[ℤ] M) (hσ : Function.Involutive σ) :
    Module.finrank ℤ M = Module.finrank ℤ (fixed σ) + Module.finrank ℤ (antiFixed σ) := by
  let f : M →ₗ[ℤ] antiFixed σ := (LinearMap.id - σ).codRestrict (antiFixed σ) (by
    intro x
    change σ (x - σ x) + (x - σ x) = 0
    rw [map_sub, hσ]
    abel)
  have hf : f.ker = fixed σ := by
    ext x
    change ((f x : antiFixed σ) = 0) ↔ σ x - x = 0
    rw [← Subtype.coe_inj]
    change x - σ x = 0 ↔ σ x - x = 0
    simpa only [sub_eq_zero] using (eq_comm (a := x) (b := σ x))
  have ht : Module.IsTorsion ℤ (antiFixed σ ⧸ f.range) := by
    intro q
    obtain ⟨y, rfl⟩ := f.range.mkQ_surjective q
    refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by decide : (2 : ℤ) ≠ 0)⟩, ?_⟩
    change (2 : ℤ) • (f.range.mkQ y) = 0
    rw [← map_smul]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨y.val, Subtype.ext ?_⟩
    have hy : σ y.val + y.val = 0 := y.property
    change y.val - σ y.val = (2 : ℤ) • y.val
    rw [eq_neg_of_add_eq_zero_left hy, sub_neg_eq_add]
    rw [show (2 : ℤ) = 1 + 1 by decide, add_smul, one_smul]
  have hr := f.range.finrank_quotient_add_finrank
  rw [ht.finrank_eq_zero, zero_add] at hr
  have hk := f.ker.finrank_quotient_add_finrank
  rw [f.quotKerEquivRange.finrank_eq, hr, hf, add_comm] at hk
  exact hk.symm


-- The local residue argument is due to @ijohanne (upstream PR #118499).
-- The right-hand band proof builds on PR #130475 and team note #511032.
private theorem log_derivative_residue (f : ℂ → ℂ) (hm : MeromorphicAt f 1)
    (hf : meromorphicOrderAt f 1 ≠ ⊤) :
    Tendsto (fun z : ℂ => (z - 1) * logDeriv f z) (𝓝[≠] 1)
      (𝓝 ((meromorphicOrderAt f 1).untop₀ : ℂ)) := by
  let m := (meromorphicOrderAt f 1).untop₀
  obtain ⟨g, hg, hne, hfac⟩ := (meromorphicOrderAt_ne_top_iff hm).mp hf
  have hlog : ContinuousAt (logDeriv g) 1 := hg.deriv.continuousAt.div hg.continuousAt hne
  have hlim : Tendsto (fun z : ℂ => (m : ℂ) + (z - 1) * logDeriv g z)
      (𝓝[≠] 1) (𝓝 (m : ℂ)) := by
    have hc : ContinuousAt (fun z : ℂ => (m : ℂ) + (z - 1) * logDeriv g z) 1 :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hlog)
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1} : Set ℂ)ᶜ))
    simpa only [sub_self, zero_mul, add_zero] using ht
  apply hlim.congr'
  have hfac' : f =ᶠ[𝓝[≠] 1] fun z => (z-1)^m * g z := hfac
  filter_upwards [logDeriv_congr_nhdsNE hfac', self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds hg.eventually_analyticAt,
    eventually_nhdsWithin_of_eventually_nhds (hg.continuousAt.eventually_ne hne)] with z he hz ha hn
  have hbase : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hd : DifferentiableAt ℂ (fun u : ℂ => u - 1) z := by fun_prop
  rw [he, logDeriv_mul (f := fun u : ℂ => (u - 1)^m) (g := g) z (zpow_ne_zero _ hbase) hn
    (hd.zpow (Or.inl hbase)) ha.differentiableAt,
    logDeriv_fun_zpow hd m]
  have deriv_sub : deriv (fun u : ℂ => u - 1) z = 1 := by simp
  rw [logDeriv_apply (fun u : ℂ => u - 1), deriv_sub]
  field_simp [hbase]

private theorem real_approach :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change (x : ℂ) ≠ 1
    exact_mod_cast (ne_of_gt hx)

-- Uses the order-to-band observation in team note #511032.
/-- Converse of `recover_order` in the reduction: a finite order `r` at `1` gives the observable. -/
private theorem band_of_order {L : ℂ → ℂ} (hm : MeromorphicAt L 1) (r : ℕ)
    (h : meromorphicOrderAt L 1 = r) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).re - (r : ℝ)| ≤ 1/2 := by
  have hf : meromorphicOrderAt L 1 ≠ ⊤ := by rw [h]; exact WithTop.coe_ne_top
  have hu : ((meromorphicOrderAt L 1).untop₀ : ℂ) = (r : ℂ) := by rw [h]; simp
  have ht := (log_derivative_residue L hm hf).comp real_approach
  rw [hu] at ht
  have hre : Tendsto (fun x : ℝ => (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re) (𝓝[>] 1)
      (𝓝 (r : ℝ)) := by
    have h0 : Tendsto (fun x : ℝ => (((x : ℂ) - 1) * logDeriv L (x : ℂ)).re) (𝓝[>] 1)
        (𝓝 ((r : ℂ).re)) := (Complex.continuous_re.tendsto (r : ℂ)).comp ht
    rwa [Complex.natCast_re] at h0
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 1,
      |(((x : ℂ) - 1) * logDeriv L (x : ℂ)).re - (r : ℝ)| ≤ 1/2 := by
    filter_upwards [hre.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2))]
      with x hx
    rw [Real.dist_eq] at hx
    exact hx.le
  have h2 : ∀ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 :=
    real_approach.eventually ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).mp hf)
  exact h2.and h1

section Quadratic

open WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable [DecidableEq F] [DecidableEq K]
variable (E : WeierstrassCurve.Affine F) (σ : K ≃ₐ[F] K)

/-- Conjugation acts on points of the base-changed curve through their coordinates. -/
noncomputable def onPoints : (E⁄K).Point →ₗ[ℤ] (E⁄K).Point :=
  (Point.map (W' := E) σ.toAlgHom).toIntLinearMap

variable [Algebra.IsQuadraticExtension F K] [Algebra.IsSeparable F K]

omit [DecidableEq F] [DecidableEq K] in
private theorem card_aut : Nat.card (K ≃ₐ[F] K) = 2 :=
  (IsGalois.card_aut_eq_finrank F K).trans (Algebra.IsQuadraticExtension.finrank_eq_two F K)

omit [DecidableEq F] in
theorem onPoints_involutive : Function.Involutive (onPoints E σ) := by
  have hpow : σ ^ 2 = 1 := by
    simpa only [card_aut (F := F) (K := K)] using (pow_card_eq_one' (x := σ))
  have hcomp : σ.toAlgHom.comp σ.toAlgHom = AlgHom.id F K := by
    ext x
    exact DFunLike.congr_fun (show σ * σ = 1 by simpa only [pow_two] using hpow) x
  intro P
  change Point.map σ.toAlgHom (Point.map σ.toAlgHom P) = P
  rw [Point.map_map, hcomp]
  cases P <;> rfl

omit [DecidableEq F] [DecidableEq K] in
private theorem descends (hσ : σ ≠ 1) {x : K} (hx : σ x = x) :
    x ∈ Set.range (algebraMap F K) := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F := F) x).mpr
  intro τ
  by_cases hτ : τ = 1
  · simp [hτ]
  · have hu := (Nat.card_eq_two_iff' (1 : K ≃ₐ[F] K)).mp (card_aut (F := F) (K := K))
    simpa only [hu.unique hτ hσ] using hx

/-- For a nonidentity quadratic automorphism, the fixed subgroup is exactly
the image of the original curve's point group, including its torsion. -/
theorem range_baseChange_eq_fixed (hσ : σ ≠ 1) :
    (Point.map (W' := E) (Algebra.ofId F K)).toIntLinearMap.range = fixed (onPoints E σ) := by
  ext P
  constructor
  · rintro ⟨Q, rfl⟩
    apply sub_eq_zero.mpr
    exact Point.map_baseChange σ.toAlgHom Q
  · intro hP
    have h : Point.map σ.toAlgHom P = P := sub_eq_zero.mp hP
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y hxy =>
      obtain ⟨hx, hy⟩ := Point.some.inj h
      obtain ⟨x₀, rfl⟩ := descends σ hσ hx
      obtain ⟨y₀, rfl⟩ := descends σ hσ hy
      exact ⟨.some x₀ y₀ ((E.baseChange_nonsingular (Algebra.ofId F K).injective ..).mp hxy), rfl⟩

/-- The rank gained over a quadratic extension is the rank of the subgroup
of points whose conjugate is their negative. -/
theorem finrank_quadratic_baseChange [Module.Finite ℤ (E⁄K).Point] (hσ : σ ≠ 1) :
    Module.finrank ℤ (E⁄K).Point =
      Module.finrank ℤ E.Point + Module.finrank ℤ (antiFixed (onPoints E σ)) := by
  rw [finrank_split (onPoints E σ) (onPoints_involutive E σ),
    ← range_baseChange_eq_fixed E σ hσ]
  congr 1
  exact LinearMap.finrank_range_of_inj (Point.map_injective _)


variable (T : WeierstrassCurve.Affine F) (e : (T⁄K).Point ≃+ (E⁄K).Point)

omit [DecidableEq F] [Algebra.IsQuadraticExtension F K] [Algebra.IsSeparable F K] in
/-- A twist isomorphism that changes sign under conjugation carries the fixed
points of the twisted curve onto the anti-fixed points of the original curve. -/
noncomputable def twistFixedEquiv
    (he : ∀ P, onPoints E σ (e P) = -e (onPoints T σ P)) :
    fixed (onPoints T σ) ≃ₗ[ℤ] antiFixed (onPoints E σ) :=
  e.toIntLinearEquiv.ofSubmodules _ _ (by
    ext P
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      have h : onPoints T σ Q = Q := sub_eq_zero.mp hQ
      change onPoints E σ (e Q) + e Q = 0
      rw [he, h, neg_add_cancel]
    · intro hP
      obtain ⟨Q, rfl⟩ := e.surjective P
      refine ⟨Q, ?_, rfl⟩
      apply sub_eq_zero.mpr
      apply e.injective
      have h := eq_neg_of_add_eq_zero_left
        (show onPoints E σ (e Q) + e Q = 0 from hP)
      change e (onPoints T σ Q) = e Q
      simpa only [he, neg_inj] using h)

/-- An arithmetic rank formula given the usual quadratic twist isomorphism
on points over the extension. -/
theorem finrank_eq_add_twist [Module.Finite ℤ (E⁄K).Point] (hσ : σ ≠ 1)
    (he : ∀ P, onPoints E σ (e P) = -e (onPoints T σ P)) :
    Module.finrank ℤ (E⁄K).Point = Module.finrank ℤ E.Point + Module.finrank ℤ T.Point := by
  rw [finrank_quadratic_baseChange E σ hσ, ← (twistFixedEquiv E σ T e he).finrank_eq,
    ← range_baseChange_eq_fixed T σ hσ]
  congr 1
  exact LinearMap.finrank_range_of_inj (Point.map_injective _)

variable [NumberField F] [NumberField K]

omit [DecidableEq F] [DecidableEq K] [Algebra.IsQuadraticExtension F K] [Algebra.IsSeparable F K] in
/-- A factorization on the half-plane of convergence constructs the
meromorphic continuation of the base-changed L-series. -/
theorem continuation_product (T : WeierstrassCurve.Affine F) {A B : ℂ → ℂ}
    (hA : HasseWeil.HasMeromorphicContinuation E A)
    (hB : HasseWeil.HasMeromorphicContinuation T B)
    (hfac : ∀ s : ℂ, 3 / 2 < s.re → (E⁄K).LSeries s = E.LSeries s * T.LSeries s) :
    HasseWeil.HasMeromorphicContinuation (E⁄K) (A * B) := by
  refine ⟨hA.1.mul hB.1, ?_⟩
  intro s hs
  exact (congrArg₂ (· * ·) (hA.2 s hs) (hB.2 s hs)).trans (hfac s hs).symm

/-- Transfer the two rank equalities over the base field to the curve over
the quadratic extension. It suffices to factor the original Euler-product
L-series on its half-plane of convergence. -/
theorem order_eq_rank_of_quadratic_twist [Module.Finite ℤ (E⁄K).Point] (hσ : σ ≠ 1)
    (he : ∀ P, onPoints E σ (e P) = -e (onPoints T σ P))
    {L A B : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E⁄K) L)
    (hA : HasseWeil.HasMeromorphicContinuation E A)
    (hB : HasseWeil.HasMeromorphicContinuation T B)
    (hfac : ∀ s : ℂ, 3 / 2 < s.re → (E⁄K).LSeries s = E.LSeries s * T.LSeries s)
    (ha : meromorphicOrderAt A 1 = Module.finrank ℤ E.Point)
    (hb : meromorphicOrderAt B 1 = Module.finrank ℤ T.Point) :
    meromorphicOrderAt L 1 = Module.finrank ℤ (E⁄K).Point := by
  have hAB := continuation_product E T hA hB hfac
  rw [meromorphicOrderAt_congr (hL.unique hAB 1), meromorphicOrderAt_mul (hA.1 1) (hB.1 1),
    ha, hb, finrank_eq_add_twist E σ T e hσ he, Nat.cast_add]

/-- The eventual form of the assigned half-unit band. -/
theorem band_of_quadratic_twist [Module.Finite ℤ (E⁄K).Point] (hσ : σ ≠ 1)
    (he : ∀ P, onPoints E σ (e P) = -e (onPoints T σ P))
    {L A B : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation (E⁄K) L)
    (hA : HasseWeil.HasMeromorphicContinuation E A)
    (hB : HasseWeil.HasMeromorphicContinuation T B)
    (hfac : ∀ s : ℂ, 3 / 2 < s.re → (E⁄K).LSeries s = E.LSeries s * T.LSeries s)
    (ha : meromorphicOrderAt A 1 = Module.finrank ℤ E.Point)
    (hb : meromorphicOrderAt B 1 = Module.finrank ℤ T.Point) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, L (x : ℂ) ≠ 0 ∧
      |(((x : ℂ) - 1) * logDeriv L x).re - (Module.finrank ℤ (E⁄K).Point : ℝ)| ≤ 1 / 2 :=
  band_of_order (hL.1 1) _ (order_eq_rank_of_quadratic_twist E σ T e hσ he hL hA hB hfac ha hb)

end Quadratic

end OMA.BSDQuadraticDescent
