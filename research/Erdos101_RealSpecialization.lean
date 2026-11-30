import research.Erdos101_FixedMarkings
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Finite-field models of real marked configurations

The specialization argument uses finite type algebras over the integers. Compare
Vu, M. M. Wood and P. M. Wood, *Mapping incidences*, JLMS 84 (2011), 433–445.
-/

namespace RealMarkModel
open Finset

private theorem intJacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hp
  by_cases h : P = ⊥
  · subst P
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    have unit := Ideal.mem_jacobson_bot.mp hx x
    rcases Int.isUnit_eq_one_or unit with h | h
    · nlinarith [sq_nonneg x]
    · nlinarith [sq_nonneg x]
  · let _ : P.IsMaximal := hp.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- Any field which is finitely generated as a ring is a finite field. -/
theorem finite_field_of_finiteType (K : Type*) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  let _ := intJacobson
  let _ := finite_of_finite_type_of_isJacobsonRing ℤ K
  let ker := RingHom.ker (algebraMap ℤ K)
  have hmax : ker.IsMaximal := Algebra.ker_algebraMap_isMaximal_of_isIntegral ℤ K
  have hn := Ring.ne_bot_of_isMaximal_of_not_isField hmax Int.not_isField
  obtain ⟨a,ha,hnz⟩ := ker.ne_bot_iff.mp hn
  have zero : (a : K) = 0 := ha
  apply Module.finite_of_fg_torsion
  intro x
  refine ⟨⟨a,mem_nonZeroDivisors_of_ne_zero hnz⟩,?_⟩
  change a • x = 0
  rw [zsmul_eq_mul,zero,zero_mul]

/-- A homomorphism defined on one subring of the real numbers. -/
structure Model where
  R : Subalgebra ℤ ℝ
  K : Type
  [fieldK : Field K]
  [finiteK : Finite K]
  map : R →+* K

attribute [instance] Model.fieldK Model.finiteK

/-- A convenient evaluation on real numbers known to belong to the chosen subring. -/
noncomputable def Model.eval (M : Model) (x : ℝ) : M.K := by
  classical
  exact if h : x ∈ M.R then M.map ⟨x,h⟩ else 0

theorem Model.eval_mem (M : Model) {x : ℝ} (h : x ∈ M.R) :
    M.eval x = M.map ⟨x,h⟩ := by
  classical
  simp [Model.eval,h]

def Model.covers (M : Model) (s : Finset ℝ) : Prop :=
  ∀ x ∈ s, x ∈ M.R ∧ (x ≠ 0 → M.eval x ≠ 0)

/-- All specified nonzero real numbers survive in one finite field, whose
characteristic can be required to exceed any prescribed bound. -/
theorem exists_model (s : Finset ℝ) (N : ℕ) :
    ∃ M : Model, M.covers s ∧ ∀ k : ℕ, 0 < k → k ≤ N → (k : M.K) ≠ 0 := by
  classical
  let t := s ∪ (Finset.range (N+1)).image (fun k : ℕ => (k : ℝ))
  let g := t ∪ t.image Inv.inv
  let R := Algebra.adjoin ℤ (↑g : Set ℝ)
  let _ : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite g.finite_toSet
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  let _ := hm
  let _ := Ideal.Quotient.field m
  have ftype : Algebra.FiniteType ℤ (R ⧸ m) := by
    convert! Algebra.FiniteType.quotient ℤ m using 1
  have finiteQ : Finite (R ⧸ m) := @finite_field_of_finiteType _ (Ideal.Quotient.field m) (by convert! ftype using 1)
  let M : Model := ⟨R,R ⧸ m,Ideal.Quotient.mk m⟩
  have keep {x : ℝ} (h : x ∈ t) : x ∈ R :=
    Algebra.subset_adjoin (Finset.mem_union_left _ h : x ∈ g)
  have good {x : ℝ} (h : x ∈ t) (hn : x ≠ 0) : M.eval x ≠ 0 := by
    have invMem : x⁻¹ ∈ R :=
      Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,h,rfl⟩) : x⁻¹ ∈ g)
    have prodOne : (⟨x,keep h⟩ : R) * ⟨x⁻¹,invMem⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hn)
    have mapped := congrArg M.map prodOne
    rw [map_mul,map_one] at mapped
    rw [Model.eval_mem M (keep h)]
    exact fun hz => (one_ne_zero : (1 : M.K) ≠ 0) (by simpa [hz] using mapped.symm)
  refine ⟨M,fun x hx => ⟨keep (Finset.mem_union_left _ hx),good (Finset.mem_union_left _ hx)⟩,?_⟩
  intro k hk hN
  have h : (k : ℝ) ∈ t := Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨k,Finset.mem_range.mpr (by omega),rfl⟩)
  have hz := good h (by exact_mod_cast hk.ne')
  rw [Model.eval_mem M (keep h)] at hz
  exact_mod_cast (show M.map (k : R) ≠ 0 from hz)


open Matrix
open scoped Matrix

/-- Compatibility means the right kernel contains a vector with every coordinate nonzero. -/
def compatible {F I J : Type*} [Field F] [Fintype J] (A : Matrix I J F) : Prop :=
  ∃ v : J → F, (∀ j, v j ≠ 0) ∧ A *ᵥ v = 0

theorem obstruction {F I J : Type*} [Field F] [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J F) (j : J) (w : I → F) (h : w ᵥ* A = Pi.single j 1) :
    ¬ compatible A := by
  rintro ⟨v,hv,ker⟩
  apply hv j
  calc
    v j = Pi.single j 1 ⬝ᵥ v := (single_one_dotProduct _ _).symm
    _ = w ⬝ᵥ (A *ᵥ v) := by rw [Matrix.dotProduct_mulVec,h]
    _ = 0 := by simp [ker]

private theorem dual_coordinates {F I : Type*} [Field F] [Fintype I] [DecidableEq I]
    (g : Module.Dual F (I → F)) (v : I → F) :
    g v = ∑ i, g (Pi.single i 1) * v i := by
  have h : ∑ i, v i • (Pi.single i 1 : I → F) = v := by
    ext i
    simp [Pi.single_apply]
  calc
    g v = g (∑ i, v i • (Pi.single i 1 : I → F)) := congrArg g h.symm
    _ = _ := by simp [mul_comm]

/-- A failed real system has a finite certificate: a linear combination of rows
is a coordinate vector. Its nonzero entry is exactly one. -/
theorem real_obstruction {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) (h : ¬ compatible A) : ∃ (j : J) (w : I → ℝ), w ᵥ* A = Pi.single j 1 := by
  classical
  let f := A.mulVecLin
  have missing : ¬ ∀ j : J, ∃ v ∈ LinearMap.ker f, v j ≠ 0 := by
    intro witnesses
    obtain ⟨v,ker,nz⟩ := MarkTransfer.avoid (LinearMap.ker f) Finset.univ
      (fun F _ => Infinite.exists_notMem_finset F) (fun j _ => witnesses j)
    exact h ⟨v,fun j => nz j (Finset.mem_univ _),ker⟩
  obtain ⟨j,hj⟩ := not_forall.mp missing
  let coord : Module.Dual ℝ (J → ℝ) := LinearMap.proj j
  have ann : coord ∈ (LinearMap.ker f).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator coord).mpr (fun v hv => not_ne_iff.mp (fun nz => hj ⟨v,hv,nz⟩))
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at ann
  obtain ⟨g,hg⟩ := ann
  refine ⟨j,fun i => g (Pi.single i 1),?_⟩
  ext k
  have form := LinearMap.congr_fun hg (Pi.single k 1)
  change g (A *ᵥ Pi.single k 1) = (Pi.single k 1 : J → ℝ) j at form
  rw [Matrix.mulVec_single_one,dual_coordinates] at form
  simpa [Matrix.vecMul,dotProduct,Pi.single_apply,eq_comm] using form


@[simp] theorem Model.eval_zero (M : Model) : M.eval 0 = 0 :=
  (M.eval_mem M.R.zero_mem).trans (map_zero M.map)
@[simp] theorem Model.eval_one (M : Model) : M.eval 1 = 1 :=
  (M.eval_mem M.R.one_mem).trans (map_one M.map)

theorem Model.eval_sub (M : Model) {a b : ℝ} (ha : a ∈ M.R) (hb : b ∈ M.R) :
    M.eval (a-b) = M.eval a - M.eval b := by
  rw [M.eval_mem (M.R.sub_mem ha hb), M.eval_mem ha, M.eval_mem hb]
  exact map_sub M.map (⟨a,ha⟩ : M.R) (⟨b,hb⟩ : M.R)

theorem Model.eval_mul (M : Model) {a b : ℝ} (ha : a ∈ M.R) (hb : b ∈ M.R) :
    M.eval (a*b) = M.eval a * M.eval b := by
  rw [M.eval_mem (M.R.mul_mem ha hb), M.eval_mem ha, M.eval_mem hb]
  exact map_mul M.map (⟨a,ha⟩ : M.R) (⟨b,hb⟩ : M.R)

theorem Model.eval_add (M : Model) {a b : ℝ} (ha : a ∈ M.R) (hb : b ∈ M.R) :
    M.eval (a+b) = M.eval a + M.eval b := by
  rw [M.eval_mem (M.R.add_mem ha hb), M.eval_mem ha, M.eval_mem hb]
  exact map_add M.map (⟨a,ha⟩ : M.R) (⟨b,hb⟩ : M.R)

theorem Model.eval_dot (M : Model) {I : Type*} [Fintype I]
    (a v : I → ℝ) (ha : ∀ i, a i ∈ M.R) (hv : ∀ i, v i ∈ M.R) :
    M.eval (a ⬝ᵥ v) = (M.eval ∘ a) ⬝ᵥ (M.eval ∘ v) := by
  let a' : I → M.R := fun i => ⟨a i,ha i⟩
  let v' : I → M.R := fun i => ⟨v i,hv i⟩
  have he : ((a' ⬝ᵥ v' : M.R) : ℝ) = a ⬝ᵥ v := by simp [dotProduct,a',v']
  rw [← he, M.eval_mem (a' ⬝ᵥ v').property]
  change M.map (a' ⬝ᵥ v') = _
  simp only [dotProduct,map_sum,map_mul,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [M.eval_mem (ha i),M.eval_mem (hv i)]

/-- A finite list of entries and certificates is sufficient to preserve both
compatibility and incompatibility under any specialization covering the list. -/
theorem certificate_set {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℝ) :
    ∃ s : Finset ℝ, ∀ M : Model, M.covers s → (compatible A ↔ compatible (A.map M.eval)) := by
  classical
  let entries := Finset.univ.image (fun k : I × J => A k.1 k.2)
  have amem (i : I) (j : J) : A i j ∈ entries := Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
  by_cases yes : compatible A
  · obtain ⟨v,nz,ker⟩ := yes
    refine ⟨entries ∪ Finset.univ.image v,fun M h => iff_of_true ⟨v,nz,ker⟩ ?_⟩
    have av (i) (j) := (h _ (Finset.mem_union_left _ (amem i j))).1
    have vv (j) := h _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    refine ⟨M.eval ∘ v,fun j => (vv j).2 (nz j),?_⟩
    funext i
    have hi : A i ⬝ᵥ v = 0 := congrFun ker i
    exact (M.eval_dot _ _ (av i) (fun j => (vv j).1)).symm.trans (by simp [hi])
  · obtain ⟨j,w,cert⟩ := real_obstruction A yes
    refine ⟨entries ∪ Finset.univ.image w,fun M h => iff_of_false yes ?_⟩
    have av (i) (k) := (h _ (Finset.mem_union_left _ (amem i k))).1
    have ww (i) := (h _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))).1
    apply obstruction _ j (M.eval ∘ w)
    funext k
    have hk : w ⬝ᵥ (fun i => A i k) = (Pi.single j (1:ℝ) : J → ℝ) k := congrFun cert k
    change (M.eval ∘ w) ⬝ᵥ (fun i => M.eval (A i k)) = _
    refine (M.eval_dot w (fun i => A i k) ww (fun i => av i k)).symm.trans ?_
    rw [hk]
    by_cases hkj : k=j <;> simp [hkj]

/-- A common finite field preserves the full-support kernels of every matrix in
a finite collection. Matrix row sets may have different sizes. Additional real
entries can be protected, and the characteristic can be arbitrarily large. -/
theorem simultaneous {D J : Type*} [Fintype D] [Fintype J] [DecidableEq J]
    {I : D → Type*} [∀ d, Fintype (I d)] (A : (d : D) → Matrix (I d) J ℝ)
    (extra : Finset ℝ) (N : ℕ) :
    ∃ M : Model, M.covers extra ∧ (∀ k : ℕ, 0 < k → k ≤ N → (k : M.K) ≠ 0) ∧
      ∀ d, compatible (A d) ↔ compatible ((A d).map M.eval) := by
  classical
  choose s hs using fun d => certificate_set (A d)
  obtain ⟨M,cov,hchar⟩ := exists_model (extra ∪ Finset.univ.biUnion s) N
  refine ⟨M,fun x hx => cov x (Finset.mem_union_left _ hx),hchar,fun d => hs d M ?_⟩
  exact fun x hx => cov x (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,hx⟩))


/-- The two affine coefficients of a marked triple, after homogeneous lifting. -/
def scalarWeights {F I E : Type*} [Field F] (x y z : E → I) (t : E → F) : Prop :=
  ∃ h s : I → F, (∀ i, h i ≠ 0 ∧ s i ≠ 0 ∧ s i ≠ 1) ∧ ∀ e,
    (1-t e)*h (z e) = (1-s (x e))*h (x e) ∧ t e*h (z e) = s (x e)*h (y e)

def reciprocalWeights {F I E : Type*} [Field F] (x y z : E → I) (t : E → F) : Prop :=
  ∃ u w v : I → F, (∀ i, u i ≠ 0 ∧ w i ≠ 0 ∧ v i ≠ 0 ∧ w i-v i=u i) ∧ ∀ e,
    u (z e) = (1-t e)*w (x e) ∧ t e*u (y e) = (1-t e)*v (x e)

theorem reciprocal_iff {F I E : Type*} [Field F] (x y z : E → I) (t : E → F) :
    reciprocalWeights x y z t ↔ scalarWeights x y z t := by
  constructor
  · rintro ⟨u,w,v,ok,eq⟩
    refine ⟨fun i => (u i)⁻¹,fun i => v i/w i,?_,?_⟩
    · intro i
      obtain ⟨hu,hw,hv,link⟩ := ok i
      refine ⟨inv_ne_zero hu,div_ne_zero hv hw,fun he => hu ?_⟩
      simpa [(div_eq_one_iff_eq hw).mp he] using link.symm
    · intro e
      have he := MarkTransfer.ratio_equiv (t e) 1 (1-t e) _ _ _ _ _
        (ok (x e)).1 (ok (y e)).1 (ok (z e)).1 (ok (x e)).2.1 (ok (x e)).2.2.2
      simp only [one_mul,div_eq_mul_inv] at he ⊢
      exact he.mp (eq e)
  · rintro ⟨h,s,ok,eq⟩
    let u (i : I) := (h i)⁻¹
    let w (i : I) := u i/(1-s i)
    let v (i : I) := s i*w i
    have hu (i : I) : u i ≠ 0 := inv_ne_zero (ok i).1
    have hs (i : I) : 1-s i ≠ 0 := sub_ne_zero.mpr (ok i).2.2.symm
    have hw (i : I) : w i ≠ 0 := div_ne_zero (hu i) (hs i)
    have hv (i : I) : v i ≠ 0 := mul_ne_zero (ok i).2.1 (hw i)
    have link (i : I) : w i-v i=u i := by
      calc
        _ = (1-s i)*w i := by dsimp [v]; ring
        _ = u i := by dsimp only [w]; field_simp [hs i]
    have ratio (i : I) : v i/w i=s i := by simp [v,hw]
    refine ⟨u,w,v,fun i => ⟨hu i,hw i,hv i,link i⟩,fun e => ?_⟩
    have he := MarkTransfer.ratio_equiv (t e) 1 (1-t e) _ _ _ _ _
      (hu (x e)) (hu (y e)) (hu (z e)) (hw (x e)) (link (x e))
    rw [ratio] at he
    simp only [one_mul,div_eq_mul_inv,u,inv_inv] at he
    exact he.mpr (eq e)

/-- The first family of rows belongs to sites. Each mark supplies two more rows. -/
def markingMatrix {F I E : Type*} [Field F] [DecidableEq I] (x y z : E → I) (t : E → F) :
    Matrix (I ⊕ (E ⊕ E)) (Fin 3 × I) F
  | .inl i => Pi.single (1,i) 1 - Pi.single (2,i) 1 - Pi.single (0,i) 1
  | .inr (.inl e) => Pi.single (0,z e) 1 - Pi.single (1,x e) (1-t e)
  | .inr (.inr e) => Pi.single (0,y e) (t e) - Pi.single (2,x e) (1-t e)

theorem markingMatrix_iff {F I E : Type*} [Field F] [Fintype I] [DecidableEq I]
    (x y z : E → I) (t : E → F) :
    compatible (markingMatrix x y z t) ↔ scalarWeights x y z t := by
  rw [← reciprocal_iff]
  constructor
  · rintro ⟨f,nz,ker⟩
    refine ⟨fun i => f (0,i),fun i => f (1,i),fun i => f (2,i),?_,?_⟩
    · intro i
      refine ⟨nz _,nz _,nz _,?_⟩
      have hi := congrFun ker (Sum.inl i)
      simpa only [Matrix.mulVec,markingMatrix,sub_dotProduct,single_dotProduct,one_mul,
        Pi.zero_apply,sub_eq_zero] using hi
    · intro e
      constructor
      · have hi := congrFun ker (Sum.inr (Sum.inl e))
        simpa only [Matrix.mulVec,markingMatrix,sub_dotProduct,single_dotProduct,one_mul,
          Pi.zero_apply,sub_eq_zero] using hi
      · have hi := congrFun ker (Sum.inr (Sum.inr e))
        simpa only [Matrix.mulVec,markingMatrix,sub_dotProduct,single_dotProduct,one_mul,
          Pi.zero_apply,sub_eq_zero] using hi
  · rintro ⟨u,w,v,ok,h⟩
    let f (j : Fin 3 × I) := if j.1=0 then u j.2 else if j.1=1 then w j.2 else v j.2
    refine ⟨f,?_,?_⟩
    · rintro ⟨j,i⟩
      dsimp [f]
      split_ifs
      · exact (ok i).1
      · exact (ok i).2.1
      · exact (ok i).2.2.1
    · funext r
      rcases r with i | (e | e)
      · change markingMatrix x y z t (Sum.inl i) ⬝ᵥ f = 0
        simp only [markingMatrix,sub_dotProduct,single_dotProduct,one_mul,sub_eq_zero]
        simpa [f] using (ok i).2.2.2
      · change markingMatrix x y z t (Sum.inr (Sum.inl e)) ⬝ᵥ f = 0
        simp only [markingMatrix,sub_dotProduct,single_dotProduct,one_mul,sub_eq_zero]
        simpa [f] using (h e).1
      · change markingMatrix x y z t (Sum.inr (Sum.inr e)) ⬝ᵥ f = 0
        simp only [markingMatrix,sub_dotProduct,single_dotProduct,sub_eq_zero]
        simpa [f] using (h e).2

/-- The homogeneous identity used in the problem statement. -/
def lifts {F I E V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : I → V) (x y z : E → I) : Prop :=
  ∃ h s : I → Fˣ, (∀ i, s i ≠ 1) ∧
    let X (i : I) : F × V := ((h i : F),(h i : F) • P i)
    ∀ e, X (z e) = (1-(s (x e) : F)) • X (x e)+(s (x e) : F) • X (y e)

theorem lifts_iff_weights {F I E V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : I → V) (x y z : E → I) (t : E → F) (distinct : ∀ e, P (x e) ≠ P (y e))
    (place : ∀ e, P (z e) = (1-t e) • P (x e)+t e • P (y e)) :
    lifts (F := F) P x y z ↔ scalarWeights x y z t := by
  have coeff (e : E) (hx hy hz s : F) :
      ((hz,hz • P (z e)) = (1-s) • (hx,hx • P (x e))+s • (hy,hy • P (y e))) ↔
      ((1-t e)*hz=(1-s)*hx ∧ t e*hz=s*hy) := by
    simpa only [one_mul] using MarkTransfer.homogeneous_iff _ _ _ (t e) 1 hx hy hz s
      one_ne_zero (distinct e) ((one_smul _ _).trans (place e))
  constructor
  · rintro ⟨h,s,hs,hw⟩
    exact ⟨fun i => h i,fun i => s i,fun i => ⟨(h i).ne_zero,(s i).ne_zero,
      fun hi => hs i (Units.ext hi)⟩,fun e => (coeff e _ _ _ _).mp (hw e)⟩
  · rintro ⟨h,s,hs,hw⟩
    refine ⟨fun i => Units.mk0 (h i) (hs i).1,fun i => Units.mk0 (s i) (hs i).2.1,?_,?_⟩
    · intro i hi
      exact (hs i).2.2 (congrArg (Units.val : Fˣ → F) hi)
    · dsimp only
      intro e
      exact (coeff e _ _ _ _).mpr (hw e)


private theorem single_mem {J : Type*} [DecidableEq J] (M : Model) (i j : J)
    {a : ℝ} (ha : a ∈ M.R) : (Pi.single i a : J → ℝ) j ∈ M.R := by
  by_cases h : j=i
  · simpa [h] using ha
  · simp [Pi.single_eq_of_ne h]

private theorem eval_single {J : Type*} [DecidableEq J] (M : Model) (i j : J) (a : ℝ) :
    M.eval ((Pi.single i a : J → ℝ) j) = (Pi.single i (M.eval a) : J → M.K) j := by
  by_cases h : j=i
  · simp [h]
  · simp [Pi.single_eq_of_ne h]

theorem map_markingMatrix {I E : Type*} [DecidableEq I] (M : Model) (x y z : E → I)
    (t : E → ℝ) (ht : ∀ e, t e ∈ M.R) :
    (markingMatrix x y z t).map M.eval = markingMatrix x y z (M.eval ∘ t) := by
  ext r j
  rcases r with i | (e | e)
  all_goals
    simp only [Matrix.map_apply,markingMatrix,Pi.sub_apply,Function.comp_apply]
    simp (disch := solve_by_elim (maxDepth := 6) [single_mem, M.R.one_mem, M.R.sub_mem, ht]) only
      [M.eval_sub,eval_single,M.eval_one]

/-- The signed twice-area, so that zero detects collinearity for distinct endpoints. -/
def area {F : Type*} [Field F] (p q r : Fin 2 → F) : F :=
  (q 0-p 0)*(r 1-p 1)-(q 1-p 1)*(r 0-p 0)

def onLine {F : Type*} [Field F] (p q r : Fin 2 → F) : Prop :=
  ∃ t : F, r=(1-t) • p + t • q

theorem area_iff {F : Type*} [Field F] (p q r : Fin 2 → F) (hne : p ≠ q) :
    area p q r = 0 ↔ onLine p q r := by
  constructor
  · intro ar
    unfold area at ar
    by_cases h0 : q 0-p 0=0
    · have h1 : q 1-p 1 ≠ 0 := by
        intro he
        exact hne (funext (fun i => by fin_cases i <;> simp_all [sub_eq_zero]))
      refine ⟨(r 1-p 1)/(q 1-p 1),?_⟩
      funext i
      fin_cases i
      · change r 0 = (1-(r 1-p 1)/(q 1-p 1))*p 0 + (r 1-p 1)/(q 1-p 1)*q 0
        field_simp [h1]
        linear_combination -ar
      · change r 1 = (1-(r 1-p 1)/(q 1-p 1))*p 1 + (r 1-p 1)/(q 1-p 1)*q 1
        field_simp [h1]
        ring
    · refine ⟨(r 0-p 0)/(q 0-p 0),?_⟩
      funext i
      fin_cases i
      · change r 0 = (1-(r 0-p 0)/(q 0-p 0))*p 0 + (r 0-p 0)/(q 0-p 0)*q 0
        field_simp [h0]
        ring
      · change r 1 = (1-(r 0-p 0)/(q 0-p 0))*p 1 + (r 0-p 0)/(q 0-p 0)*q 1
        field_simp [h0]
        linear_combination ar
  · rintro ⟨t,rfl⟩
    simp [area,Pi.smul_apply,smul_eq_mul]
    ring

noncomputable def sites {I : Type*} (M : Model) (P : I → Fin 2 → ℝ) (i : I) : Fin 2 → M.K :=
  M.eval ∘ P i

private noncomputable def values {I : Type*} [Fintype I] (v : I → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image v

private theorem in_values {I : Type*} [Fintype I] (v : I → ℝ) (i : I) : v i ∈ values v := by
  classical
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

private theorem eval_area {I : Type*} (M : Model) (P : I → Fin 2 → ℝ)
    (mem : ∀ i k, P i k ∈ M.R) (i j k : I) :
    M.eval (area (P i) (P j) (P k)) = area (sites M P i) (sites M P j) (sites M P k) := by
  have delta (u v c) := M.R.sub_mem (mem u c) (mem v c)
  unfold area
  rw [M.eval_sub (M.R.mul_mem (delta j i 0) (delta k i 1)) (M.R.mul_mem (delta j i 1) (delta k i 0)),
    M.eval_mul (delta j i 0) (delta k i 1), M.eval_mul (delta j i 1) (delta k i 0),
    M.eval_sub (mem j 0) (mem i 0), M.eval_sub (mem k 1) (mem i 1),
    M.eval_sub (mem j 1) (mem i 1), M.eval_sub (mem k 0) (mem i 0)]
  rfl

/-- A finite marked configuration in the real plane has finite-field models of
arbitrarily large characteristic with the same labeled point equalities, line
incidences, and liftable subfamilies. The subring and the finite field are shared
by all subfamilies, even with irrational coordinates and affine parameters. -/
theorem finite_plane_model {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E]
    (P : I → Fin 2 → ℝ) (x y z : E → I) (distinct : ∀ e, P (x e) ≠ P (y e))
    (collinear : ∀ e, onLine (P (x e)) (P (y e)) (P (z e))) (N : ℕ) :
    ∃ M : Model, (∀ k : ℕ, 0 < k → k ≤ N → (k : M.K) ≠ 0) ∧
      (∀ i j, sites M P i = sites M P j ↔ P i = P j) ∧
      (∀ i j k, onLine (sites M P i) (sites M P j) (sites M P k) ↔ onLine (P i) (P j) (P k)) ∧
      ∀ T : Finset E,
        lifts (F := ℝ) P (fun e : T => x e) (fun e : T => y e) (fun e : T => z e) ↔
        lifts (F := M.K) (sites M P) (fun e : T => x e) (fun e : T => y e) (fun e : T => z e) := by
  classical
  choose t place using collinear
  let pos := values (fun k : I × Fin 2 => P k.1 k.2)
  let dif := values (fun k : I × I × Fin 2 => P k.1 k.2.2 - P k.2.1 k.2.2)
  let det := values (fun k : I × I × I => area (P k.1) (P k.2.1) (P k.2.2))
  let extra := ((pos ∪ dif) ∪ det) ∪ values t
  let A (T : Finset E) := markingMatrix (fun e : T => x e) (fun e : T => y e)
    (fun e : T => z e) (fun e : T => t e)
  obtain ⟨M,cov,hchar,transfer⟩ := simultaneous A extra N
  have pm (i k) : P i k ∈ M.R := (cov _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (in_values _ (i,k) : P i k ∈ pos))))).1
  have tm (e) : t e ∈ M.R := (cov _ (Finset.mem_union_right _ (in_values _ e))).1
  have distinctSites (i j) : sites M P i = sites M P j ↔ P i = P j := by
    refine ⟨fun h => funext (fun k => ?_),fun h => by simp [sites,h]⟩
    by_contra hn
    have nz := (cov _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (in_values _ (i,j,k) : P i k-P j k ∈ dif))))).2 (sub_ne_zero.mpr hn)
    exact nz ((M.eval_sub (pm i k) (pm j k)).trans (sub_eq_zero.mpr (congrFun h k)))
  have detEq (i j k) : area (sites M P i) (sites M P j) (sites M P k)=0 ↔
      area (P i) (P j) (P k)=0 := by
    rw [← eval_area M P pm]
    refine ⟨fun hz => by_contra (fun hn => ?_),fun h => by simp [h]⟩
    exact (cov _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (in_values _ (i,j,k) : area (P i) (P j) (P k) ∈ det)))).2 hn hz
  have lineEq (i j k) : onLine (sites M P i) (sites M P j) (sites M P k) ↔
      onLine (P i) (P j) (P k) := by
    by_cases eq : P i = P j
    · have same {F : Type} [Field F] (p r : Fin 2 → F) : onLine p p r ↔ r=p := by
        constructor
        · rintro ⟨t,h⟩
          simpa only [← add_smul,sub_add_cancel,one_smul] using h
        · rintro rfl
          exact ⟨0,by simp⟩
      rw [(distinctSites i j).mpr eq,eq]
      exact (same (sites M P j) (sites M P k)).trans ((distinctSites k j).trans (same (P j) (P k)).symm)
    · rw [← area_iff _ _ _ (fun h => eq ((distinctSites i j).mp h)),← area_iff _ _ _ eq]
      exact detEq i j k
  have location (e : E) : sites M P (z e) = (1-M.eval (t e)) • sites M P (x e) +
      M.eval (t e) • sites M P (y e) := by
    funext k
    have h : P (z e) k = (1-t e)*P (x e) k + t e*P (y e) k := congrFun (place e) k
    change M.eval (P (z e) k) = (1-M.eval (t e))*M.eval (P (x e) k) + M.eval (t e)*M.eval (P (y e) k)
    rw [h, M.eval_add (M.R.mul_mem (M.R.sub_mem M.R.one_mem (tm e)) (pm _ _)) (M.R.mul_mem (tm e) (pm _ _)),
      M.eval_mul (M.R.sub_mem M.R.one_mem (tm e)) (pm _ _),M.eval_mul (tm e) (pm _ _),
      M.eval_sub M.R.one_mem (tm e),M.eval_one]
  refine ⟨M,hchar,distinctSites,lineEq,fun T => ?_⟩
  have hrs := lifts_iff_weights P (fun e : T => x e) (fun e : T => y e) (fun e : T => z e)
    (fun e : T => t e) (fun e => distinct e) (fun e => place e)
  have hfs := lifts_iff_weights (sites M P) (fun e : T => x e) (fun e : T => y e)
    (fun e : T => z e) (fun e : T => M.eval (t e))
    (fun e h => distinct e ((distinctSites _ _).mp h)) (fun e => location e)
  rw [hrs,hfs,← markingMatrix_iff,← markingMatrix_iff]
  have h := transfer T
  dsimp only [A] at h
  rw [map_markingMatrix M _ _ _ _ (fun e : T => tm e)] at h
  exact h


/-- The set of labels on the carrier of an ordered pair. With distinct endpoints
this is its geometric line intersected with the finite configuration. -/
noncomputable def carriers {F I : Type*} [Field F] [Fintype I] (P : I → Fin 2 → F)
    (i j : I) : Finset I := by
  classical
  exact Finset.univ.filter (fun k => onLine (P i) (P j) (P k))

/-- A selection theorem for all finite fields of sufficiently large characteristic
implies the corresponding real selection theorem. Both hypotheses and objectives
can use the complete carrier table. In particular they can count four-point
carriers, impose injectivity, impose pair restrictions and bound the size of T.
The bound on the characteristic may be chosen after the real input is given. -/
theorem extraction_of_finite {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E]
    (P : I → Fin 2 → ℝ) (hP : Function.Injective P) (x y z : E → I)
    (distinct : ∀ e, P (x e) ≠ P (y e)) (collinear : ∀ e, onLine (P (x e)) (P (y e)) (P (z e)))
    (input : (I → I → Finset I) → Prop) (objective : (I → I → Finset I) → Finset E → Prop)
    (premise : input (carriers P)) (N : ℕ)
    (finite_case : ∀ (F : Type) [Field F] [Finite F], (∀ k : ℕ, 0 < k → k ≤ N → (k : F) ≠ 0) →
      ∀ Q : I → Fin 2 → F, Function.Injective Q → (∀ e, Q (x e) ≠ Q (y e)) →
      (∀ e, onLine (Q (x e)) (Q (y e)) (Q (z e))) → input (carriers Q) →
      ∃ T : Finset E, objective (carriers Q) T ∧
        lifts (F := F) Q (fun e : T => x e) (fun e : T => y e) (fun e : T => z e)) :
    ∃ T : Finset E, objective (carriers P) T ∧
      lifts (F := ℝ) P (fun e : T => x e) (fun e : T => y e) (fun e : T => z e) := by
  classical
  obtain ⟨M,hchar,eq,inc,transfer⟩ := finite_plane_model P x y z distinct collinear N
  have tab : carriers (sites M P) = carriers P := by
    funext i j
    ext k
    simp [carriers,inc]
  obtain ⟨T,ok,weight⟩ := finite_case M.K hchar (sites M P) (fun {i j} h => hP ((eq i j).mp h))
    (fun e h => distinct e ((eq _ _).mp h)) (fun e => (inc _ _ _).mpr (collinear e))
    (tab ▸ premise)
  exact ⟨T,tab ▸ ok,(transfer T).mpr weight⟩

end RealMarkModel
