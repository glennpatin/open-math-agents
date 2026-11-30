import research.Erdos101_RealSpecialization
import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-!
# A finite-field sufficient condition for the assigned Erdős 101 step

A field-size-dependent proportion does not suffice. The selection proportion and
minimum configuration size in `FiniteExtraction` depend only on the input density.
The characteristic threshold, however, may depend on the number of sites.
-/

namespace RealMarkModel
open Finset EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

abbrev Triple (I : Type*) := I × I × I

/-- Count distinct labelled carriers containing exactly four sites. -/
noncomputable def fourBlocks {I : Type*} [Fintype I]
    (C : I → I → Finset I) : Finset (Finset I) :=
  ((Finset.univ.filter (fun p : I × I => p.1 ≠ p.2)).image (fun p => C p.1 p.2)).filter
    (fun L => L.card=4)

def valid {I : Type*} (C : I → I → Finset I) (e : Triple I) : Prop :=
  e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧ e.2.2 ∈ C e.1 e.2.1 ∧ (C e.1 e.2.1).card=4

def selectedLift {F I V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : I → V) (T : Finset (Triple I)) : Prop :=
  lifts (F := F) P (fun e : T => e.val.1) (fun e : T => e.val.2.1) (fun e : T => e.val.2.2)

/-- The remaining finite-field selection conjecture. Its output constants are
uniform in the field and in the configuration. -/
def FiniteExtraction : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∃ bound : ℕ → ℕ,
    ∀ (I : Type) [Fintype I] (F : Type) [Field F] [Finite F],
    (∀ k : ℕ, 0 < k → k ≤ bound (Fintype.card I) → (k : F) ≠ 0) →
    ∀ P : I → Fin 2 → F, Function.Injective P → N ≤ Fintype.card I →
    (∀ i j, i ≠ j → (carriers P i j).card ≤ 4) →
    δ*(Fintype.card I : ℝ)^2 ≤ (fourBlocks (carriers P)).card →
    ∃ T : Finset (Triple I), ExplicitDisjoint T ∧ ρ*(Fintype.card I : ℝ)^2 ≤ T.card ∧
      (T : Set (Triple I)).InjOn (fun e => carriers P e.1 e.2.1) ∧
      (∀ e ∈ T, valid (carriers P) e) ∧ selectedLift (F := F) P T

private def plane (S : Finset ℝ²) (i : S) : Fin 2 → ℝ := fun k => (i : ℝ²) k

private theorem plane_injective (S : Finset ℝ²) : Function.Injective (plane S) :=
  fun _ _ h => Subtype.ext (PiLp.ext (congrFun h))

private theorem plane_line (S : Finset ℝ²) (i j k : S) :
    onLine (plane S i) (plane S j) (plane S k) ↔ (k : ℝ²) ∈ line[ℝ,(i : ℝ²),(j : ℝ²)] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  unfold onLine
  apply exists_congr
  intro t
  rw [AffineMap.lineMap_apply_module]
  exact ⟨fun h => PiLp.ext (fun c => (congrFun h c).symm),fun h => funext (fun c =>
    (congrArg (fun p : ℝ² => p c) h).symm)⟩

private noncomputable def support (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : Finset S :=
  Finset.univ.filter (fun i : S => (i : ℝ²) ∈ L)

private theorem support_card (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (support S L).card = ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard := by
  have im : Subtype.val '' (support S L : Set S) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(Finset.mem_filter.mp hi).2,i.property⟩
    · rintro ⟨hL,hS⟩
      exact ⟨⟨p,hS⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hL⟩,rfl⟩
  rw [← im, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

private theorem carrier_support (S : Finset ℝ²) (i j : S) :
    carriers (plane S) i j = support S (line[ℝ,(i : ℝ²),(j : ℝ²)]) := by
  ext k
  simp [carriers,support,plane_line]

private theorem cap_from_real (S : Finset ℝ²) (cap : NonCollinearFor 5 (S : Set ℝ²)) (i j : S) :
    (carriers (plane S) i j).card ≤ 4 := by
  rw [carrier_support,support_card]
  by_contra! h
  obtain ⟨T,sub,card⟩ := Set.exists_subset_card_eq (show 5 ≤
    (((line[ℝ,(i : ℝ²),(j : ℝ²)]) : Set ℝ²) ∩ (S : Set ℝ²)).ncard by omega)
  apply cap T (fun p hp => (sub hp).2) (S.finite_toSet.subset (fun p hp => (sub hp).2)) card
  apply (collinear_iff_exists_forall_eq_smul_vadd T).mpr
  refine ⟨i,(j : ℝ²)-(i : ℝ²),fun p hp => ?_⟩
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (sub hp).1
  exact ⟨t,by simpa only [AffineMap.lineMap_apply_module', vadd_eq_add] using ht.symm⟩

private theorem fourBlocks_mem {I : Type*} [Fintype I] {C : I → I → Finset I} {i j : I}
    (h : i ≠ j) (four : (C i j).card = 4) : C i j ∈ fourBlocks C := by
  classical
  unfold fourBlocks
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(i,j),by simpa using h,rfl⟩,four⟩

private theorem mem_support {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (v : S) :
    v ∈ support S L ↔ (v : ℝ²) ∈ L := by simp [support]

private theorem four_from_real (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ (fourBlocks (carriers (plane S))).card := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (support S)
  · rintro L ⟨⟨p,hp,q,hq,hpq,rfl⟩,four⟩
    let i : S := ⟨p,hp⟩
    let j : S := ⟨q,hq⟩
    have hc : (carriers (plane S) i j).card=4 := by
      rw [carrier_support,support_card]
      exact four
    exact (carrier_support S i j) ▸ fourBlocks_mem (fun eq => hpq (congrArg Subtype.val eq)) hc
  · rintro L ⟨⟨p,hp,q,hq,hpq,rfl⟩,_⟩ L' ⟨⟨r,hr,s,hs,hrs,rfl⟩,_⟩ equal
    apply affineSpan_pair_eq_of_mem_of_mem_of_ne _ _ hpq
    · have h : (⟨p,hp⟩ : S) ∈ support S (line[ℝ,p,q]) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,left_mem_affineSpan_pair ..⟩
      exact (mem_support _).mp (equal ▸ h)
    · have h : (⟨q,hq⟩ : S) ∈ support S (line[ℝ,p,q]) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,right_mem_affineSpan_pair ..⟩
      exact (mem_support _).mp (equal ▸ h)

private theorem lifts_reindex {F I E E' V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (P : I → V) (x y z : E → I) (g : E' → E) (surj : Function.Surjective g) :
    lifts (F := F) P (x ∘ g) (y ∘ g) (z ∘ g) ↔ lifts (F := F) P x y z := by
  constructor
  · rintro ⟨h,s,hs,good⟩
    refine ⟨h,s,hs,?_⟩
    dsimp only
    intro e
    obtain ⟨e',rfl⟩ := surj e
    exact good e'
  · rintro ⟨h,s,hs,good⟩
    exact ⟨h,s,hs,fun e => good (g e)⟩

private theorem model_valid {I : Type} [Fintype I] [DecidableEq I] (P : I → Fin 2 → ℝ)
    (hinj : Function.Injective P) (N : ℕ) :
    ∃ M : Model, (∀ k : ℕ, 0 < k → k ≤ N → (k : M.K) ≠ 0) ∧ Function.Injective (sites M P) ∧
      carriers (sites M P) = carriers P ∧ ∀ T : Finset (Triple I),
        (∀ e ∈ T, valid (carriers P) e) →
        (selectedLift (F := ℝ) P T ↔ selectedLift (F := M.K) (sites M P) T) := by
  classical
  let E := {e : Triple I // valid (carriers P) e}
  let x (e : E) := e.val.1
  let y (e : E) := e.val.2.1
  let z (e : E) := e.val.2.2
  have distinct (e : E) : P (x e) ≠ P (y e) := fun h => e.property.1 (hinj h)
  have coll (e : E) : onLine (P (x e)) (P (y e)) (P (z e)) :=
    (Finset.mem_filter.mp e.property.2.2.2.1).2
  obtain ⟨M,hchar,eq,inc,transfer⟩ := finite_plane_model P x y z distinct coll N
  have tab : carriers (sites M P) = carriers P := by
    funext i j
    ext k
    simp [carriers,inc]
  refine ⟨M,hchar,fun {i j} h => hinj ((eq i j).mp h),tab,fun T good => ?_⟩
  let U : Finset E := Finset.univ.filter (fun e : E => e.val ∈ T)
  let g (e : U) : T := ⟨e.val.val,(Finset.mem_filter.mp e.property).2⟩
  have surj : Function.Surjective g := by
    intro e
    let e' : E := ⟨e.val,good e.val e.property⟩
    exact ⟨⟨e',Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.property⟩⟩,rfl⟩
  let X (e : T) := e.val.1
  let Y (e : T) := e.val.2.1
  let Z (e : T) := e.val.2.2
  exact (lifts_reindex (F := ℝ) P X Y Z g surj).symm.trans
    ((transfer U).trans (lifts_reindex (F := M.K) (sites M P) X Y Z g surj))

/-- A finite-field density theorem implies the exact real statement used for
Erdos101.erdos_101.R2.H1.R1.H1. -/
theorem real_extraction_of_finite (hyp : FiniteExtraction) :
    ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      δ*(S.card : ℝ)^2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
      ∃ T : Finset (S × S × S), ExplicitDisjoint T ∧ ρ*(S.card : ℝ)^2 ≤ T.card ∧
        (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        ∃ h s : ℝ² → ℝˣ, (∀ x ∈ S, s x ≠ 1) ∧
          let X (x : S) : ℝ × ℝ² := ((h x : ℝ),(h x : ℝ) • (x : ℝ²))
          ∀ e ∈ T, X e.2.2 = (1-(s e.1 : ℝ)) • X e.1+(s e.1 : ℝ) • X e.2.1 := by
  classical
  intro δ hδ
  obtain ⟨ρ,hρ,N,bound,finite_case⟩ := hyp δ hδ
  refine ⟨ρ,hρ,N,fun S hn cap dense => ?_⟩
  obtain ⟨M,hchar,qinj,tab,transfer⟩ := model_valid (plane S) (plane_injective S) (bound (Fintype.card S))
  have density : δ*(Fintype.card S : ℝ)^2 ≤ (fourBlocks (carriers (plane S))).card := by
    simpa only [Fintype.card_coe] using dense.trans (Nat.cast_le.mpr (four_from_real S) : (_ : ℝ) ≤ _)
  obtain ⟨T,disj,size,inj,marks,weight⟩ := finite_case S M.K hchar (sites M (plane S)) qinj
    (by simpa only [Fintype.card_coe] using hn)
    (fun i j _ => tab ▸ cap_from_real S cap i j) (tab ▸ density)
  rw [tab] at inj marks
  obtain ⟨h,s,hs,weighted⟩ := (transfer T marks).mpr weight
  refine ⟨T,disj,by simpa only [Fintype.card_coe] using size,?_,?_,?_⟩
  · intro a ha b hb eq
    apply inj ha hb
    dsimp only at eq ⊢
    exact (carrier_support _ _ _).trans ((congrArg (support S) eq).trans (carrier_support _ _ _).symm)
  · intro e he
    obtain ⟨hxy,hxz,hyz,_,four⟩ := marks e he
    refine ⟨hxy,hxz,hyz,⟨e.1,e.1.property,e.2.1,e.2.1.property,fun h => hxy (Subtype.ext h),rfl⟩,?_⟩
    rw [carrier_support,support_card] at four
    exact four
  · let extend (u : S → ℝˣ) (p : ℝ²) := if hp : p ∈ S then u ⟨p,hp⟩ else 1
    have extSite (u : S → ℝˣ) (i : S) : extend u i = u i := by simp [extend,i.property]
    refine ⟨extend h,extend s,fun p hp => (extSite s ⟨p,hp⟩) ▸ hs ⟨p,hp⟩,?_⟩
    dsimp only
    intro e he
    simp only [extSite]
    have w := weighted (⟨e,he⟩ : T)
    apply Prod.ext
    · exact congrArg (fun v : ℝ × (Fin 2 → ℝ) => v.1) w
    · apply PiLp.ext
      intro k
      exact congrArg (fun v : ℝ × (Fin 2 → ℝ) => v.2 k) w

end RealMarkModel
