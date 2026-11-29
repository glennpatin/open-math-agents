import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Simultaneous homogeneous lifts for marked triples

For a finite set of sites and a catalogue of triples with bounded rational affine
parameters, `fixed_markings_transfer` gives a prime-field criterion for each selection
of triples. The same prime works for all selections and all shared occurrences of a
physical site. `full_transfer` is the underlying linear-algebra statement. The
explicit prime bound from fraction-free elimination is sufficient and can be large.

This develops the fixed-marking linear system discussed in Left to Solve team
note #205239 on Erdős 101. The density of a compatible selection remains open.

Checked with Lean 4.33.1 and mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.
-/

namespace MarkTransfer

open Finset

/-- Evaluate an integer row over the indicated field. -/
def row {J K : Type*} [Fintype J] [Field K] (a : J → ℤ) (v : J → K) : K :=
  ∑ j, (a j : K) * v j

def feasible (K : Type*) [Field K] {I J : Type*} [Fintype J]
    (A : I → J → ℤ) (b : I → ℤ) : Prop :=
  ∃ v : J → K, ∀ i, row (A i) v = (b i : K)

/-- An entry bound valid after eliminating one variable without division. -/
def growth : ℕ → ℕ → ℕ
  | 0, B => B
  | n+1, B => growth n (2 * B * B + B)

theorem base_le_growth (n B : ℕ) : B ≤ growth n B := by
  induction n generalizing B with
  | zero => exact le_rfl
  | succ n ih => exact (Nat.le_add_left _ _).trans (ih _)

theorem small_cast {p : ℕ} {a : ℤ} (bound : a.natAbs < p) :
    (a : ZMod p) = 0 ↔ a = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra ha
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h
  have hd : p ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr dvd
  exact bound.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd)

theorem combine_bound {a b c d : ℤ} {B : ℕ}
    (ha : a.natAbs ≤ B) (hb : b.natAbs ≤ B) (hc : c.natAbs ≤ B) (hd : d.natAbs ≤ B) :
    (a*b-c*d).natAbs ≤ 2*B*B+B := by
  calc
    _ ≤ (a*b).natAbs + (c*d).natAbs := Int.natAbs_sub_le ..
    _ ≤ B*B + B*B := by
      simp only [Int.natAbs_mul]
      exact Nat.add_le_add (Nat.mul_le_mul ha hb) (Nat.mul_le_mul hc hd)
    _ ≤ _ := by rw [two_mul, Nat.add_mul]; omega

theorem row_combine {J K : Type*} [Fintype J] [Field K]
    (c d : ℤ) (a b : J → ℤ) (v : J → K) :
    row (fun j => c*a j-d*b j) v = (c : K)*row a v - (d : K)*row b v := by
  simp only [row, Int.cast_sub, Int.cast_mul, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, Finset.mul_sum]

theorem row_cons {n : ℕ} {K : Type*} [Field K] (a : Fin (n+1) → ℤ)
    (t : K) (v : Fin n → K) :
    row a (Fin.cons t v) = (a 0 : K)*t + row (fun j => a j.succ) v := by
  simp [row, Fin.sum_univ_succ]

theorem feasible_split (K : Type*) [Field K] {I : Type*} {n : ℕ}
    (A : I → Fin (n+1) → ℤ) (b : I → ℤ) :
    feasible K A b ↔ ∃ (t : K) (v : Fin n → K), ∀ i,
      (A i 0 : K)*t + row (fun j => A i j.succ) v = (b i : K) := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u 0, Fin.tail u, fun i => ?_⟩
    simpa only [← row_cons, Fin.cons_self_tail] using hu i
  · rintro ⟨t,v,h⟩
    exact ⟨Fin.cons t v, fun i => (row_cons _ _ _).trans (h i)⟩

theorem feasible_drop (K : Type*) [Field K] {I : Type*} {n : ℕ}
    (A : I → Fin (n+1) → ℤ) (b : I → ℤ) (hz : ∀ i, A i 0 = 0) :
    feasible K A b ↔ feasible K (fun i (j : Fin n) => A i j.succ) b := by
  rw [feasible_split]
  constructor
  · rintro ⟨_,v,h⟩
    exact ⟨v, fun i => by simpa [hz] using h i⟩
  · rintro ⟨v,h⟩
    exact ⟨0,v,fun i => by simpa using h i⟩

theorem feasible_pivot (K : Type*) [Field K] {I : Type*} {n : ℕ}
    (A : I → Fin (n+1) → ℤ) (b : I → ℤ) (r : I) (hr : (A r 0 : K) ≠ 0) :
    feasible K A b ↔ feasible K (fun i (j : Fin n) => A r 0*A i j.succ - A i 0*A r j.succ)
      (fun i => A r 0*b i - A i 0*b r) := by
  rw [feasible_split]
  constructor
  · rintro ⟨t,v,h⟩
    refine ⟨v,fun i => ?_⟩
    rw [row_combine, Int.cast_sub, Int.cast_mul, Int.cast_mul, ← h i, ← h r]
    ring
  · rintro ⟨v,h⟩
    let t := ((b r : K) - row (fun j : Fin n => A r j.succ) v)/(A r 0 : K)
    refine ⟨t,v,fun i => ?_⟩
    have hi := h i
    rw [row_combine, Int.cast_sub, Int.cast_mul, Int.cast_mul] at hi
    dsimp [t]
    field_simp [hr]
    linear_combination hi

/-- Every subset of a bounded integer system has the same solvability over the reals
and the prime field whenever the single bound below holds. The row index is arbitrary. -/
theorem transfer {p : ℕ} [Fact p.Prime] {I : Type*} (n : ℕ) (B : ℕ)
    (A : I → Fin n → ℤ) (b : I → ℤ) (hA : ∀ i j, (A i j).natAbs ≤ B)
    (hb : ∀ i, (b i).natAbs ≤ B) (large : growth n B < p) :
    feasible ℝ A b ↔ feasible (ZMod p) A b := by
  induction n generalizing B b with
  | zero =>
    have h (K : Type) [Field K] : feasible K A b ↔ ∀ i, (b i : K) = 0 := by
      constructor
      · rintro ⟨v,hv⟩ i
        simpa [row] using (hv i).symm
      · intro h
        exact ⟨0,fun i => by simp [row, h]⟩
    rw [h ℝ, h (ZMod p)]
    apply forall_congr'
    intro i
    rw [small_cast ((hb i).trans_lt large), Int.cast_eq_zero]
  | succ n ih =>
    have base : B < p := (base_le_growth (n+1) B).trans_lt large
    have inc : B ≤ 2*B*B+B := Nat.le_add_left _ _
    by_cases hz : ∀ i, A i 0 = 0
    · rw [feasible_drop ℝ A b hz, feasible_drop (ZMod p) A b hz]
      exact ih _ _ _ (fun i j => (hA i j.succ).trans inc) (fun i => (hb i).trans inc) large
    · obtain ⟨r,hr⟩ := not_forall.mp hz
      have hrR : (A r 0 : ℝ) ≠ 0 := by exact_mod_cast hr
      have hrP : (A r 0 : ZMod p) ≠ 0 := fun h => hr ((small_cast ((hA r 0).trans_lt base)).mp h)
      rw [feasible_pivot ℝ A b r hrR, feasible_pivot (ZMod p) A b r hrP]
      exact ih _ _ _ (fun i j => combine_bound (hA r 0) (hA i j.succ) (hA i 0) (hA r j.succ))
        (fun i => combine_bound (hA r 0) (hb i) (hA i 0) (hb r)) large

theorem row_add {I K : Type*} [Fintype I] [Field K] (a : I → ℤ) (u v : I → K) :
    row a (u + v) = row a u + row a v := by
  simp [row, mul_add, Finset.sum_add_distrib]

theorem row_scale {I K : Type*} [Fintype I] [Field K] (a : I → ℤ) (t : K) (v : I → K) :
    row a (t • v) = t * row a v := by
  simp only [row, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

def kernel (K : Type*) [Field K] {I J : Type*} [Fintype J] (A : I → J → ℤ) :
    Submodule K (J → K) where
  carrier := {v | ∀ i, row (A i) v = 0}
  zero_mem' := by simp [row]
  add_mem' := fun hu hv i => by rw [row_add, hu i, hv i, add_zero]
  smul_mem' := fun t _ hv i => by rw [row_scale, hv i, mul_zero]

/-- An explicit avoidance argument for real or finite fields. -/
theorem avoid {K J : Type*} [Field K] (U : Submodule K (J → K)) (s : Finset J)
    (room : ∀ F : Finset K, F.card ≤ s.card → ∃ t, t ∉ F)
    (one : ∀ i ∈ s, ∃ v ∈ U, v i ≠ 0) : ∃ v ∈ U, ∀ i ∈ s, v i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,U.zero_mem,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u,hu,us⟩ := ih
      (fun F hF => room F (hF.trans (Finset.card_le_card (Finset.subset_insert a s))))
      (fun i hi => one i (Finset.mem_insert_of_mem hi))
    obtain ⟨v,hv,va⟩ := one a (Finset.mem_insert_self a s)
    let roots := (insert a s).image (fun i => -u i / v i)
    obtain ⟨t,ht⟩ := room roots Finset.card_image_le
    refine ⟨u+t • v, U.add_mem hu (U.smul_mem t hv), fun i hi hz => ?_⟩
    change u i + t*v i = 0 at hz
    by_cases zero : v i = 0
    · have hia : i ≠ a := fun h => va (h ▸ zero)
      exact us i ((Finset.mem_insert.mp hi).resolve_left hia) (by simpa [zero] using hz)
    · apply ht
      refine Finset.mem_image.mpr ⟨i,hi,?_⟩
      symm
      apply (eq_div_iff zero).mpr
      linear_combination hz

def full (K : Type*) [Field K] {I J : Type*} [Fintype J] (A : I → J → ℤ) : Prop :=
  ∃ v ∈ kernel K A, ∀ j, v j ≠ 0

def pinned {I J : Type*} [DecidableEq J] (A : I → J → ℤ) (j : J) : Option I → J → ℤ
  | none => Pi.single j 1
  | some i => A i

def rhs {I : Type*} : Option I → ℤ
  | none => 1
  | some _ => 0

theorem row_single {J K : Type*} [Fintype J] [DecidableEq J] [Field K]
    (j : J) (c : ℤ) (v : J → K) : row (Pi.single j c) v = (c : K)*v j := by
  classical
  unfold row
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

theorem pin_iff (K : Type*) [Field K] {I J : Type*} [Fintype J] [DecidableEq J]
    (A : I → J → ℤ) (j : J) :
    feasible K (pinned A j) rhs ↔ ∃ v ∈ kernel K A, v j ≠ 0 := by
  constructor
  · rintro ⟨v,hv⟩
    have one : v j = 1 := by simpa [pinned,rhs,row_single] using hv none
    exact ⟨v,fun i => by simpa [pinned,rhs] using hv (some i), one ▸ one_ne_zero⟩
  · rintro ⟨v,hv,hj⟩
    refine ⟨(v j)⁻¹ • v, ?_⟩
    rintro (_ | i)
    · simp [pinned,rhs,row_single,hj]
    · simp only [pinned,rhs,Int.cast_zero]
      rw [row_scale, hv i, mul_zero]

theorem full_iff_pins (K : Type*) [Field K] {I J : Type*} [Fintype J] [DecidableEq J]
    (A : I → J → ℤ) (room : ∀ F : Finset K, F.card ≤ Fintype.card J → ∃ t, t ∉ F) :
    full K A ↔ ∀ j, feasible K (pinned A j) rhs := by
  constructor
  · rintro ⟨v,hv,hs⟩ j
    exact (pin_iff K A j).mpr ⟨v,hv,hs j⟩
  · intro h
    obtain ⟨v,hv,good⟩ := avoid (kernel K A) Finset.univ (by simpa using room)
      (fun j _ => (pin_iff K A j).mp (h j))
    exact ⟨v,hv,fun j => good j (Finset.mem_univ _)⟩

theorem field_room {p k : ℕ} [Fact p.Prime] (hp : k < p)
    (F : Finset (ZMod p)) (hF : F.card ≤ k) : ∃ t, t ∉ F := by
  classical
  by_contra! h
  have eq := Finset.eq_univ_of_forall h
  rw [eq, Finset.card_univ, ZMod.card] at hF
  omega

theorem reindex (K : Type*) [Field K] {I J L : Type*} [Fintype J] [Fintype L]
    (A : I → J → ℤ) (b : I → ℤ) (e : L ≃ J) :
    feasible K A b ↔ feasible K (fun i j => A i (e j)) b := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨fun j => v (e j),fun i => (e.sum_comp (fun j => (A i j : K)*v j)).trans (hv i)⟩
  · rintro ⟨v,hv⟩
    refine ⟨fun j => v (e.symm j),fun i => ?_⟩
    have h := e.symm.sum_comp (fun j => (A i (e j) : K)*v j)
    simpa [row] using (show (∑ j, (A i (e (e.symm j)) : K)*v (e.symm j)) = (b i : K) from
      h.trans (hv i))

theorem full_transfer {p : ℕ} [Fact p.Prime] {I J : Type*} [Fintype J] [DecidableEq J]
    (A : I → J → ℤ) {B : ℕ} (hB : 1 ≤ B) (bound : ∀ i j, (A i j).natAbs ≤ B)
    (size : Fintype.card J < p) (large : growth (Fintype.card J) B < p) :
    full ℝ A ↔ full (ZMod p) A := by
  classical
  rw [full_iff_pins ℝ A (fun F _ => Infinite.exists_notMem_finset F), full_iff_pins (ZMod p) A (field_room size)]
  apply forall_congr'
  intro j
  let e := (Fintype.equivFin J).symm
  rw [reindex ℝ (pinned A j) rhs e, reindex (ZMod p) (pinned A j) rhs e]
  apply transfer _ B _ _ _ _ large
  · rintro (_ | i) k
    · by_cases hk : e k = j
      · simpa [pinned,hk] using hB
      · simp [pinned,Pi.single_eq_of_ne hk]
    · exact bound i (e k)
  · rintro (_ | i)
    · simpa [rhs] using hB
    · simp [rhs]

/-- Reciprocal-height data for a fixed catalogue of marked triples. The integer
ratio on a mark is a/b. One site can occur in any number of roles. -/
def reciprocalMarks (K : Type*) [Field K] {I E : Type*} (x y z : E → I) (a b : E → ℤ) : Prop :=
  ∃ u w v : I → K, (∀ i, u i ≠ 0 ∧ w i ≠ 0 ∧ v i ≠ 0 ∧ w i-v i=u i) ∧
    ∀ e, (b e : K)*u (z e) = ((b e-a e : ℤ) : K)*w (x e) ∧
      (a e : K)*u (y e) = ((b e-a e : ℤ) : K)*v (x e)

/-- The two barycentric coefficient equations for the homogeneous lift. -/
def scalarMarks (K : Type*) [Field K] {I E : Type*} (x y z : E → I) (a b : E → ℤ) : Prop :=
  ∃ h s : I → K, (∀ i, h i ≠ 0 ∧ s i ≠ 0 ∧ s i ≠ 1) ∧
    ∀ e, ((b e-a e : ℤ) : K)*h (z e) = (b e : K)*(1-s (x e))*h (x e) ∧
      (a e : K)*h (z e) = (b e : K)*s (x e)*h (y e)

theorem ratio_equiv {K : Type*} [Field K] (a b c ux uy uz w v : K)
    (hx : ux ≠ 0) (hy : uy ≠ 0) (hz : uz ≠ 0) (hw : w ≠ 0) (link : w-v=ux) :
    (b*uz=c*w ∧ a*uy=c*v) ↔
      (c/uz=b*(1-v/w)/ux ∧ a/uz=b*(v/w)/uy) := by
  have s : 1-v/w=ux/w := by rw [← link]; field_simp
  have cancel : b*(ux/w)/ux = b/w := by field_simp
  have second : a/uz=b*(v/w)/uy ↔ a*uy*w=b*uz*v := by
    field_simp [hy,hz,hw]
  rw [s,cancel,div_eq_div_iff hz hw,second]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨h1.symm,by rw [h2,h1]; ring⟩
  · rintro ⟨h1,h2⟩
    refine ⟨h1.symm,mul_right_cancel₀ hw ?_⟩
    rw [h2,← h1]
    ring

theorem reciprocal_iff_scalar (K : Type*) [Field K] {I E : Type*}
    (x y z : E → I) (a b : E → ℤ) :
    reciprocalMarks K x y z a b ↔ scalarMarks K x y z a b := by
  constructor
  · rintro ⟨u,w,v,ok,eq⟩
    refine ⟨fun i => (u i)⁻¹,fun i => v i/w i,?_,?_⟩
    · intro i
      obtain ⟨hu,hw,hv,link⟩ := ok i
      refine ⟨inv_ne_zero hu,div_ne_zero hv hw,fun he => hu ?_⟩
      have same := (div_eq_one_iff_eq hw).mp he
      simpa [same] using link.symm
    · intro e
      simpa only [div_eq_mul_inv] using (ratio_equiv _ _ _ _ _ _ _ _
        (ok (x e)).1 (ok (y e)).1 (ok (z e)).1 (ok (x e)).2.1 (ok (x e)).2.2.2).mp (eq e)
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
    apply (ratio_equiv _ _ _ _ _ _ _ _ (hu (x e)) (hu (y e)) (hu (z e)) (hw (x e)) (link (x e))).mpr
    rw [ratio]
    simpa only [div_eq_mul_inv,u,inv_inv] using eq e

/-- Three columns per physical site; each individual marked triple adds two rows.
The site row is shared by all occurrences of that site. -/
def markRows {I E : Type*} [DecidableEq I] (x y z : E → I) (a b : E → ℤ) :
    I ⊕ (E ⊕ E) → (Fin 3 × I) → ℤ
  | .inl i => Pi.single (1,i) 1 - Pi.single (2,i) 1 - Pi.single (0,i) 1
  | .inr (.inl e) => Pi.single (0,z e) (b e) - Pi.single (1,x e) (b e-a e)
  | .inr (.inr e) => Pi.single (0,y e) (a e) - Pi.single (2,x e) (b e-a e)

theorem row_sub {J K : Type*} [Fintype J] [Field K] (a b : J → ℤ) (v : J → K) :
    row (a-b) v = row a v - row b v := by
  simp [row, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem markRows_iff (K : Type*) [Field K] {I E : Type*} [Fintype I] [DecidableEq I]
    (x y z : E → I) (a b : E → ℤ) :
    full K (markRows x y z a b) ↔ reciprocalMarks K x y z a b := by
  constructor
  · rintro ⟨f,ker,nonzero⟩
    refine ⟨fun i => f (0,i),fun i => f (1,i),fun i => f (2,i),?_,?_⟩
    · intro i
      refine ⟨nonzero _,nonzero _,nonzero _,?_⟩
      have hi := ker (Sum.inl i)
      simpa only [markRows,row_sub,row_single,Int.cast_one,one_mul,sub_eq_zero] using hi
    · intro e
      constructor
      · have hi := ker (Sum.inr (Sum.inl e))
        simpa only [markRows,row_sub,row_single,sub_eq_zero] using hi
      · have hi := ker (Sum.inr (Sum.inr e))
        simpa only [markRows,row_sub,row_single,sub_eq_zero] using hi
  · rintro ⟨u,w,v,ok,h⟩
    let f (j : Fin 3 × I) := if j.1=0 then u j.2 else if j.1=1 then w j.2 else v j.2
    refine ⟨f,?_,?_⟩
    · rintro (i | (e | e))
      · simpa [markRows,row_sub,row_single,f,sub_eq_zero] using (ok i).2.2.2
      · simpa [markRows,row_sub,row_single,f,sub_eq_zero] using (h e).1
      · simpa [markRows,row_sub,row_single,f,sub_eq_zero] using (h e).2
    · rintro ⟨j,i⟩
      dsimp [f]
      split_ifs
      · exact (ok i).1
      · exact (ok i).2.1
      · exact (ok i).2.2.1

theorem single_bound {J : Type*} [DecidableEq J] (i j : J) (c : ℤ) :
    ((Pi.single i c : J → ℤ) j).natAbs ≤ c.natAbs := by
  by_cases h : j=i
  · simp [h]
  · simp [Pi.single_eq_of_ne h]

theorem markRows_bound {I E : Type*} [DecidableEq I] (x y z : E → I) (a b : E → ℤ)
    {B : ℕ} (hB : 1 ≤ B)
    (bound : ∀ e, (a e).natAbs ≤ B ∧ (b e).natAbs ≤ B ∧ (b e-a e).natAbs ≤ B) :
    ∀ i j, ((markRows x y z a b i) j).natAbs ≤ 3*B := by
  rintro (i | (e | e)) j
  · simp only [markRows,Pi.sub_apply]
    refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (Int.natAbs_sub_le _ _) le_rfl).trans ?_)
    have a0 := single_bound (0,i) j 1
    have a1 := single_bound (1,i) j 1
    have a2 := single_bound (2,i) j 1
    norm_num at a0 a1 a2
    omega
  · exact (Int.natAbs_sub_le _ _).trans <| (Nat.add_le_add
      ((single_bound _ j _).trans (bound e).2.1) ((single_bound _ j _).trans (bound e).2.2)).trans (by omega)
  · exact (Int.natAbs_sub_le _ _).trans <| (Nat.add_le_add
      ((single_bound _ j _).trans (bound e).1) ((single_bound _ j _).trans (bound e).2.2)).trans (by omega)

theorem scalar_transfer {p : ℕ} [Fact p.Prime] {I E : Type*} [Fintype I] [DecidableEq I]
    (x y z : E → I) (a b : E → ℤ) {B : ℕ} (hB : 1 ≤ B)
    (bound : ∀ e, (a e).natAbs ≤ B ∧ (b e).natAbs ≤ B ∧ (b e-a e).natAbs ≤ B)
    (size : 3*Fintype.card I < p) (large : growth (3*Fintype.card I) (3*B) < p) :
    scalarMarks ℝ x y z a b ↔ scalarMarks (ZMod p) x y z a b := by
  rw [← reciprocal_iff_scalar, ← reciprocal_iff_scalar, ← markRows_iff, ← markRows_iff]
  exact full_transfer _ (by omega : 1 ≤ 3*B) (markRows_bound x y z a b hB bound)
    (by simpa using size) (by simpa using large)

/-- Affine independence of the endpoints identifies the two scalar coefficients
in the homogeneous-vector identity in the assigned problem. -/
theorem homogeneous_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (x y z : V) (a b hx hy hz s : K) (hb : b ≠ 0) (hxy : x ≠ y)
    (place : b • z = (b-a) • x + a • y) :
    ((hz,hz • z) = (1-s) • (hx,hx • x) + s • (hy,hy • y)) ↔
    ((b-a)*hz=b*(1-s)*hx ∧ a*hz=b*s*hy) := by
  have expand : ((b-a)*hz) • x + (a*hz) • y = b • (hz • z) := by
    calc
      _ = hz • ((b-a) • x + a • y) := by
        simp only [smul_add,smul_smul,mul_comm hz]
      _ = b • (hz • z) := by rw [← place, smul_comm hz b z]
  constructor
  · intro e
    have scalar : hz=(1-s)*hx+s*hy := congrArg Prod.fst e
    have vector : hz • z=(1-s) • (hx • x)+s • (hy • y) := congrArg Prod.snd e
    let L := (b-a)*hz-b*(1-s)*hx
    let R := a*hz-b*s*hy
    have total : L+R=0 := by dsimp [L,R]; linear_combination b*scalar
    have mix : ((b-a)*hz) • x+(a*hz) • y =
        (b*(1-s)*hx) • x+(b*s*hy) • y := by
      rw [expand,vector]; simp only [smul_add,smul_smul,mul_assoc]
    have zero : L • x + R • y = 0 := by
      calc
        _ = (((b-a)*hz) • x+(a*hz) • y)-((b*(1-s)*hx) • x+(b*s*hy) • y) := by
          dsimp [L,R]; simp only [sub_smul]; abel
        _ = 0 := sub_eq_zero.mpr mix
    have left : L = -R := eq_neg_of_add_eq_zero_left total
    have rz : R • (y-x) = 0 := by
      rw [left,neg_smul] at zero
      rw [smul_sub]
      simpa only [sub_eq_add_neg,add_comm] using zero
    have r0 := (smul_eq_zero.mp rz).resolve_right (sub_ne_zero.mpr hxy.symm)
    have l0 : L = 0 := by simpa [r0] using total
    exact ⟨sub_eq_zero.mp l0,sub_eq_zero.mp r0⟩
  · rintro ⟨l,r⟩
    apply Prod.ext
    · change hz=(1-s)*hx+s*hy
      apply mul_left_cancel₀ hb
      calc
        b*hz = (b-a)*hz+a*hz := by ring
        _ = b*((1-s)*hx+s*hy) := by rw [l,r]; ring
    · change hz • z=(1-s) • (hx • x)+s • (hy • y)
      apply smul_right_injective V hb
      change b • (hz • z) = b • ((1-s) • (hx • x) + s • (hy • y))
      rw [← expand,l,r]
      simp only [smul_add,smul_smul,mul_assoc]

/-- A single modulus works simultaneously for every selection from the same
catalogue of rationally parametrized marks. Only the parameters are reduced.
The original geometry, the physical point labels and all incidence tests stay fixed. -/
theorem fixed_markings_transfer {p : ℕ} [Fact p.Prime] {I E V : Type*} [Fintype I]
    [DecidableEq I] [AddCommGroup V] [Module ℝ V]
    (P : I → V) (x y z : E → I) (a b : E → ℤ)
    (distinct : ∀ e, P (x e) ≠ P (y e)) (den : ∀ e, b e ≠ 0)
    (place : ∀ e, (b e : ℝ) • P (z e) = ((b e : ℝ)-(a e : ℝ)) • P (x e)+(a e : ℝ) • P (y e))
    {B : ℕ} (hB : 1 ≤ B)
    (bound : ∀ e, (a e).natAbs ≤ B ∧ (b e).natAbs ≤ B ∧ (b e-a e).natAbs ≤ B)
    (size : 3*Fintype.card I < p) (large : growth (3*Fintype.card I) (3*B) < p)
    (T : Set E) :
    (∃ h s : I → ℝˣ, (∀ i, s i ≠ 1) ∧
      let X (i : I) : ℝ × V := ((h i : ℝ),(h i : ℝ) • P i)
      ∀ e ∈ T, X (z e) = (1-(s (x e) : ℝ)) • X (x e)+(s (x e) : ℝ) • X (y e)) ↔
    scalarMarks (ZMod p) (fun e : T => x e) (fun e : T => y e) (fun e : T => z e)
      (fun e : T => a e) (fun e : T => b e) := by
  refine Iff.trans ?_ (scalar_transfer (fun e : T => x e) (fun e : T => y e)
    (fun e : T => z e) (fun e : T => a e) (fun e : T => b e) hB
    (fun e => bound e) size large)
  constructor
  · rintro ⟨h,s,hs,hw⟩
    refine ⟨fun i => h i,fun i => s i,fun i => ⟨(h i).ne_zero,(s i).ne_zero,
      fun hi => hs i (Units.ext hi)⟩,?_⟩
    intro e
    have hb : (b e : ℝ) ≠ 0 := by exact_mod_cast den e
    simpa only [Int.cast_sub] using
      (homogeneous_iff _ _ _ _ _ _ _ _ _ hb (distinct e) (place e)).mp (hw e e.2)
  · rintro ⟨h,s,hs,eq⟩
    refine ⟨fun i => Units.mk0 (h i) (hs i).1, fun i => Units.mk0 (s i) (hs i).2.1,?_,?_⟩
    · intro i hi
      exact (hs i).2.2 (congrArg (Units.val : ℝˣ → ℝ) hi)
    · dsimp only
      intro e he
      have hb : (b e : ℝ) ≠ 0 := by exact_mod_cast den e
      apply (homogeneous_iff _ _ _ _ _ _ _ _ _ hb (distinct e) (place e)).mpr
      simpa only [Int.cast_sub, Units.val_mk0] using eq ⟨e,he⟩

end MarkTransfer
