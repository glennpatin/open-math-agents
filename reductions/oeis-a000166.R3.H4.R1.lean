import OMAReductions.R_oeis_a000166_R3

-- Credit: @glennpatin
/-!
# Lift the exceptional-prime sieve for large powers of derangements

Write n = x+2 and C = D_x + D_(x+1), so D_n = (n−1)C.
At a putative large-exponent power, every odd prime dividing n−1 contributes
at least three extra factors to C. Lifting the signed residue rules out 27
and 121 as divisors of n−1. The remaining index either has a squarefree
radical with index at most 3, or has a repeated prime above 131072 satisfying
the condition that the sum of 0! through (p−1)! equals 1+p modulo p². In both cases n−1 must also belong to OEIS A057245. The local gcd computation rules out every large-exponent power for 10000 < n ≤ 131073.
The index classes at 3 and 11 are certified by unit slopes. In particular,
33 dividing n−1 rules out n below 18216652746398475700.
-/
namespace OMA.R_oeis_a000166_R3_H4_R1

theorem signed_residue (M n : ℕ) :
    (-1 : ℤ)^n * (numDerangements n : ℤ) ≡
      Nat.rec (1 : ℤ) (fun j x => (1 - ((j : ℤ) + 1) * x) % (M : ℤ)) n [ZMOD (M : ℤ)] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [A000166.signedDerangements_succ]
    push_cast
    exact ((Int.ModEq.refl 1).sub (ih.mul_left ((n : ℤ)+1))).trans (Int.mod_modEq _ _).symm

/-- An interval of consecutive coefficients acts by an affine map. Splitting
the interval gives both its product and its sum of prefix products. Every
exceptional modulus in the interval divides their adjusted gcd. -/
theorem divides_block_certificate
    (b : ℕ → ℕ → ℕ × ℕ) (b0 : ∀ a, b 0 a = (a,1))
    (bs : ∀ d a, b (d+1) a =
      ((b d a).1*(b d (a+2^d)).1, (b d a).2+(b d a).1*(b d (a+2^d)).2))
    (d m : ℕ) (hm : 0 < m) (hbound : m ≤ 2^d)
    (hr : (-1 : ℤ)^(m-1) * (numDerangements (m-1) : ℤ) ≡ 1 [ZMOD (m : ℤ)]) :
    m ∣ Nat.gcd (b d 1).1 ((b d 1).2-1) := by
  let w : ℕ → ℕ → ℕ → ℕ := Nat.rec (fun _ z => z) (fun _ prev a z => 1+a*prev (a+1) z)
  have w0 (a z : ℕ) : w 0 a z = z := rfl
  have ws (l a z : ℕ) : w (l+1) a z = 1+a*w l (a+1) z := rfl
  have split (l k a z : ℕ) : w (l+k) a z = w l a (w k (a+l) z) := by
    induction l generalizing a with
    | zero => simp [w0]
    | succ l ih =>
      rw [Nat.succ_add, ws, ws, ih, show a+1+l = a+(l+1) by omega]
  have evalBlock (i a z : ℕ) : w (2^i) a z = (b i a).2 + (b i a).1*z := by
    induction i generalizing a z with
    | zero => rw [pow_zero, b0]; rfl
    | succ i ih =>
      rw [pow_succ, Nat.mul_two, split, ih, ih, bs]
      ring
  have pos (i a : ℕ) : 0 < (b i a).2 := by
    induction i generalizing a with
    | zero => simp [b0]
    | succ i ih => rw [bs]; exact Nat.add_pos_left (ih a) _
  have factor (i a : ℕ) (hlo : a ≤ m) (hhi : m < a+2^i) : m ∣ (b i a).1 := by
    induction i generalizing a with
    | zero =>
      simp only [pow_zero] at hhi
      have h : m=a := by omega
      simp [b0,h]
    | succ i ih =>
      rw [pow_succ] at hhi
      rw [bs]
      by_cases h : m < a+2^i
      · exact dvd_mul_of_dvd_left (ih a hlo h) _
      · exact dvd_mul_of_dvd_right (ih (a+2^i) (by omega) (by omega)) _
  have signed (n l a : ℕ) (hn : n < l) (ha : (a : ℤ) ≡ -(n : ℤ) [ZMOD (m : ℤ)]) :
      (Int.ofNat (w l a 0)) ≡ (-1 : ℤ)^n * (numDerangements n : ℤ) [ZMOD (m : ℤ)] := by
    simp only [Int.ofNat_eq_natCast]
    induction n generalizing l a with
    | zero =>
      cases l with
      | zero => omega
      | succ l =>
        simp only [ws, Nat.cast_add, Nat.cast_one, Nat.cast_mul, A000166.signedDerangements_zero]
        have h0 : (a : ℤ) ≡ 0 [ZMOD (m : ℤ)] := by simpa using ha
        simpa only [Int.ofNat_eq_natCast, zero_mul, add_zero] using (Int.ModEq.refl 1).add (h0.mul_right (Int.ofNat (w l (a+1) 0)))
    | succ n ih =>
      cases l with
      | zero => omega
      | succ l =>
        have ha' : ((a+1 : ℕ) : ℤ) ≡ -(n : ℤ) [ZMOD (m : ℤ)] := by
          convert! ha.add (Int.ModEq.refl 1) using 1; push_cast; ring
        have hrec := ih l (a+1) (by omega) ha'
        rw [ws, A000166.signedDerangements_succ]
        push_cast
        convert! (Int.ModEq.refl 1).add (ha.mul hrec) using 1; push_cast; ring
  apply Nat.dvd_gcd (factor d 1 hm (by omega))
  have start : ((1 : ℕ) : ℤ) ≡ -((m-1 : ℕ) : ℤ) [ZMOD (m : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    convert! (dvd_neg.mpr (dvd_refl (m : ℤ))) using 1; push_cast; ring
  have h := (signed (m-1) (2^d) 1 (by omega) start).trans hr
  rw [evalBlock] at h
  simp only [Int.ofNat_eq_natCast, mul_zero, add_zero] at h
  have hpos := pos d 1
  exact_mod_cast (show (m : ℤ) ∣ (((b d 1).2-1 : ℕ) : ℤ) by
    rw [Nat.cast_sub (by omega : 1 ≤ (b d 1).2)]
    exact Int.modEq_iff_dvd.mp h.symm)

set_option maxHeartbeats 4000000 in
/-- A single exact gcd suffices for all primes in the interval. -/
theorem small_residue_primes {p : ℕ} (hp : p.Prime) (hle : p ≤ 131072)
    (h : (-1 : ℤ)^(p-1) * (numDerangements (p-1) : ℤ) ≡ 1 [ZMOD (p : ℤ)]) :
    p = 3 ∨ p = 11 := by
  let b : ℕ → ℕ → ℕ × ℕ := Nat.rec (fun a => (a,1)) (fun d prev a =>
    let v := prev a
    let w := prev (a+2^d)
    (v.1*w.1, v.2+v.1*w.2))
  have cert : Nat.gcd (b 17 1).1 ((b 17 1).2-1) = 99 := by
    dsimp only [b]
    decide +kernel
  have hd := divides_block_certificate b (fun _ => rfl) (fun _ _ => rfl) 17 p hp.pos hle h
  rw [cert, show 99 = 3^2*11 by decide] at hd
  rcases hp.dvd_mul.mp hd with h3|h11
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h3))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp h11)

theorem lifted_residue {x M : ℕ} (hM : 0 < M) (hm : M ∣ x+1)
    (hc : M ∣ numDerangements x + numDerangements (x+1)) :
    (-1 : ℤ)^(M-1) * (numDerangements (M-1) : ℤ) ≡ 1 [ZMOD (M : ℤ)] := by
  obtain ⟨t, ht⟩ := hm
  obtain ⟨j, rfl⟩ : ∃ j, t = j+1 := ⟨t-1, by
    have : t ≠ 0 := by rintro rfl; simp at ht
    omega⟩
  have htop : (-1 : ℤ)^(x+1) * (numDerangements (x+1) : ℤ) ≡ 1 [ZMOD (M : ℤ)] := by
    simpa only [Nat.zero_add, ← ht, A000166.signedDerangements_zero] using
      A000166.signed_mod_multiple M 0 (j+1)
  have hx : x = M-1 + M*j := by rw [Nat.mul_succ] at ht; omega
  have hlow := A000166.signed_mod_multiple M (M-1) j
  rw [← hx] at hlow
  have he : (-1 : ℤ)^x * (numDerangements x : ℤ) ≡
      (-1 : ℤ)^(x+1) * (numDerangements (x+1) : ℤ) [ZMOD (M : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show (-1 : ℤ)^(x+1) * (numDerangements (x+1) : ℤ) - (-1)^x * numDerangements x =
        (-1)^(x+1) * ((numDerangements x : ℤ) + numDerangements (x+1)) by rw [pow_succ]; ring]
    apply dvd_mul_of_dvd_right
    exact_mod_cast hc
  exact hlow.symm.trans (he.trans htop)

/-- The size restriction leaves room for three more powers than the index
valuation for every odd prime. -/
theorem index_exponent_gap {n p k : ℕ} (hn : 10000 < n) (hk : n < 2^k) (hp : p.Prime)
    (hp3 : 3 ≤ p) : (n-1).factorization p + 3 ≤ k := by
  let e := (n-1).factorization p
  have hd : p^e ∣ n-1 := (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hle := Nat.le_of_dvd (by omega : 0 < n-1) hd
  have grow : ∀ t : ℕ, 2^(t+4+2) ≤ 3^(t+4) := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show t.succ+4+2 = (t+4+2)+1 by omega, show t.succ+4 = (t+4)+1 by omega,
        pow_succ 2 (t+4+2), pow_succ 3 (t+4)]
      omega
  change e+3 ≤ k
  by_contra! H
  by_cases he : 4 ≤ e
  · have hg := grow (e-4)
    rw [Nat.sub_add_cancel he] at hg
    have hh := calc
      2^k ≤ 2^(e+2) := pow_le_pow_right' (by decide : 1 ≤ 2) (by omega)
      _ ≤ 3^e := hg
      _ ≤ p^e := pow_le_pow_left' hp3 e
    omega
  · have hk5 := pow_le_pow_right' (by decide : 1 ≤ 2) (show k ≤ 5 by omega)
    norm_num at hk5
    omega

theorem cube_dvd_cofactor {x a k p : ℕ} (hn : 10000 < x+2) (hk : x+2 < 2^k)
    (ha : 1 < a) (hp : p.Prime) (hp3 : 3 ≤ p) (hm : p ∣ x+1)
    (heq : numDerangements (x+2) = a^k) :
    p^3 ∣ numDerangements x + numDerangements (x+1) := by
  let c := numDerangements x + numDerangements (x+1)
  have he : (x+1)*c = a^k := (numDerangements_add_two x).symm.trans heq
  have hc : c ≠ 0 := by
    intro h
    have hzero : a^k = 0 := by rw [← he, h, mul_zero]
    exact (pow_ne_zero k (by omega : a ≠ 0)) hzero
  have ha' := hp.dvd_of_dvd_pow (he ▸ dvd_mul_of_dvd_left hm c)
  have hpos := hp.factorization_pos_of_dvd (by omega : a ≠ 0) ha'
  have he' := congrArg (fun t : ℕ => t.factorization p) he
  change ((x+1)*c).factorization p = (a^k).factorization p at he'
  rw [Nat.factorization_mul (by omega) hc, Finsupp.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] at he'
  have hg := index_exponent_gap hn hk hp hp3
  rw [show x+2-1 = x+1 by omega] at hg
  have hmul : k ≤ k*a.factorization p := Nat.le_mul_of_pos_right _ hpos
  exact (hp.pow_dvd_iff_le_factorization hc).mpr (by omega)

set_option maxRecDepth 4096 in
theorem exclude_small_powers {x : ℕ}
    (cube : ∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ x+1 →
      p^3 ∣ numDerangements x + numDerangements (x+1)) :
    (¬ 27 ∣ x+1) ∧ (¬ 121 ∣ x+1) := by
  constructor
  · intro h
    have hh := lifted_residue (by decide : 0 < 27) h
      (cube 3 (by decide) (by decide) (dvd_trans (by decide : 3 ∣ 27) h))
    have v := (signed_residue 27 26).symm.trans hh
    exact (by decide +kernel : ¬ Nat.rec (1 : ℤ) (fun j z => (1-((j : ℤ)+1)*z)%27) 26 ≡ 1 [ZMOD 27]) v
  · intro h
    have hh := lifted_residue (by decide : 0 < 121) h
      (dvd_trans (by decide : 121 ∣ 11^3)
        (cube 11 (by decide) (by decide) (dvd_trans (by decide : 11 ∣ 121) h)))
    have v := (signed_residue 121 120).symm.trans hh
    exact (by decide +kernel : ¬ Nat.rec (1 : ℤ) (fun j z => (1-((j : ℤ)+1)*z)%121) 120 ≡ 1 [ZMOD 121]) v

/-- The large-exponent equation forces an exceptional prime divisor even
without assuming a residue condition on the index. -/
theorem forced_residue {n a k p : ℕ} (hn : 2 < n) (hk : n < 2^k) (hp : p.Prime)
    (hd : p ∣ n-1) (eqn : numDerangements n = a^k) :
    (-1 : ℤ)^(p-1) * (numDerangements (p-1) : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
  by_contra bad
  have hn0 : n-1 ≠ 0 := by omega
  have pos := hp.factorization_pos_of_dvd hn0 hd
  have hle := Nat.le_of_dvd pos (A000166.power_exponent_dvd_inherited_factorization hn hp hd bad eqn)
  have hb := calc
    2^k ≤ 2^((n-1).factorization p) := pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) hle
    _ ≤ p^((n-1).factorization p) := pow_le_pow_left' hp.two_le _
    _ ≤ n-1 := Nat.le_of_dvd (by omega) ((hp.pow_dvd_iff_le_factorization hn0).mpr le_rfl)
  omega

/-- Every remaining index has an exceptional prime factor above the checked
interval. The two small primes can contribute at most a factor of 99. -/
theorem has_large_factor {x a k : ℕ} (hn : 10000 < x+2) (hk : x+2 < 2^k)
    (ha : 1 < a) (eqn : numDerangements (x+2) = a^k) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x+1 ∧ 131072 < p := by
  obtain ⟨h27,h121⟩ := exclude_small_powers (fun p hp h3 hd => cube_dvd_cofactor hn hk ha hp h3 hd eqn)
  by_contra bad
  have hm0 : x+1 ≠ 0 := by omega
  have hd99 : x+1 ∣ 99 := by
    apply (Nat.factorization_le_iff_dvd hm0 (by decide)).mp
    intro p
    by_cases hp : p.Prime
    · by_cases hd : p ∣ x+1
      · have hb : p ≤ 131072 := by by_contra! hb; exact bad ⟨p,hp,hd,hb⟩
        have hres := forced_residue (by omega : 2 < x+2) hk hp (by simpa using hd) eqn
        rcases small_residue_primes hp hb hres with rfl|rfl
        · have h := mt (hp.pow_dvd_iff_le_factorization hm0 (k := 3)).mpr h27
          have c := (hp.pow_dvd_iff_le_factorization (by decide : (99 : ℕ) ≠ 0)).mp (by decide : 3^2 ∣ 99)
          omega
        · have h := mt (hp.pow_dvd_iff_le_factorization hm0 (k := 2)).mpr h121
          have c := (hp.pow_dvd_iff_le_factorization (by decide : (99 : ℕ) ≠ 0)).mp (by decide : 11^1 ∣ 99)
          omega
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have := Nat.le_of_dvd (by decide : 0 < 99) hd99
  omega

/-- This bounded large-exponent theorem has no parity, primality, or
factorization hypothesis. -/
theorem bounded_large_exponent {n a k : ℕ} (hn : 10000 < n) (hb : n ≤ 131073)
    (ha : 1 < a) (hk : n < 2^k) : numDerangements n ≠ a^k := by
  intro he
  obtain ⟨x,rfl⟩ : ∃ x : ℕ, n=x+2 := ⟨n-2,by omega⟩
  obtain ⟨p,_,hd,hl⟩ := has_large_factor hn hk ha he
  have hle := Nat.le_of_dvd (by omega : 0 < x+1) hd
  omega

/-- A large power supplies the full index factor a second time in the
cofactor, including at repeated primes. -/
theorem index_dvd_cofactor {x a k : ℕ} (hn : 10000 < x+2) (hk : x+2 < 2^k)
    (ha : 1 < a) (eqn : numDerangements (x+2) = a^k) :
    x+1 ∣ numDerangements x + numDerangements (x+1) := by
  let c := numDerangements x + numDerangements (x+1)
  have he : (x+1)*c=a^k := (numDerangements_add_two x).symm.trans eqn
  have hm0 : x+1 ≠ 0 := by omega
  have ha0 : a ≠ 0 := by omega
  have hc0 : c ≠ 0 := by intro hz; exact (pow_ne_zero k ha0) (by simpa [hz] using he.symm)
  obtain ⟨h27,_⟩ := exclude_small_powers (fun p hp h3 hd => cube_dvd_cofactor hn hk ha hp h3 hd eqn)
  apply (Nat.factorization_le_iff_dvd hm0 hc0).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ x+1
    · by_cases h2 : p=2
      · subst p
        have h := forced_residue (by omega : 2 < x+2) hk hp (by simpa using hd) eqn
        exact False.elim ((by decide +kernel : ¬ ((-1 : ℤ)^(2-1 : ℕ) * (numDerangements (2-1) : ℤ)) ≡ 1 [ZMOD 2]) h)
      by_cases h3 : p=3
      · subst p
        have hsmall := mt (hp.pow_dvd_iff_le_factorization hm0 (k := 3)).mpr h27
        have hbig := (hp.pow_dvd_iff_le_factorization hc0).mp (cube_dvd_cofactor hn hk ha hp (by decide) hd eqn)
        omega
      have h4 : 4 ≤ p := by have := hp.two_le; omega
      let e := (x+1).factorization p
      have pdiv : p^e ∣ x+1 := (hp.pow_dvd_iff_le_factorization hm0).mpr le_rfl
      have hb := calc
        (2 : ℕ)^(2*e) = 4^e := by rw [pow_mul]; rfl
        _ ≤ p^e := pow_le_pow_left' h4 _
        _ ≤ x+1 := Nat.le_of_dvd (by omega) pdiv
      have hgap : 2*e < k := by
        by_contra! hh
        have hrev := pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) hh
        omega
      have hpos := hp.factorization_pos_of_dvd ha0 (hp.dvd_of_dvd_pow (he ▸ dvd_mul_of_dvd_left hd c))
      have hbig := Nat.le_mul_of_pos_right k hpos
      have hf := congrArg (fun t : ℕ => t.factorization p) he
      change ((x+1)*c).factorization p = (a^k).factorization p at hf
      rw [Nat.factorization_mul hm0 hc0,Finsupp.add_apply,Nat.factorization_pow,
        Finsupp.smul_apply,smul_eq_mul] at hf
      change e ≤ c.factorization p
      change e+c.factorization p = k*a.factorization p at hf
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Convert the signed residue at m−1 to the defining factorial sum of
OEIS A057245. This holds for composite moduli too. -/
theorem residue_to_factorial_sum {m : ℕ} (hm : 0 < m)
    (hr : (-1 : ℤ)^(m-1) * (numDerangements (m-1) : ℤ) ≡ 1 [ZMOD (m : ℤ)]) :
    m ∣ ∑ j ∈ Finset.range m, (j+1).factorial := by
  have expand (a t : ℕ) :
      (∑ j ∈ Finset.range (t+1), a.ascFactorial j) =
      1+a*(∑ j ∈ Finset.range t, (a+1).ascFactorial j) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.ascFactorial_succ, Nat.succ_ascFactorial, Nat.ascFactorial_zero]
    rw [add_comm]
  have law (n a : ℕ) (ha : (a : ℤ) ≡ -(n : ℤ) [ZMOD (m : ℤ)]) :
      ((∑ j ∈ Finset.range (n+1), a.ascFactorial j : ℕ) : ℤ) ≡
        (-1 : ℤ)^n * (numDerangements n : ℤ) [ZMOD (m : ℤ)] := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      have ha' : ((a+1 : ℕ) : ℤ) ≡ -(n : ℤ) [ZMOD (m : ℤ)] := by
        convert! ha.add (Int.ModEq.refl 1) using 1; push_cast; ring
      rw [expand, A000166.signedDerangements_succ]
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul]
      convert! (Int.ModEq.refl 1).add (ha.mul (ih (a+1) ha')) using 1; push_cast; ring
  have start : ((1 : ℕ) : ℤ) ≡ -((m-1 : ℕ) : ℤ) [ZMOD (m : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    convert! (dvd_neg.mpr (dvd_refl (m : ℤ))) using 1; push_cast; ring
  have h := (law (m-1) 1 start).trans hr
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.one_ascFactorial, Nat.factorial_zero, Nat.cast_add,Nat.cast_one] at h
  have hd : m ∣ ∑ j ∈ Finset.range (m-1), (j+1).factorial := by
    exact_mod_cast Int.modEq_zero_iff_dvd.mp (show
      ((∑ j ∈ Finset.range (m-1), (j+1).factorial : ℕ) : ℤ) ≡ 0 [ZMOD (m : ℤ)] by
        simpa using h.sub (Int.ModEq.refl 1))
  have he : m-1+1 = m := by omega
  conv_rhs => rw [← he, Finset.sum_range_succ]
  rw [he]
  exact dvd_add hd (Nat.dvd_factorial hm le_rfl)

/-- Every large-exponent counterexample yields a new term of A057245:
n−1 divides 1!+2!+⋯+(n−1)!. -/
theorem factorial_index_necessary {x a k : ℕ} (hn : 10000 < x+2) (hk : x+2 < 2^k)
    (ha : 1 < a) (eqn : numDerangements (x+2) = a^k) :
    x+1 ∣ ∑ j ∈ Finset.range (x+1), (j+1).factorial := by
  apply residue_to_factorial_sum (by omega)
  exact lifted_residue (by omega) (dvd_refl _) (index_dvd_cofactor hn hk ha eqn)

theorem left_succ (n : ℕ) : ((∑ j ∈ Finset.range (n+1), j.factorial : ℕ) : ℤ) = ((∑ j ∈ Finset.range n, j.factorial : ℕ) : ℤ) + n.factorial := by
  simp [Finset.sum_range_succ]

/-- Wilson's theorem lifts to each term in the second block of factorials. -/
theorem factorial_block {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ((p+j).factorial : ℤ) ≡ -(p : ℤ) * j.factorial [ZMOD (p : ℤ)^2] := by
  induction j with
  | zero =>
    haveI : Fact p.Prime := ⟨hp⟩
    have hw : ((p-1).factorial : ℤ) ≡ -1 [ZMOD (p : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
      simpa using ZMod.wilsons_lemma p
    have he : p.factorial = p*(p-1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hp.one_le, Nat.factorial_succ]
      rw [Nat.sub_add_cancel hp.one_le]
    simpa [he, pow_two] using (hw.mul_left' (c := (p:ℤ)))
  | succ j ih =>
    have trim : ((p:ℤ)+j+1) * (-(p:ℤ)*j.factorial) ≡
        -(p:ℤ)*(((j:ℤ)+1)*j.factorial) [ZMOD (p:ℤ)^2] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨j.factorial, by ring⟩
    rw [show p+(j+1)=(p+j)+1 by omega, Nat.factorial_succ (p+j), Nat.factorial_succ j]
    push_cast
    exact (ih.mul_left ((p:ℤ)+j+1)).trans trim

theorem left_square {p : ℕ} (hp : p.Prime) :
    ((∑ j ∈ Finset.range (p^2), j.factorial : ℕ) : ℤ) ≡ (1-(p:ℤ))*((∑ j ∈ Finset.range p, j.factorial : ℕ) : ℤ) [ZMOD (p:ℤ)^2] := by
  have block (t : ℕ) : ((∑ j ∈ Finset.range (p+t), j.factorial : ℕ) : ℤ) ≡ ((∑ j ∈ Finset.range p, j.factorial : ℕ) : ℤ)-(p:ℤ)*((∑ j ∈ Finset.range t, j.factorial : ℕ) : ℤ) [ZMOD (p:ℤ)^2] := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show p+(t+1)=(p+t)+1 by omega, left_succ, left_succ t]
      convert! ih.add (factorial_block hp t) using 1 <;> ring
  have hd := Nat.dvd_factorial hp.pos le_rfl
  have hs : p^2 ∣ (p+p).factorial := by
    rw [pow_two]
    exact (mul_dvd_mul hd hd).trans (Nat.factorial_mul_factorial_dvd_factorial_add p p)
  have tail (t : ℕ) (ht : p+p ≤ t) : ((∑ j ∈ Finset.range t, j.factorial : ℕ) : ℤ) ≡ ((∑ j ∈ Finset.range (p+p), j.factorial : ℕ) : ℤ) [ZMOD (p:ℤ)^2] := by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      have hz : ((t.factorial : ℕ) : ℤ) ≡ 0 [ZMOD (p:ℤ)^2] := by
        apply Int.modEq_zero_iff_dvd.mpr
        exact_mod_cast hs.trans (Nat.factorial_dvd_factorial ht)
      simpa only [left_succ, add_zero] using ih.add hz
  have h2 := hp.two_le
  convert! (tail (p^2) (by nlinarith [Nat.mul_le_mul_left p h2])).trans (block p) using 1 <;> ring

/-- Testing !p² at residue one needs just the first p factorials. -/
theorem square_residue_iff {p : ℕ} (hp : p.Prime) :
    ((∑ j ∈ Finset.range (p^2), j.factorial : ℕ) : ℤ) ≡ 1 [ZMOD (p:ℤ)^2] ↔ ((∑ j ∈ Finset.range p, j.factorial : ℕ) : ℤ) ≡ 1+(p:ℤ) [ZMOD (p:ℤ)^2] := by
  have inv : (1+(p:ℤ))*(1-(p:ℤ)) ≡ 1 [ZMOD (p:ℤ)^2] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨1, by ring⟩
  constructor
  · intro h
    have hpL := ((left_square hp).symm.trans h).mul_left (1+(p:ℤ))
    rw [← mul_assoc, mul_one] at hpL
    simpa using (inv.mul_right (((∑ j ∈ Finset.range p, j.factorial : ℕ) : ℤ))).symm.trans hpL
  · intro h
    exact (left_square hp).trans ((h.mul_left (1-(p:ℤ))).trans (by simpa only [mul_comm] using inv))

/-- Every divisor of n−1 of a hypothetical large power has left factorial
residue one, including composite divisors. -/
theorem divisor_left_one {x a k d : ℕ} (hn : 10000 < x+2) (ha : 1 < a) (hk : x+2 < 2^k)
    (eqn : numDerangements (x+2) = a^k) (hd : d ∣ x+1) : ((∑ j ∈ Finset.range d, j.factorial : ℕ) : ℤ) ≡ 1 [ZMOD (d:ℤ)] := by
  have hpos := Nat.pos_of_dvd_of_pos hd (by omega : 0 < x+1)
  have hres := lifted_residue hpos hd (hd.trans (index_dvd_cofactor hn hk ha eqn))
  have hz := residue_to_factorial_sum hpos hres
  have hsum : (∑ j ∈ Finset.range d, j.factorial) + d.factorial =
      (∑ j ∈ Finset.range d, (j+1).factorial) + 1 := by
    calc
      _ = ∑ j ∈ Finset.range (d+1), j.factorial := (Finset.sum_range_succ _ d).symm
      _ = _ := by rw [Finset.sum_range_succ']; simp
  have hnat : (∑ j ∈ Finset.range d, j.factorial) ≡ 1 [MOD d] := by
    apply Nat.ModEq.add_right_cancel (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_factorial hpos le_rfl))
    rw [hsum]
    simpa using (Nat.modEq_zero_iff_dvd.mpr hz).add_right 1
  simpa only [Nat.cast_one] using Int.natCast_modEq_iff.mpr hnat

/-- A repeated prime of n−1 must satisfy a condition involving only p terms. -/
theorem repeated_prime_test {x a k p : ℕ} (hn : 10000 < x+2) (ha : 1 < a) (hk : x+2 < 2^k)
    (eqn : numDerangements (x+2) = a^k) (hp : p.Prime) (hd : p^2 ∣ x+1) :
    ((∑ j ∈ Finset.range p, j.factorial : ℕ) : ℤ) ≡ 1+(p:ℤ) [ZMOD (p:ℤ)^2] := by
  apply (square_residue_iff hp).mp
  simpa only [Nat.cast_pow] using divisor_left_one hn ha hk eqn hd

/-- A finite test for the signed derangement cofactor. The supplied recurrences
are its truncated falling-factorial expansion and its divided difference. -/
theorem isolate_index_root (truncSum : ℕ → ℤ → ℤ) (delta : ℕ → ℤ → ℤ → ℤ)
    (f0 : ∀ z, truncSum 0 z = 0)
    (fs : ∀ j z, truncSum (j+1) z = 1-z*truncSum j (z-1))
    (d0 : ∀ u v, delta 0 u v = 0)
    (ds : ∀ j u v, delta (j+1) u v = -truncSum j (v-1)-u*delta j (u-1) (v-1))
    {x p e l : ℕ} {r b : ℤ} (hl : l ≤ x) (hfac : p^e ∣ l.factorial)
    (hc : p^e ∣ numDerangements x + numDerangements (x+1))
    (hx : (x:ℤ) ≡ r [ZMOD (p:ℤ)])
    (hr : (r+2)*truncSum l r-1 ≡ 0 [ZMOD (p:ℤ)^e])
    (hu : b * (truncSum l r + (r+2)*delta l r r) ≡ 1 [ZMOD (p:ℤ)]) :
    (x:ℤ) ≡ r [ZMOD (p:ℤ)^e] := by
  let cofactor (j : ℕ) (z : ℤ) := (z+2)*truncSum j z-1
  let slope (j : ℕ) (u v : ℤ) := truncSum j v + (u+2)*delta j u v
  have prefix_sub (l : ℕ) (u v : ℤ) :
      truncSum l u - truncSum l v = (u-v) * delta l u v := by
    induction l generalizing u v with
    | zero => simp [f0, d0]
    | succ l ih =>
      simp only [fs, ds]
      have h := ih (u-1) (v-1)
      linear_combination -u * h

  have cofactor_sub (l : ℕ) (u v : ℤ) :
      cofactor l u - cofactor l v = (u-v) * slope l u v := by
    dsimp only [cofactor, slope]
    linear_combination (u+2) * prefix_sub l u v

  have delta_congr_left (l : ℕ) (v : ℤ) {u w p : ℤ} (h : u ≡ w [ZMOD p]) :
      delta l u v ≡ delta l w v [ZMOD p] := by
    induction l generalizing v u w with
    | zero => simp only [d0, Int.ModEq.refl]
    | succ l ih =>
      simp only [ds]
      exact (Int.ModEq.refl _).sub (h.mul (ih (v-1) (h.sub_right 1)))

  have root_unique {p r x b : ℤ} {e l : ℕ} (hx : x ≡ r [ZMOD p])
      (hz : cofactor l x ≡ 0 [ZMOD p^e]) (hr : cofactor l r ≡ 0 [ZMOD p^e])
      (hu : b * slope l r r ≡ 1 [ZMOD p]) : x ≡ r [ZMOD p^e] := by
    have hs : slope l x r ≡ slope l r r [ZMOD p] :=
      (Int.ModEq.refl _).add ((hx.add_right 2).mul (delta_congr_left l r hx))
    obtain ⟨z, he⟩ := Int.modEq_iff_dvd.mp ((hs.mul_left b).trans hu)
    have cop : IsCoprime p (slope l x r) := ⟨z,b,by linear_combination -he⟩
    have hd := Int.modEq_iff_dvd.mp (hr.trans hz.symm)
    rw [cofactor_sub] at hd
    exact (Int.modEq_iff_dvd.mpr (cop.pow_left.dvd_of_dvd_mul_right hd)).symm

  have prefix_tail (t : ℕ → ℤ) (rec : ∀ j : ℕ, t (j+1) = 1-((j:ℤ)+1)*t j)
      (l n : ℕ) (hl : l ≤ n) :
      t n = truncSum l n + (-1:ℤ)^l * (n.descFactorial l : ℤ) * t (n-l) := by
    induction l generalizing n with
    | zero => simp [f0]
    | succ l ih =>
      obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
      rw [rec j, fs, Nat.succ_descFactorial_succ, Nat.succ_sub_succ, pow_succ]
      push_cast
      rw [show (j:ℤ)+1-1=j by ring, ih j (by omega)]
      ring

  have prefix_mod (t : ℕ → ℤ) (rec : ∀ j : ℕ, t (j+1) = 1-((j:ℤ)+1)*t j)
      {l n d : ℕ} (hl : l ≤ n) (hd : d ∣ l.factorial) :
      t n ≡ truncSum l n [ZMOD (d:ℤ)] := by
    have hnat := hd.trans (Nat.factorial_dvd_descFactorial n l)
    have hcast : (d:ℤ) ∣ (n.descFactorial l : ℤ) := by exact_mod_cast hnat
    have hm := (Int.modEq_zero_iff_dvd.mpr hcast).mul_left ((-1:ℤ)^l)
    have hh := (Int.ModEq.refl (truncSum l n)).add (hm.mul_right (t (n-l)))
    rw [prefix_tail t rec l n hl]
    simpa only [mul_zero, zero_mul, add_zero] using hh

  have cofactor_zero {x p e l : ℕ} (hl : l ≤ x) (hfac : p^e ∣ l.factorial)
      (hc : p^e ∣ numDerangements x + numDerangements (x+1)) :
      cofactor l (x:ℤ) ≡ 0 [ZMOD (p:ℤ)^e] := by
    let t : ℕ → ℤ := fun n => (-1:ℤ)^n * (numDerangements n:ℤ)
    have hrec (j : ℕ) : t (j+1) = 1-((j:ℤ)+1)*t j := by
      simpa only [t,Nat.cast_add,Nat.cast_one] using A000166.signedDerangements_succ j
    have ht := prefix_mod t hrec hl hfac
    have iden : ((x:ℤ)+2)*t x-1 =
        (-1:ℤ)^x * ((numDerangements x:ℤ) + numDerangements (x+1)) := by
      have h := hrec x
      simp only [t,pow_succ] at h ⊢
      linear_combination h
    have hd : ((p^e:ℕ):ℤ) ∣ (numDerangements x:ℤ) + numDerangements (x+1) := by
      exact_mod_cast hc
    have hzero := (Int.modEq_zero_iff_dvd.mpr hd).mul_left ((-1:ℤ)^x)
    rw [← iden, mul_zero] at hzero
    simpa only [cofactor, Nat.cast_pow] using
      ((ht.symm.mul_left ((x:ℤ)+2)).sub_right 1).trans hzero
  exact root_unique hx (cofactor_zero hl hfac hc) hr hu

theorem small_prime_power {p x a k b e : ℕ} (hp : p.Prime) (ha : 1<a) (hm : p ∣ x+1)
    (hsmall : ¬ p^(b+1) ∣ x+1) (hek : e+b ≤ k) (heq : numDerangements (x+2) = a^k) :
    p^e ∣ numDerangements x + numDerangements (x+1) := by
  let c := numDerangements x + numDerangements (x+1)
  have he : (x+1)*c = a^k := (numDerangements_add_two x).symm.trans heq
  have hc : c ≠ 0 := by
    intro h
    have hz : a^k=0 := by rw [← he,h,mul_zero]
    exact pow_ne_zero k (by omega : a≠0) hz
  have hpdiv := hp.dvd_of_dvd_pow (he ▸ dvd_mul_of_dvd_left hm c)
  have hmul := Nat.le_mul_of_pos_right k (hp.factorization_pos_of_dvd (by omega : a≠0) hpdiv)
  have hb : (x+1).factorization p ≤ b := by
    by_contra! h
    exact hsmall ((hp.pow_dvd_iff_le_factorization (by omega)).mpr h)
  have hh := congrArg (fun i : ℕ => i.factorization p) he
  change ((x+1)*c).factorization p = (a^k).factorization p at hh
  rw [Nat.factorization_mul (by omega) hc, Finsupp.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] at hh
  exact (hp.pow_dvd_iff_le_factorization hc).mpr (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem index_classes {x a k : ℕ} (hn : 10000 < x+2) (hk : x+2 < 2^k) (ha : 1<a)
    (heq : numDerangements (x+2) = a^k) :
    (3 ∣ x+1 → x+2 ≡ 113689 [MOD 531441]) ∧
    (11 ∣ x+1 → x+2 ≡ 18706698260999 [MOD 34522712143931]) := by
  let f : ℕ → ℤ → ℤ := Nat.rec (fun _ => 0)
    (fun _ prev z => 1-z*prev (z-1))
  let d : ℕ → ℤ → ℤ → ℤ := Nat.rec (fun _ _ => 0)
    (fun j prev u v => -f j (v-1)-u*prev (u-1) (v-1))
  have iso := @isolate_index_root f d (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hk14 : 14 ≤ k := by
    by_contra! h
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 13 by omega)
    norm_num at hl
    omega
  obtain ⟨h27,h121⟩ := exclude_small_powers
    (fun p hp hp3 hd => cube_dvd_cofactor hn hk ha hp hp3 hd heq)
  constructor
  · intro hm
    have h := small_prime_power (p:=3) (b:=2) (e:=12) (by decide) ha hm h27 (by omega) heq
    have hd : (3:ℤ) ∣ (x:ℤ)+1 := by exact_mod_cast hm
    have hroot := iso (x:=x) (p:=3) (e:=12) (l:=27) (r:=113687) (b:=1)
      (by omega) (by decide +kernel) h (by apply Int.modEq_iff_dvd.mpr; omega)
      (by dsimp only [f]; decide +kernel) (by dsimp only [f,d]; decide +kernel)
    apply Int.natCast_modEq_iff.mp
    simpa using hroot.add_right 2
  · intro hm
    have h := small_prime_power (p:=11) (b:=1) (e:=13) (by decide) ha hm h121 (by omega) heq
    have hd : (11:ℤ) ∣ (x:ℤ)+1 := by exact_mod_cast hm
    have hroot := iso (x:=x) (p:=11) (e:=13) (l:=132) (r:=18706698260997) (b:=7)
      (by omega) (by decide +kernel) h (by apply Int.modEq_iff_dvd.mpr; omega)
      (by dsimp only [f]; decide +kernel) (by dsimp only [f,d]; decide +kernel)
    apply Int.natCast_modEq_iff.mp
    simpa using hroot.add_right 2

/-- With no repeated prime above 131072 the radical s of the index minus one
has index d equal to 1 or 3. Cancel s from the power equation. -/
def H1 : Prop := ∀ (x k s d b : ℕ), 10000 < x+2 → Even (x+2) → k.Prime → Odd k →
    x+2 < 2^k → 0 < b → x+1 = d*s → (d = 1 ∨ (d = 3 ∧ 3 ∣ s)) → Squarefree s →
    (∃ p : ℕ, p.Prime ∧ p ∣ s ∧ 131072 < p) →
    (x+1 ∣ ∑ j ∈ Finset.range (x+1), (j+1).factorial) →
    (3 ∣ x+1 → x+2 ≡ 113689 [MOD 531441]) →
    (11 ∣ x+1 → x+2 ≡ 18706698260999 [MOD 34522712143931]) →
    (∀ q : ℕ, q.Prime → q ∣ s →
      ((-1 : ℤ)^(q-1) * (numDerangements (q-1) : ℤ) ≡ 1 [ZMOD (q : ℤ)]) ∧
      q^3 ∣ numDerangements x + numDerangements (x+1)) →
    d * (numDerangements x + numDerangements (x+1)) ≠ s^(k-1)*b^k

/-- For a repeated prime p, sum the first p factorials modulo p².
Cancel p² from the power equation on the surviving index classes. -/
def H2 : Prop := ∀ (x k p v b : ℕ), 10000 < x+2 → Even (x+2) → k.Prime → Odd k →
    x+2 < 2^k → 0 < b → p.Prime → 131072 < p → x+1 = p^2*v →
    (¬ 27 ∣ x+1) → (¬ 121 ∣ x+1) →
    (((∑ j ∈ Finset.range p, j.factorial : ℕ) : ℤ) ≡ 1 + (p : ℤ) [ZMOD (p : ℤ)^2]) →
    (x+1 ∣ ∑ j ∈ Finset.range (x+1), (j+1).factorial) →
    (3 ∣ x+1 → x+2 ≡ 113689 [MOD 531441]) →
    (11 ∣ x+1 → x+2 ≡ 18706698260999 [MOD 34522712143931]) →
    (∀ q : ℕ, q.Prime → q ∣ x+1 →
      ((-1 : ℤ)^(q-1) * (numDerangements (q-1) : ℤ) ≡ 1 [ZMOD (q : ℤ)]) ∧
      q^3 ∣ numDerangements x + numDerangements (x+1)) →
    v * (numDerangements x + numDerangements (x+1)) ≠ p^(k-2)*b^k

theorem squarefree_shape {m : ℕ} (h27 : ¬ 27 ∣ m)
    (only : ∀ p : ℕ, p.Prime → p^2 ∣ m → p = 3) :
    ∃ d s : ℕ, m = d*s ∧ (d = 1 ∨ (d = 3 ∧ 3 ∣ s)) ∧ Squarefree s := by
  by_cases h9 : 9 ∣ m
  · obtain ⟨j, hj⟩ := h9
    refine ⟨3, 3*j, by omega, Or.inr ⟨rfl, dvd_mul_right 3 j⟩, ?_⟩
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hsq
    have hd : p^2 ∣ m := dvd_trans (by simpa [pow_two] using hsq : p^2 ∣ 3*j)
      (show 3*j ∣ m from ⟨3, by omega⟩)
    have he := only p hp hd
    subst p
    obtain ⟨w, hw⟩ := hsq
    exact h27 ⟨w, by omega⟩
  · refine ⟨1, m, by simp, Or.inl rfl, Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
    intro p hp hsq
    have := only p hp (by simpa [pow_two] using hsq)
    subst p
    exact h9 hsq

theorem main : H1 → H2 → OMA.R_oeis_a000166_R3.H4 := by
  intro hfree hlift n a k hn heven hprime hodd hk ha hex heq
  obtain ⟨x, rfl⟩ : ∃ x : ℕ, n = x+2 := ⟨n-2, by omega⟩
  rw [show x+2-1 = x+1 by omega] at hex
  let c := numDerangements x + numDerangements (x+1)
  have eqn : (x+1)*c = a^k := (numDerangements_add_two x).symm.trans heq
  have cube (p : ℕ) := fun (hpp : p.Prime) (h3 : 3 ≤ p) (hd : p ∣ x+1) =>
    cube_dvd_cofactor hn hk ha hpp h3 hd heq
  obtain ⟨h27,h121⟩ := exclude_small_powers cube
  obtain ⟨hidx3,hidx11⟩ := index_classes hn hk ha heq
  have tests (p : ℕ) (hpp : p.Prime) (hd : p ∣ x+1) :
      ((-1 : ℤ)^(p-1) * (numDerangements (p-1) : ℤ) ≡ 1 [ZMOD (p : ℤ)]) ∧ p^3 ∣ c := by
    have test := hex p hpp hd
    refine ⟨test, cube p hpp ?_ hd⟩
    by_contra! small
    have := small_residue_primes hpp (by omega) test
    omega
  by_cases repeated : ∃ p : ℕ, p.Prime ∧ 131072 < p ∧ p^2 ∣ x+1
  · obtain ⟨p,hpp,h97,hd⟩ := repeated
    obtain ⟨v,hv⟩ := hd
    have hd : p^2 ∣ x+1 := ⟨v,hv⟩
    have hpd : p ∣ x+1 := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd
    have lift := repeated_prime_test hn ha hk heq hpp hd
    obtain ⟨b,hb⟩ := hpp.dvd_of_dvd_pow (eqn ▸ dvd_mul_of_dvd_left hpd c)
    have hbpos : 0 < b := by
      by_contra! h
      obtain rfl : b = 0 := by omega
      simp at hb
      omega
    apply hlift x k p v b hn heven hprime hodd hk hbpos hpp h97 hv h27 h121 lift (factorial_index_necessary hn hk ha heq) hidx3 hidx11 tests
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hpp.pos 2)
    calc
      p^2*(v*c) = (x+1)*c := by rw [hv, mul_assoc]
      _ = (p*b)^k := eqn.trans (congrArg (· ^ k) hb)
      _ = p^2*(p^(k-2)*b^k) := by
        have h2 := hprime.two_le
        rw [mul_pow, ← mul_assoc, ← pow_add, show 2+(k-2) = k by omega]
  · have only (p : ℕ) (hpp : p.Prime) (hd : p^2 ∣ x+1) : p = 3 := by
      have hle : p ≤ 131072 := by by_contra! h; exact repeated ⟨p,hpp,h,hd⟩
      have dp := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd
      rcases small_residue_primes hpp hle (hex p hpp dp) with h|h
      · exact h
      · subst p; exact False.elim (h121 hd)
    obtain ⟨d,s,hm,shape,hs⟩ := squarefree_shape h27 only
    have sd : s ∣ x+1 := ⟨d, hm.trans (Nat.mul_comm _ _)⟩
    have large : ∃ p : ℕ, p.Prime ∧ p ∣ s ∧ 131072 < p := by
      by_contra h
      have sub : s.primeFactors ⊆ (33 : ℕ).primeFactors := by
        intro p hmemp
        obtain ⟨hpp,hds,_⟩ := Nat.mem_primeFactors.mp hmemp
        have hle : p ≤ 131072 := by by_contra! h97; exact h ⟨p,hpp,hds,h97⟩
        rcases small_residue_primes hpp hle (hex p hpp (dvd_trans hds sd)) with h3|h11
        · subst p; exact Nat.mem_primeFactors.mpr ⟨hpp, by decide, by decide⟩
        · subst p; exact Nat.mem_primeFactors.mpr ⟨hpp, by decide, by decide⟩
      have hdiv := (Nat.prod_primeFactors_dvd_iff (n := s) (k := 33) (by decide)).mpr sub
      rw [Nat.prod_primeFactors_of_squarefree hs] at hdiv
      have hs33 := Nat.le_of_dvd (by decide : 0 < 33) hdiv
      rcases shape with rfl|⟨rfl,_⟩ <;> omega
    obtain ⟨b,hb⟩ := (hs.dvd_pow_iff_dvd hprime.ne_zero).mp
      (eqn ▸ dvd_mul_of_dvd_left sd c)
    have hbpos : 0 < b := by
      by_contra! h
      obtain rfl : b = 0 := by omega
      simp at hb
      omega
    apply hfree x k s d b hn heven hprime hodd hk hbpos hm shape hs large (factorial_index_necessary hn hk ha heq) hidx3 hidx11
      (fun q hp hd => tests q hp (dvd_trans hd sd))
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hs.ne_zero)
    calc
      s*(d*c) = (x+1)*c := by rw [hm]; ring
      _ = (s*b)^k := eqn.trans (congrArg (· ^ k) hb)
      _ = s*(s^(k-1)*b^k) := by
        have hpos := hprime.pos
        rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]

end OMA.R_oeis_a000166_R3_H4_R1
