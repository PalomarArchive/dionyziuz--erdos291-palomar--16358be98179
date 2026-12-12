module

public import Mathlib

public section

/-!
# Self-Contained Solution for Erdős Problem #291 Partial Results

Proves all fourteen public theorems under `namespace Erdos291` with zero
`sorry`, zero `native_decide`, zero warnings, and only Lean's three standard axioms
(`[propext, Quot.sound, Classical.choice]`). All internal proof machinery is marked `private`.
-/

namespace Erdos291

private lemma c1_prime_pow_dvd_lcm {a b p e : ℕ} (hp : p.Prime) :
    p ^ e ∣ Nat.lcm a b → p ^ e ∣ a ∨ p ^ e ∣ b := by
  intro h
  by_cases ha : a = 0
  · left; simp [ha]
  · by_cases hb : b = 0
    · right; simp [hb]
    · have hlcm : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
      rw [hp.pow_dvd_iff_le_factorization hlcm, Nat.factorization_lcm ha hb,
          Finsupp.sup_apply, le_sup_iff,
          ← hp.pow_dvd_iff_le_factorization ha,
          ← hp.pow_dvd_iff_le_factorization hb] at h
      exact h

private lemma c1_prime_pow_dvd_finset_lcm {s : Finset ℕ} {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e ∣ s.lcm (fun x => x) → ∃ k ∈ s, p ^ e ∣ k := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Nat.dvd_one]
    intro h
    have hgt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
    omega
  | insert a s _ ih =>
    rw [Finset.lcm_insert]
    intro h
    rcases c1_prime_pow_dvd_lcm hp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · rcases ih hps with ⟨k, hk, hpk⟩
      exact ⟨k, Finset.mem_insert_of_mem hk, hpk⟩

private lemma c2_prime_pow_dvd_harmL_iff {n p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e ∣ (Finset.Icc 1 n).lcm (fun x => x) ↔ p ^ e ≤ n := by
  constructor
  · intro h
    obtain ⟨k, hk, hdk⟩ := c1_prime_pow_dvd_finset_lcm hp he h
    rw [Finset.mem_Icc] at hk
    exact le_trans (Nat.le_of_dvd (by omega) hdk) hk.2
  · intro h
    have h1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h1, h⟩)

private lemma c2_harmL_dvd_harmL_of_le {m n : ℕ} (hmn : m ≤ n) :
    (Finset.Icc 1 m).lcm (fun x => x) ∣ (Finset.Icc 1 n).lcm (fun x => x) := by
  refine Finset.lcm_dvd fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk.1, le_trans hk.2 hmn⟩)

private lemma c2_prime_dvd_harmA_iff_leading_digit {n p : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k ↔
    p ∣ ∑ k ∈ Finset.Icc 1 (n / p ^ Nat.log p n),
          (Finset.Icc 1 (n / p ^ Nat.log p n)).lcm (fun x => x) / k := by
  set e := Nat.log p n
  set m := n / p ^ e
  by_cases he : e = 0
  · simp [m, he]
  · have he1 : 1 ≤ e := Nat.pos_of_ne_zero he
    set L := (Finset.Icc 1 n).lcm (fun x => x)
    set Lm := (Finset.Icc 1 m).lcm (fun x => x)
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    have hpe_le : p ^ e ≤ n := Nat.pow_log_le_self p (by omega)
    have hlt_pe1 : n < p ^ (e + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
    have hm_pos : 1 ≤ m := Nat.div_pos hpe_le hpe_pos
    have hm_lt_p : m < p := by
      rw [Nat.div_lt_iff_lt_mul hpe_pos]
      simpa [pow_succ'] using hlt_pe1
    have hndvd_Lm : ¬ p ∣ Lm := by
      intro h
      have := (c2_prime_pow_dvd_harmL_iff hp (e := 1) le_rfl).mp (by simpa using h)
      simp at this
      omega
    have hndvd_L : ¬ p ^ (e + 1) ∣ L := by
      intro h
      have := (c2_prime_pow_dvd_harmL_iff hp (e := e + 1) (by omega)).mp h
      omega
    have hpe_dvd_L : p ^ e ∣ L :=
      (c2_prime_pow_dvd_harmL_iff hp he1).mpr hpe_le
    have hLm_dvd_L : Lm ∣ L :=
      c2_harmL_dvd_harmL_of_le (Nat.div_le_self n (p ^ e))
    have hcop : Nat.Coprime (p ^ e) Lm :=
      (hp.coprime_iff_not_dvd.mpr hndvd_Lm).pow_left e
    have hprod_dvd : p ^ e * Lm ∣ L :=
      hcop.mul_dvd_of_dvd_of_dvd hpe_dvd_L hLm_dvd_L
    obtain ⟨M, hL_eq⟩ := hprod_dvd
    have hndvd_M : ¬ p ∣ M := by
      intro hM
      apply hndvd_L
      obtain ⟨r, rfl⟩ := hM
      exact ⟨Lm * r, by rw [hL_eq]; ring⟩
    have hsplit : ∑ k ∈ Finset.Icc 1 n, L / k =
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k => p ^ e ∣ k), L / k) +
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ p ^ e ∣ k), L / k) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => p ^ e ∣ k) _).symm
    have hdvd_not : p ∣ ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ p ^ e ∣ k), L / k := by
      refine Finset.dvd_sum fun k hk => ?_
      rw [Finset.mem_filter] at hk
      have hkd : k ∣ L := Finset.dvd_lcm hk.1
      by_contra hnp
      have hcopk : Nat.Coprime (p ^ e) (L / k) :=
        (hp.coprime_iff_not_dvd.mpr hnp).pow_left e
      have hpe_mul : p ^ e ∣ L / k * k := by
        rw [Nat.div_mul_cancel hkd]
        exact hpe_dvd_L
      exact hk.2 (hcopk.dvd_of_dvd_mul_left hpe_mul)
    have hsum_yes : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => p ^ e ∣ k), L / k =
        (∑ j ∈ Finset.Icc 1 m, Lm / j) * M := by
      rw [Finset.sum_mul]
      symm
      refine Finset.sum_bij (fun j _ => p ^ e * j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, ?_⟩, dvd_mul_right (p ^ e) j⟩
        · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
        · exact le_trans (Nat.mul_le_mul_left (p ^ e) hj.2) (Nat.mul_div_le n (p ^ e))
      · intro j₁ _ j₂ _ h
        exact mul_left_cancel₀ (by omega) h
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        obtain ⟨j, rfl⟩ := hk.2
        refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · by_contra hj0
          have : j = 0 := by omega
          subst this; simp at hk
        · exact (Nat.le_div_iff_mul_le hpe_pos).mpr (by simpa [mul_comm] using hk.1.2)
      · intro j hj
        have hjd : j ∣ Lm := Finset.dvd_lcm hj
        rw [hL_eq, mul_assoc, Nat.mul_div_mul_left _ _ hpe_pos, Nat.div_mul_right_comm hjd]
    rw [hsplit, hsum_yes, Nat.dvd_add_left hdvd_not, hp.dvd_mul]
    exact ⟨fun h => h.resolve_right hndvd_M, Or.inl⟩

private lemma c2_harmL_pos (n : ℕ) : 0 < (Finset.Icc 1 n).lcm (fun x => x) := by
  refine Nat.pos_of_ne_zero ?_
  intro h
  rw [Finset.lcm_eq_zero_iff] at h
  rcases h with ⟨k, hk, hk0⟩
  rw [Finset.mem_Icc] at hk
  omega

private lemma c2_not_two_dvd_harmA {n : ℕ} (hn : 1 ≤ n) :
    ¬ (2 ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) := by
  rw [c2_prime_dvd_harmA_iff_leading_digit Nat.prime_two hn]
  have hpe_pos : 0 < 2 ^ Nat.log 2 n := pow_pos (by decide) _
  have hpe_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hdiv1 : n / 2 ^ Nat.log 2 n = 1 := by
    have h1 : 1 ≤ n / 2 ^ Nat.log 2 n := Nat.div_pos hpe_le hpe_pos
    have h2 : n / 2 ^ Nat.log 2 n < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpe_pos]
      simpa [pow_succ'] using hlt
    omega
  rw [hdiv1]
  decide

private lemma c2_not_prime_dvd_harmA_of_leading_one {n p : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hlead : n / p ^ Nat.log p n = 1) :
    ¬ (p ∣ ∑ k ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / k) := by
  rw [c2_prime_dvd_harmA_iff_leading_digit hp hn, hlead]
  have hsum : ∑ k ∈ Finset.Icc 1 1, (Finset.Icc 1 1).lcm (fun x => x) / k = 1 := by decide
  rw [hsum]
  intro hdvd
  have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hdvd
  have h2 : 2 ≤ p := hp.two_le
  omega

private lemma c3_prime_dvd_harmA_iff_zmod_sum {p d : ℕ} (hp : p.Prime) (_hd1 : 1 ≤ d) (hdp : d < p) :
    p ∣ ∑ k ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / k ↔
    (∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  set L : ℕ := (Finset.Icc 1 d).lcm (fun x => x)
  have hL_not_dvd : ¬ p ∣ L := by
    intro hdvd
    have h1 : p ^ 1 ∣ L := by simpa using hdvd
    have hle : p ^ 1 ≤ d := (c2_prime_pow_dvd_harmL_iff hp (le_refl 1)).mp h1
    simp only [pow_one] at hle
    omega
  have hL_ne : (L : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hL_not_dvd
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 d, ((L / k : ℕ) : ZMod p) = (L : ZMod p) * (k : ZMod p)⁻¹ := by
    intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    have hk_dvd : k ∣ L := Finset.dvd_lcm hk
    have hk_ne : (k : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hle : p ≤ k := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [eq_mul_inv_iff_mul_eq₀ hk_ne, ← Nat.cast_mul, Nat.div_mul_cancel hk_dvd]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_eq_zero]
  simp [hL_ne]

private lemma c4_harmL_le_sixteen_pow (d : ℕ) :
    (Finset.Icc 1 d).lcm (fun x => x) ≤ 16 ^ d := by
  by_cases hd0 : d = 0
  · subst hd0
    simp
  set s := (Finset.Icc 1 d).filter Nat.Prime
  set P := ∏ p ∈ s, p ^ Nat.log p d
  have hP_pos : 0 < P := Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.1 hp).2.pos _)
  have hL_dvd_P : (Finset.Icc 1 d).lcm (fun x => x) ∣ P := by
    refine Finset.lcm_dvd fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hkd : k ≤ d := (Finset.mem_Icc.1 hk).2
    have hk0 : k ≠ 0 := by omega
    rw [Nat.prod_primeFactors_pow_factorization hk0]
    have hsub : k.primeFactors ⊆ s := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ d := le_trans (Nat.le_of_dvd (by omega) hp_dvd) hkd
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp_prime.one_le, hp_le⟩, hp_prime⟩
    refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpow_dvd : p ^ k.factorization p ∣ k := Nat.ordProj_dvd k p
    have hpow_le : p ^ k.factorization p ≤ d := le_trans (Nat.le_of_dvd (by omega) hpow_dvd) hkd
    exact Nat.pow_dvd_pow p (Nat.le_log_of_pow_le hp_prime.one_lt hpow_le)
  have hL_le_P : (Finset.Icc 1 d).lcm (fun x => x) ≤ P := Nat.le_of_dvd hP_pos hL_dvd_P
  set s1 := s.filter (fun p => p ≤ Nat.sqrt d)
  set s2 := s.filter (fun p => ¬ p ≤ Nat.sqrt d)
  have hP_split : P = (∏ p ∈ s1, p ^ Nat.log p d) * (∏ p ∈ s2, p ^ Nat.log p d) :=
    (Finset.prod_filter_mul_prod_filter_not s (fun p => p ≤ Nat.sqrt d) _).symm
  have hs1_bound : ∏ p ∈ s1, p ^ Nat.log p d ≤ 4 ^ d := by
    have h1 : ∏ p ∈ s1, p ^ Nat.log p d ≤ ∏ _p ∈ s1, d :=
      Finset.prod_le_prod (fun p _ => Nat.pow_log_le_self p hd0)
    have hcard : s1.card ≤ Nat.sqrt d := by
      have hsub : s1 ⊆ Finset.Icc 1 (Nat.sqrt d) := by
        intro p hp
        have hp1 : p ∈ s := (Finset.mem_filter.1 hp).1
        have hp2 : p ≤ Nat.sqrt d := (Finset.mem_filter.1 hp).2
        exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hp1).1).1, hp2⟩
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    have hd_le_four_sqrt : d ≤ 4 ^ Nat.sqrt d := by
      have hsq : ∀ k : ℕ, 1 ≤ k → (k + 1) ^ 2 ≤ 4 ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = 0
          · subst hm; norm_num
          · have ih' := ih (by omega)
            have : (m + 1 + 1) ^ 2 ≤ 4 * (m + 1) ^ 2 := by nlinarith
            calc (m + 1 + 1) ^ 2 ≤ 4 * (m + 1) ^ 2 := this
            _ ≤ 4 * 4 ^ m := Nat.mul_le_mul_left 4 ih'
            _ = 4 ^ (m + 1) := by ring
      have hsqrt_pos : 1 ≤ Nat.sqrt d := Nat.sqrt_pos.2 (by omega)
      have hlt : d < (Nat.sqrt d + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt d
      exact le_trans (le_of_lt hlt) (hsq (Nat.sqrt d) hsqrt_pos)
    calc ∏ p ∈ s1, p ^ Nat.log p d
        ≤ d ^ s1.card := by simpa [Finset.prod_const] using h1
      _ ≤ d ^ Nat.sqrt d := Nat.pow_le_pow_right (by omega) hcard
      _ ≤ (4 ^ Nat.sqrt d) ^ Nat.sqrt d := Nat.pow_le_pow_left hd_le_four_sqrt _
      _ = 4 ^ (Nat.sqrt d * Nat.sqrt d) := (pow_mul 4 _ _).symm
      _ ≤ 4 ^ d := Nat.pow_le_pow_right (by norm_num) (Nat.sqrt_le d)
  have hs2_bound : ∏ p ∈ s2, p ^ Nat.log p d ≤ 4 ^ d := by
    have hlog1 : ∀ p ∈ s2, p ^ Nat.log p d = p := by
      intro p hp
      have hps : p ∈ s := (Finset.mem_filter.1 hp).1
      have hgt : Nat.sqrt d < p := Nat.lt_of_not_ge (Finset.mem_filter.1 hp).2
      have hp_prime : p.Prime := (Finset.mem_filter.1 hps).2
      have hp_le : p ≤ d := (Finset.mem_Icc.1 (Finset.mem_filter.1 hps).1).2
      have hlt2 : d < p ^ 2 := by
        have h1 : Nat.sqrt d + 1 ≤ p := hgt
        have h2 : d < (Nat.sqrt d + 1) * (Nat.sqrt d + 1) := Nat.lt_succ_sqrt d
        have h3 : (Nat.sqrt d + 1) * (Nat.sqrt d + 1) ≤ p * p := Nat.mul_le_mul h1 h1
        simpa [sq] using lt_of_lt_of_le h2 h3
      have hlog_lt : Nat.log p d < 2 := Nat.log_lt_of_lt_pow hd0 hlt2
      have hlog_ge : 1 ≤ Nat.log p d := Nat.le_log_of_pow_le hp_prime.one_lt (by simpa using hp_le)
      have hlog_eq : Nat.log p d = 1 := by omega
      simp [hlog_eq]
    rw [Finset.prod_congr rfl hlog1]
    have hsub : s2 ⊆ (Finset.range (d + 1)).filter Nat.Prime := by
      intro p hp
      have hps : p ∈ s := (Finset.mem_filter.1 hp).1
      have hp_le : p ≤ d := (Finset.mem_Icc.1 (Finset.mem_filter.1 hps).1).2
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), (Finset.mem_filter.1 hps).2⟩
    have hprod_le : ∏ p ∈ s2, p ≤ primorial d := by
      rw [primorial]
      exact Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ =>
        (Finset.mem_filter.1 hp).2.one_le)
    exact le_trans hprod_le (primorial_le_four_pow d)
  calc (Finset.Icc 1 d).lcm (fun x => x)
      ≤ P := hL_le_P
    _ = (∏ p ∈ s1, p ^ Nat.log p d) * (∏ p ∈ s2, p ^ Nat.log p d) := hP_split
    _ ≤ 4 ^ d * 4 ^ d := Nat.mul_le_mul hs1_bound hs2_bound
    _ = 16 ^ d := by rw [← mul_pow]; norm_num

private lemma c6_dyadic_hits_card_le_two (a b d p : ℕ) (hd : 1 ≤ d) :
    ((Finset.Ico a b).filter (fun j => d * p < 2 ^ (j + 1) ∧ 2 ^ j < (d + 1) * p)).card ≤ 2 := by
  set S := (Finset.Ico a b).filter (fun j => d * p < 2 ^ (j + 1) ∧ 2 ^ j < (d + 1) * p)
  by_cases hne : S.Nonempty
  · set m := S.min' hne
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have hm_dp : d * p < 2 ^ (m + 1) := (Finset.mem_filter.mp hm_mem).2.1
    have hsub : S ⊆ Finset.Ico m (m + 2) := by
      intro j hj
      have hmj : m ≤ j := Finset.min'_le S j hj
      have hj_ub : 2 ^ j < (d + 1) * p := (Finset.mem_filter.mp hj).2.2
      have hjm2 : j < m + 2 := by
        by_contra hge
        have hge' : m + 2 ≤ j := Nat.not_lt.mp hge
        have hpow : 2 ^ (m + 2) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hge'
        have h2d : (d + 1) * p ≤ 2 * (d * p) := by nlinarith
        have hpow_eq : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
        omega
      exact Finset.mem_Ico.mpr ⟨hmj, hjm2⟩
    calc S.card ≤ (Finset.Ico m (m + 2)).card := Finset.card_le_card hsub
      _ = 2 := by simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma c12_sum_Ico_two_pow_eq_sum_dyadic (f : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico (2 ^ a) (2 ^ b), f n =
      ∑ j ∈ Finset.Ico a b, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : 2 ^ a ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
    rw [← Finset.sum_Ico_consecutive f h1 h2, ih, Finset.sum_Ico_succ_top hm]

private lemma c12_markov_mul_card_le {S : Finset ℕ} {f : ℕ → ℕ} {K C D : ℕ}
    (hC : 1 ≤ C) (hsum : ∑ n ∈ S, f n ≤ C * D) :
    K * (S.filter (fun n => K * C < f n)).card ≤ D := by
  set B := S.filter (fun n => K * C < f n)
  have h1 : B.card * (K * C) ≤ ∑ n ∈ B, f n := by
    calc B.card * (K * C) = ∑ _n ∈ B, (K * C) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ n ∈ B, f n := Finset.sum_le_sum (fun n hn => le_of_lt (Finset.mem_filter.mp hn).2)
  have h2 : ∑ n ∈ B, f n ≤ ∑ n ∈ S, f n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have h3 : (K * B.card) * C ≤ D * C := by
    calc (K * B.card) * C = B.card * (K * C) := by ring
      _ ≤ ∑ n ∈ B, f n := h1
      _ ≤ ∑ n ∈ S, f n := h2
      _ ≤ C * D := hsum
      _ = D * C := by ring
  exact Nat.le_of_mul_le_mul_right h3 (by omega)

private lemma c13_toy_gap_decomp_card_le {a b G : ℕ} (S : Finset ℕ)
    (hS : S ⊆ Finset.Ico a b) :
    (G + 1) * S.card ≤ (G + 1) + (b - a) +
      (G + 1) * ((S ×ˢ Finset.Icc 1 G).filter (fun dg => dg.1 + dg.2 ∈ S)).card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing a S with
  | h n ih =>
    by_cases hn : n ≤ 1
    · nlinarith
    · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      set m := S.min' hSne with hm_def
      have hm_mem : m ∈ S := Finset.min'_mem S hSne
      set S' := S.erase m with hS'_def
      have hS'card : S'.card = n - 1 := by
        rw [hS'_def, Finset.card_erase_of_mem hm_mem, hcard]
      have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
      set m' := S'.min' hS'ne with hm'_def
      have hm'_mem' : m' ∈ S' := Finset.min'_mem S' hS'ne
      have hm'_mem : m' ∈ S := Finset.mem_of_mem_erase hm'_mem'
      have hm_ne_m' : m' ≠ m := (Finset.mem_erase.mp hm'_mem').1
      have hm_lt_m' : m < m' := lt_of_le_of_ne (Finset.min'_le S m' hm'_mem) (Ne.symm hm_ne_m')
      have ha_le_m : a ≤ m := (Finset.mem_Ico.mp (hS hm_mem)).1
      have hm'_lt_b : m' < b := (Finset.mem_Ico.mp (hS hm'_mem)).2
      have hS'_sub : S' ⊆ Finset.Ico m' b := by
        intro x hx
        refine Finset.mem_Ico.mpr ⟨Finset.min'_le S' x hx, ?_⟩
        exact (Finset.mem_Ico.mp (hS (Finset.mem_of_mem_erase hx))).2
      have hih := ih (n - 1) (by omega) S' hS'_sub hS'card
      set F := (S ×ˢ Finset.Icc 1 G).filter (fun dg => dg.1 + dg.2 ∈ S)
      set F' := (S' ×ˢ Finset.Icc 1 G).filter (fun dg => dg.1 + dg.2 ∈ S')
      have hF'_sub : F' ⊆ F := by
        intro dg hdg
        simp only [F, F', Finset.mem_filter, Finset.mem_product] at hdg ⊢
        exact ⟨⟨Finset.mem_of_mem_erase hdg.1.1, hdg.1.2⟩, Finset.mem_of_mem_erase hdg.2⟩
      have hn_mul : (G + 1) * n = (G + 1) * (n - 1) + (G + 1) := by
        cases n with
        | zero => omega
        | succ k => simp [mul_add]
      by_cases hgap : m' - m ≤ G
      · have hnew_mem : (m, m' - m) ∈ F := by
          simp only [F, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          refine ⟨⟨hm_mem, by omega, hgap⟩, ?_⟩
          have : m + (m' - m) = m' := by omega
          rw [this]
          exact hm'_mem
        have hnew_not : (m, m' - m) ∉ F' := by
          simp only [F', Finset.mem_filter, Finset.mem_product]
          intro h
          exact (Finset.notMem_erase m S) h.1.1
        have hF_lt : F'.card < F.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hF'_sub, fun heq => hnew_not (heq ▸ hnew_mem)⟩)
        have hba : b - m' ≤ b - a := by omega
        have hFmul : (G + 1) * (F'.card + 1) ≤ (G + 1) * F.card := Nat.mul_le_mul_left _ hF_lt
        linarith
      · have hF_le : F'.card ≤ F.card := Finset.card_le_card hF'_sub
        have hba : (G + 1) + (b - m') ≤ b - a := by omega
        have hFmul : (G + 1) * F'.card ≤ (G + 1) * F.card := Nat.mul_le_mul_left _ hF_le
        linarith

private def c13_gapPoly (g d : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 g, ∏ r ∈ (Finset.Icc 1 g).erase j, (d + r)

private lemma c13_gapPoly_pos_le_and_dvd {p d g : ℕ} (hp : p.Prime)
    (hd : 1 ≤ d) (hg : 1 ≤ g) (hdg : d + g < p)
    (h1 : ∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹ = 0)
    (h2 : ∑ k ∈ Finset.Icc 1 (d + g), (k : ZMod p)⁻¹ = 0) :
    0 < c13_gapPoly g d ∧ c13_gapPoly g d ≤ g * (d + g) ^ (g - 1) ∧ p ∣ c13_gapPoly g d := by
  have hpos : 0 < c13_gapPoly g d := by
    unfold c13_gapPoly
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 g := Finset.mem_Icc.mpr ⟨le_rfl, hg⟩
    have hterm : 0 < ∏ r ∈ (Finset.Icc 1 g).erase 1, (d + r) := by
      apply Finset.prod_pos
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hr)).1
      omega
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun j => ∏ r ∈ (Finset.Icc 1 g).erase j, (d + r))
        (fun _ _ => Nat.zero_le _) h1mem)
  have hle : c13_gapPoly g d ≤ g * (d + g) ^ (g - 1) := by
    unfold c13_gapPoly
    calc
      ∑ j ∈ Finset.Icc 1 g, ∏ r ∈ (Finset.Icc 1 g).erase j, (d + r)
          ≤ ∑ _j ∈ Finset.Icc 1 g, (d + g) ^ (g - 1) := by
            apply Finset.sum_le_sum
            intro j hj
            have hcard : ((Finset.Icc 1 g).erase j).card = g - 1 := by
              rw [Finset.card_erase_of_mem hj, Nat.card_Icc]
              omega
            calc
              ∏ r ∈ (Finset.Icc 1 g).erase j, (d + r)
                  ≤ ∏ _r ∈ (Finset.Icc 1 g).erase j, (d + g) := by
                    apply Finset.prod_le_prod
                    intro r hr
                    have hrg : r ≤ g := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hr)).2
                    omega
              _ = (d + g) ^ (g - 1) := by rw [Finset.prod_const, hcard]
      _ = g * (d + g) ^ (g - 1) := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
            have : g + 1 - 1 = g := by omega
            rw [this]
  have hdvd : p ∣ c13_gapPoly g d := by
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_zero_iff]
    have hsplit : Finset.Icc 1 (d + g) = Finset.Icc 1 d ∪ Finset.Icc (d + 1) (d + g) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 d) (Finset.Icc (d + 1) (d + g)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1 hk2
      omega
    have htail : ∑ k ∈ Finset.Icc (d + 1) (d + g), (k : ZMod p)⁻¹ = 0 := by
      rw [hsplit, Finset.sum_union hdisj, h1, zero_add] at h2
      exact h2
    have hshift : ∑ j ∈ Finset.Icc 1 g, ((d + j : ℕ) : ZMod p)⁻¹ = 0 := by
      rw [← htail]
      symm
      refine Finset.sum_bij (fun k _ => k - d) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · intro k1 hk1 k2 hk2 heq
        rw [Finset.mem_Icc] at hk1 hk2
        omega
      · intro j hj
        refine ⟨d + j, ?_, by omega⟩
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hk_eq : d + (k - d) = k := by omega
        rw [hk_eq]
    have hmul : (∏ r ∈ Finset.Icc 1 g, ((d + r : ℕ) : ZMod p)) *
        (∑ j ∈ Finset.Icc 1 g, ((d + j : ℕ) : ZMod p)⁻¹) = 0 := by
      rw [hshift, mul_zero]
    rw [Finset.mul_sum] at hmul
    have hcast : ((c13_gapPoly g d : ℕ) : ZMod p) =
        ∑ j ∈ Finset.Icc 1 g, (∏ r ∈ Finset.Icc 1 g, ((d + r : ℕ) : ZMod p)) *
          ((d + j : ℕ) : ZMod p)⁻¹ := by
      unfold c13_gapPoly
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.cast_prod]
      have hj_le : j ≤ g := (Finset.mem_Icc.mp hj).2
      have hne : ((d + j : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdiv
        have hle_p : p ≤ d + j := Nat.le_of_dvd (by omega) hdiv
        omega
      rw [← Finset.mul_prod_erase (Finset.Icc 1 g) (fun r => ((d + r : ℕ) : ZMod p)) hj]
      rw [mul_assoc, mul_comm (∏ x ∈ (Finset.Icc 1 g).erase j, ((d + x : ℕ) : ZMod p)), ← mul_assoc]
      rw [mul_inv_cancel₀ hne, one_mul]
    rw [hcast, hmul]
  exact ⟨hpos, hle, hdvd⟩

private lemma c13_sum_two_mul_Icc (G : ℕ) :
    ∑ g ∈ Finset.Icc 1 G, (2 * g) = G * (G + 1) := by
  induction G with
  | zero => simp
  | succ G ih =>
    have hIcc : Finset.Icc 1 (G + 1) = insert (G + 1) (Finset.Icc 1 G) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : G + 1 ∉ Finset.Icc 1 G := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, ih]
    ring

private lemma c13_prod_primes_dvd {S : Finset ℕ} {m : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ m) :
    ∏ p ∈ S, p ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hprime a (Finset.mem_insert_self a s)
    have ha_d : a ∣ m := hdvd a (Finset.mem_insert_self a s)
    have hs_d : ∏ p ∈ s, p ∣ m :=
      ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_p : p.Prime := hprime p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes ha_p hp_p).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_d hs_d

private lemma c13_dyadic_block_zp_sum_le {j k q : ℕ} (hj : 30 ≤ j) (hk : k = j / 5)
    (hq1 : j / 2 ≤ q) (hq2 : q ≤ j - 2 * k) :
    ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime,
      ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter (fun d =>
        d < p ∧ ∑ r ∈ Finset.Icc 1 d, (r : ZMod p)⁻¹ = 0)).card
      ≤ 12 * 2 ^ (j + 1 - q) * (2 ^ (q / 3)) ^ 2 := by
  classical
  set P := (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime
  set W := 2 ^ (j + 1 - q)
  set G := 2 ^ (q / 3)
  let S : ℕ → Finset ℕ := fun p =>
    (Finset.Ico 1 W).filter (fun d => d < p ∧ ∑ r ∈ Finset.Icc 1 d, (r : ZMod p)⁻¹ = 0)
  have hG_le_W : G ≤ W := by
    apply Nat.pow_le_pow_right (by norm_num)
    omega
  have hW_pos : 1 ≤ W := Nat.one_le_pow _ _ (by norm_num)
  have hG_pos : 1 ≤ G := Nat.one_le_pow _ _ (by norm_num)
  have hstep1 : (G + 1) * ∑ p ∈ P, (S p).card ≤
      P.card * (2 * W) +
      (G + 1) * ∑ p ∈ P, ((S p ×ˢ Finset.Icc 1 G).filter (fun dg => dg.1 + dg.2 ∈ S p)).card := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have hsum := Finset.sum_le_sum (s := P) (fun p _ =>
      c13_toy_gap_decomp_card_le (a := 1) (b := W) (G := G) (S p) (Finset.filter_subset _ _))
    calc
      ∑ p ∈ P, (G + 1) * (S p).card
          ≤ ∑ p ∈ P, ((G + 1) + (W - 1) +
              (G + 1) * ((S p ×ˢ Finset.Icc 1 G).filter (fun dg => dg.1 + dg.2 ∈ S p)).card) := hsum
      _ = ∑ p ∈ P, ((G + 1) + (W - 1)) +
          ∑ p ∈ P, (G + 1) * ((S p ×ˢ Finset.Icc 1 G).filter (fun dg => dg.1 + dg.2 ∈ S p)).card := by
            rw [Finset.sum_add_distrib]
      _ ≤ ∑ _p ∈ P, (2 * W) +
          ∑ p ∈ P, (G + 1) * ((S p ×ˢ Finset.Icc 1 G).filter (fun dg => dg.1 + dg.2 ∈ S p)).card := by
            apply Nat.add_le_add_right
            apply Finset.sum_le_sum
            intro _ _
            omega
      _ = P.card * (2 * W) +
          ∑ p ∈ P, (G + 1) * ((S p ×ˢ Finset.Icc 1 G).filter (fun dg => dg.1 + dg.2 ∈ S p)).card := by
            rw [Finset.sum_const, smul_eq_mul]
  have hP_card : P.card ≤ 4 * G ^ 3 := by
    have h1 : P.card ≤ 2 ^ q := by
      calc
        P.card ≤ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ (q + 1) - 2 ^ q := Nat.card_Ico _ _
        _ = 2 ^ q := by rw [pow_succ]; omega
    have h2 : 2 ^ q ≤ 2 ^ (3 * (q / 3) + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (3 * (q / 3) + 2) = 4 * G ^ 3 := by
      simp only [G]
      rw [pow_add, mul_comm 3 (q / 3), pow_mul]
      ring
    omega
  have hdual_sum : ∑ p ∈ P, ((S p ×ˢ Finset.Icc 1 G).filter (fun dg => dg.1 + dg.2 ∈ S p)).card
      ≤ W * (G * (G + 1)) := by
    have hrew : ∑ p ∈ P, ((S p ×ˢ Finset.Icc 1 G).filter (fun dg => dg.1 + dg.2 ∈ S p)).card
        ≤ ∑ p ∈ P, ((Finset.Ico 1 W ×ˢ Finset.Icc 1 G).filter (fun dg =>
            dg.1 ∈ S p ∧ dg.1 + dg.2 ∈ S p)).card := by
      apply Finset.sum_le_sum
      intro p _
      apply Finset.card_le_card
      intro dg hdg
      simp only [Finset.mem_filter, Finset.mem_product] at hdg ⊢
      exact ⟨⟨(Finset.mem_filter.mp hdg.1.1).1, hdg.1.2⟩, hdg.1.1, hdg.2⟩
    have hswap : ∑ p ∈ P, ((Finset.Ico 1 W ×ˢ Finset.Icc 1 G).filter (fun dg =>
          dg.1 ∈ S p ∧ dg.1 + dg.2 ∈ S p)).card =
        ∑ dg ∈ Finset.Ico 1 W ×ˢ Finset.Icc 1 G,
          (P.filter (fun p => dg.1 ∈ S p ∧ dg.1 + dg.2 ∈ S p)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    have hinner : ∀ dg ∈ Finset.Ico 1 W ×ˢ Finset.Icc 1 G,
        (P.filter (fun p => dg.1 ∈ S p ∧ dg.1 + dg.2 ∈ S p)).card ≤ 2 * dg.2 := by
      intro dg hdg
      rcases dg with ⟨d, g⟩
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hdg
      rcases hdg with ⟨⟨hd1, hdW⟩, ⟨hg1, hgG⟩⟩
      set Q := P.filter (fun p => d ∈ S p ∧ d + g ∈ S p)
      by_cases hQ : Q.card = 0
      · omega
      · have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨p0, hp0⟩ := hQne
        have hp0_mem : p0 ∈ P := (Finset.mem_filter.mp hp0).1
        have hp0_pr : p0.Prime := (Finset.mem_filter.mp hp0_mem).2
        have hp0_s1 : d ∈ S p0 := (Finset.mem_filter.mp hp0).2.1
        have hp0_s2 : d + g ∈ S p0 := (Finset.mem_filter.mp hp0).2.2
        have hp0_dg : d + g < p0 := (Finset.mem_filter.mp hp0_s2).2.1
        have hp0_h1 : ∑ r ∈ Finset.Icc 1 d, (r : ZMod p0)⁻¹ = 0 := (Finset.mem_filter.mp hp0_s1).2.2
        have hp0_h2 : ∑ r ∈ Finset.Icc 1 (d + g), (r : ZMod p0)⁻¹ = 0 := (Finset.mem_filter.mp hp0_s2).2.2
        have hpoly0 := c13_gapPoly_pos_le_and_dvd hp0_pr hd1 hg1 hp0_dg hp0_h1 hp0_h2
        have hprod_dvd : ∏ p ∈ Q, p ∣ c13_gapPoly g d := by
          apply c13_prod_primes_dvd
          · intro p hp
            exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          · intro p hp
            have hp_pr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hp_s1 : d ∈ S p := (Finset.mem_filter.mp hp).2.1
            have hp_s2 : d + g ∈ S p := (Finset.mem_filter.mp hp).2.2
            exact (c13_gapPoly_pos_le_and_dvd hp_pr hd1 hg1
              (Finset.mem_filter.mp hp_s2).2.1
              (Finset.mem_filter.mp hp_s1).2.2
              (Finset.mem_filter.mp hp_s2).2.2).2.2
        have hprod_le : ∏ p ∈ Q, p ≤ c13_gapPoly g d := Nat.le_of_dvd hpoly0.1 hprod_dvd
        have hpow_le_prod : (2 ^ q) ^ Q.card ≤ ∏ p ∈ Q, p := by
          rw [← Finset.prod_const]
          apply Finset.prod_le_prod
          intro p hp
          exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        have hpoly_le : c13_gapPoly g d ≤ (2 * W) ^ g := by
          calc
            c13_gapPoly g d ≤ g * (d + g) ^ (g - 1) := hpoly0.2.1
            _ ≤ (2 * W) * (2 * W) ^ (g - 1) := by
              apply Nat.mul_le_mul (by omega)
              exact Nat.pow_le_pow_left (by omega) _
            _ = (2 * W) ^ g := by
              rw [← pow_succ']
              congr 1
              omega
        have h2W_pow : (2 * W) ^ g = 2 ^ ((j + 2 - q) * g) := by
          have h2W : 2 * W = 2 ^ (j + 2 - q) := by
            simp only [W]
            rw [← pow_succ']
            congr 1
            omega
          rw [h2W, ← pow_mul]
        have hpow_cmp : 2 ^ (q * Q.card) ≤ 2 ^ (q * (2 * g)) := by
          calc
            2 ^ (q * Q.card) = (2 ^ q) ^ Q.card := by rw [pow_mul]
            _ ≤ ∏ p ∈ Q, p := hpow_le_prod
            _ ≤ c13_gapPoly g d := hprod_le
            _ ≤ (2 * W) ^ g := hpoly_le
            _ = 2 ^ ((j + 2 - q) * g) := h2W_pow
            _ ≤ 2 ^ (q * (2 * g)) := by
              apply Nat.pow_le_pow_right (by norm_num)
              have hq_exp : j + 2 - q ≤ 2 * q := by omega
              calc
                (j + 2 - q) * g ≤ (2 * q) * g := Nat.mul_le_mul_right g hq_exp
                _ = q * (2 * g) := by ring
        have hmul_le : q * Q.card ≤ q * (2 * g) :=
          (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_cmp
        exact Nat.le_of_mul_le_mul_left hmul_le (by omega)
    calc
      ∑ p ∈ P, ((S p ×ˢ Finset.Icc 1 G).filter (fun dg => dg.1 + dg.2 ∈ S p)).card
          ≤ ∑ dg ∈ Finset.Ico 1 W ×ˢ Finset.Icc 1 G,
              (P.filter (fun p => dg.1 ∈ S p ∧ dg.1 + dg.2 ∈ S p)).card := by
            rw [← hswap]; exact hrew
      _ ≤ ∑ dg ∈ Finset.Ico 1 W ×ˢ Finset.Icc 1 G, (2 * dg.2) :=
            Finset.sum_le_sum hinner
      _ = ∑ _d ∈ Finset.Ico 1 W, ∑ g ∈ Finset.Icc 1 G, (2 * g) := by
            rw [Finset.sum_product]
      _ = (Finset.Ico 1 W).card * (G * (G + 1)) := by
            simp only [c13_sum_two_mul_Icc, Finset.sum_const, smul_eq_mul]
      _ ≤ W * (G * (G + 1)) := by
            apply Nat.mul_le_mul_right
            rw [Nat.card_Ico]
            omega
  have hfinal : (G + 1) * ∑ p ∈ P, (S p).card ≤ (G + 1) * (12 * W * G ^ 2) := by
    calc
      (G + 1) * ∑ p ∈ P, (S p).card
          ≤ P.card * (2 * W) +
              (G + 1) * ∑ p ∈ P, ((S p ×ˢ Finset.Icc 1 G).filter (fun dg => dg.1 + dg.2 ∈ S p)).card := hstep1
      _ ≤ (4 * G ^ 3) * (2 * W) + (G + 1) * (W * (G * (G + 1))) := by
            apply Nat.add_le_add (Nat.mul_le_mul_right _ hP_card) (Nat.mul_le_mul_left _ hdual_sum)
      _ ≤ (G + 1) * (12 * W * G ^ 2) := by
            have hA : (4 * G ^ 3) * (2 * W) ≤ (G + 1) * (8 * W * G ^ 2) := by nlinarith
            have hB : (G + 1) * (W * (G * (G + 1))) ≤ (G + 1) * (2 * W * G ^ 2) := by
              apply Nat.mul_le_mul_left
              have hGG : G * (G + 1) ≤ 2 * G ^ 2 := by nlinarith
              calc
                W * (G * (G + 1)) ≤ W * (2 * G ^ 2) := Nat.mul_le_mul_left W hGG
                _ = 2 * W * G ^ 2 := by ring
            have hC : (G + 1) * (8 * W * G ^ 2) + (G + 1) * (2 * W * G ^ 2)
                ≤ (G + 1) * (12 * W * G ^ 2) := by nlinarith
            omega
  exact Nat.le_of_mul_le_mul_left hfinal (by omega)

private lemma c13_harmA_pos_and_le_two_pow {d : ℕ} (hd : 1 ≤ d) :
    0 < ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i ∧
    ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i ≤ 2 ^ (5 * d) := by
  have hlcm_pos : 0 < (Finset.Icc 1 d).lcm (fun x => x) := by
    have h1 : 1 ∣ (Finset.Icc 1 d).lcm (fun x => x) := one_dvd _
    refine Nat.pos_of_ne_zero ?_
    intro h0
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, hd⟩
    have := Finset.lcm_eq_zero_iff.mp h0
    rcases this with ⟨x, hx, hx0⟩
    simp only [Finset.mem_Icc] at hx
    omega
  have hpos : 0 < ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i := by
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, hd⟩
    have h1term : (Finset.Icc 1 d).lcm (fun x => x) / 1 = (Finset.Icc 1 d).lcm (fun x => x) :=
      Nat.div_one _
    calc
      0 < (Finset.Icc 1 d).lcm (fun x => x) := hlcm_pos
      _ = (Finset.Icc 1 d).lcm (fun x => x) / 1 := h1term.symm
      _ ≤ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i :=
        Finset.single_le_sum (f := fun i => (Finset.Icc 1 d).lcm (fun x => x) / i)
          (fun _ _ => Nat.zero_le _) h1mem
  have hle : ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i ≤ 2 ^ (5 * d) := by
    have hlcm := c4_harmL_le_sixteen_pow d
    have hsum_le : ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i ≤
        d * (Finset.Icc 1 d).lcm (fun x => x) := by
      calc
        ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i
            ≤ ∑ _i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) := by
              apply Finset.sum_le_sum
              intro i _
              exact Nat.div_le_self _ _
        _ = d * (Finset.Icc 1 d).lcm (fun x => x) := by
              rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
              have : d + 1 - 1 = d := by omega
              rw [this]
    have hd_pow : d ≤ 2 ^ d := le_of_lt (Nat.lt_two_pow_self)
    have h16 : (16 : ℕ) ^ d = 2 ^ (4 * d) := by
      have : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [this, ← pow_mul]
    calc
      ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i
          ≤ d * (Finset.Icc 1 d).lcm (fun x => x) := hsum_le
      _ ≤ 2 ^ d * 16 ^ d := Nat.mul_le_mul hd_pow hlcm
      _ = 2 ^ d * 2 ^ (4 * d) := by rw [h16]
      _ = 2 ^ (5 * d) := by rw [← pow_add]; congr 1; omega
  exact ⟨hpos, hle⟩

private lemma c13_region2_hits_mul_le {j d p : ℕ} (hd : 1 ≤ d) (hp : 4 ≤ p) :
    d * ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
      (fun n => p ≤ n ∧ n / p ^ Nat.log p n = d)).card ≤ 2 ^ (j + 1) := by
  classical
  set A := (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => p ≤ n ∧ n / p ^ Nat.log p n = d)
  by_cases hA : A.Nonempty
  · obtain ⟨n0, hn0⟩ := hA
    set e0 := Nat.log p n0
    have hn0_mem := Finset.mem_filter.mp hn0
    have hn0_Ico := Finset.mem_Ico.mp hn0_mem.1
    have hn0_div : n0 / p ^ e0 = d := hn0_mem.2.2
    have hpe0_pos : 0 < p ^ e0 := Nat.pos_of_ne_zero (by positivity)
    have hn0_lo : d * p ^ e0 ≤ n0 := by
      rw [← hn0_div, mul_comm]
      exact Nat.mul_div_le n0 (p ^ e0)
    have hn0_hi : n0 < (d + 1) * p ^ e0 := by
      have hlt : n0 < (n0 / p ^ e0 + 1) * p ^ e0 := by
        have := Nat.lt_mul_div_succ n0 hpe0_pos
        linarith
      rwa [hn0_div] at hlt
    have hall_eq : ∀ n ∈ A, Nat.log p n = e0 := by
      intro n hn
      have hn_mem := Finset.mem_filter.mp hn
      have hn_Ico := Finset.mem_Ico.mp hn_mem.1
      have hn_div : n / p ^ Nat.log p n = d := hn_mem.2.2
      set e := Nat.log p n
      have hpe_pos : 0 < p ^ e := Nat.pos_of_ne_zero (by positivity)
      have hn_lo : d * p ^ e ≤ n := by
        rw [← hn_div, mul_comm]
        exact Nat.mul_div_le n (p ^ e)
      have hn_hi : n < (d + 1) * p ^ e := by
        have hlt : n < (n / p ^ e + 1) * p ^ e := by
          have := Nat.lt_mul_div_succ n hpe_pos
          linarith
        rwa [hn_div] at hlt
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep : p * p ^ e ≤ p ^ e0 := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by omega) hlt
        have h1 : d * (p * p ^ e) ≤ d * p ^ e0 := Nat.mul_le_mul_left d hstep
        have h2 : d * p ^ e0 < 2 * n := by
          calc
            d * p ^ e0 ≤ n0 := hn0_lo
            _ < 2 ^ (j + 1) := hn0_Ico.2
            _ = 2 * 2 ^ j := by rw [pow_succ']
            _ ≤ 2 * n := Nat.mul_le_mul_left 2 hn_Ico.1
        have h3 : 2 * n < 2 * ((d + 1) * p ^ e) := Nat.mul_lt_mul_of_pos_left hn_hi (by omega)
        have h4 : 2 * ((d + 1) * p ^ e) ≤ 4 * d * p ^ e := by nlinarith
        have h5 : d * (p * p ^ e) < 4 * d * p ^ e := by omega
        have h6 : 4 * d * p ^ e ≤ d * (p * p ^ e) := by nlinarith
        omega
      · have hstep : p * p ^ e0 ≤ p ^ e := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right (by omega) hgt
        have h1 : d * (p * p ^ e0) ≤ d * p ^ e := Nat.mul_le_mul_left d hstep
        have h2 : d * p ^ e < 2 * n0 := by
          calc
            d * p ^ e ≤ n := hn_lo
            _ < 2 ^ (j + 1) := hn_Ico.2
            _ = 2 * 2 ^ j := by rw [pow_succ']
            _ ≤ 2 * n0 := Nat.mul_le_mul_left 2 hn0_Ico.1
        have h3 : 2 * n0 < 2 * ((d + 1) * p ^ e0) := Nat.mul_lt_mul_of_pos_left hn0_hi (by omega)
        have h4 : 2 * ((d + 1) * p ^ e0) ≤ 4 * d * p ^ e0 := by nlinarith
        have h5 : d * (p * p ^ e0) < 4 * d * p ^ e0 := by omega
        have h6 : 4 * d * p ^ e0 ≤ d * (p * p ^ e0) := by nlinarith
        omega
    have hsub : A ⊆ Finset.Ico (d * p ^ e0) ((d + 1) * p ^ e0) := by
      intro n hn
      have heq := hall_eq n hn
      have hdiv : n / p ^ e0 = d := by
        rw [← heq]
        exact (Finset.mem_filter.mp hn).2.2
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · rw [← hdiv, mul_comm]; exact Nat.mul_div_le n (p ^ e0)
      · have hlt : n < (n / p ^ e0 + 1) * p ^ e0 := by
          have := Nat.lt_mul_div_succ n hpe0_pos
          linarith
        rwa [hdiv] at hlt
    have hcard : A.card ≤ p ^ e0 := by
      calc
        A.card ≤ (Finset.Ico (d * p ^ e0) ((d + 1) * p ^ e0)).card := Finset.card_le_card hsub
        _ = (d + 1) * p ^ e0 - d * p ^ e0 := Nat.card_Ico _ _
        _ = p ^ e0 := by rw [add_mul, one_mul]; omega
    calc
      d * A.card ≤ d * p ^ e0 := Nat.mul_le_mul_left d hcard
      _ ≤ n0 := hn0_lo
      _ ≤ 2 ^ (j + 1) := le_of_lt hn0_Ico.2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp

private lemma c13_sum_four_pow_div3_le (M : ℕ) :
    ∑ q ∈ Finset.range (3 * (M + 1)), 2 ^ (2 * (q / 3)) ≤ 4 ^ (M + 1) := by
  induction M with
  | zero =>
    norm_num [Finset.sum_range_succ]
  | succ M ih =>
    have hsplit : 3 * (M + 1 + 1) = 3 * (M + 1) + 3 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hq0 : (3 * (M + 1)) / 3 = M + 1 := by omega
    have hq1 : (3 * (M + 1) + 1) / 3 = M + 1 := by omega
    have hq2 : (3 * (M + 1) + 2) / 3 = M + 1 := by omega
    rw [hq0, hq1, hq2]
    have hpow : 2 ^ (2 * (M + 1)) = 4 ^ (M + 1) := by
      rw [pow_mul]
      norm_num
    rw [hpow, pow_succ]
    omega

private lemma c13_mem_primeFactors_gcd_harmA_harmL {n p : ℕ} (_hn : 1 ≤ n)
    (hp : p ∈ (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
      ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors) :
    p.Prime ∧ p ≤ n ∧ p ∣ ∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i := by
  have hp_mem := Nat.mem_primeFactors.mp hp
  have hp_pr : p.Prime := hp_mem.1
  have hp_dvd_gcd : p ∣ Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
      ((Finset.Icc 1 n).lcm (fun x => x)) := hp_mem.2.1
  have hp_dvd_A : p ∣ ∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i :=
    dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left _ _)
  have hp_dvd_L : p ∣ (Finset.Icc 1 n).lcm (fun x => x) :=
    dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right _ _)
  have hp_le : p ≤ n := by
    have hpow : p ^ 1 ∣ (Finset.Icc 1 n).lcm (fun x => x) := by simpa using hp_dvd_L
    have hle := (c2_prime_pow_dvd_harmL_iff hp_pr (by norm_num : 1 ≤ 1)).mp hpow
    simpa using hle
  exact ⟨hp_pr, hp_le, hp_dvd_A⟩

private lemma c13_region1_sum_le {j k : ℕ} (hj : 30 ≤ j) (hk : k = j / 5) :
    ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
        (fun p => p < 2 ^ ((3 * k + 6) / 2))).card
      ≤ 2 ^ (j + 2 * k) := by
  classical
  set P0 := 2 ^ ((3 * k + 6) / 2)
  have hP0_le : P0 ≤ 2 ^ (2 * k) := by
    apply Nat.pow_le_pow_right (by norm_num)
    omega
  calc
    ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter (fun p => p < P0)).card
        ≤ ∑ _n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), P0 := by
          apply Finset.sum_le_sum
          intro n _
          have hsub : ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
              ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter (fun p => p < P0)) ⊆
              Finset.range P0 := by
            intro p hp
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          calc
            _ ≤ (Finset.range P0).card := Finset.card_le_card hsub
            _ = P0 := Finset.card_range P0
    _ = (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card * P0 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 ^ j * P0 := by
          rw [Nat.card_Ico, pow_succ]
          have : 2 ^ j * 2 - 2 ^ j = 2 ^ j := by omega
          rw [this]
    _ ≤ 2 ^ j * 2 ^ (2 * k) := Nat.mul_le_mul_left _ hP0_le
    _ = 2 ^ (j + 2 * k) := by rw [← pow_add]

private lemma c13_region2_sum_le {j k : ℕ} (hj : 30 ≤ j) (hk : k = j / 5) :
    ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
        (fun p => 2 ^ ((3 * k + 6) / 2) ≤ p ∧ n / p ^ Nat.log p n ≤ 2 ^ (2 * k))).card
      ≤ 2 * 2 ^ (j + 2 * k) := by
  classical
  set I := Finset.Ico (2 ^ j) (2 ^ (j + 1))
  set P0 := 2 ^ ((3 * k + 6) / 2)
  set D := 2 ^ (2 * k)
  have hk6 : 6 ≤ k := by omega
  have hP0_ge4 : 4 ≤ P0 := by
    have : 2 ^ 2 ≤ P0 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hP0_gek : 2 ^ k ≤ P0 := Nat.pow_le_pow_right (by norm_num) (by omega)
  let Q : ℕ → Finset ℕ := fun d =>
    (Finset.Ico P0 (2 ^ (j + 1))).filter
      (fun p => p.Prime ∧ p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)
  have hstep1 : ∑ n ∈ I,
      ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
        (fun p => P0 ≤ p ∧ n / p ^ Nat.log p n ≤ D)).card
      ≤ ∑ d ∈ Finset.Icc 1 D, ∑ p ∈ Q d,
        (I.filter (fun n => p ≤ n ∧ n / p ^ Nat.log p n = d)).card := by
    have h1 : ∑ n ∈ I,
        ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
          (fun p => P0 ≤ p ∧ n / p ^ Nat.log p n ≤ D)).card
        ≤ ∑ n ∈ I, ∑ d ∈ Finset.Icc 1 D,
          ((Q d).filter (fun p => p ≤ n ∧ n / p ^ Nat.log p n = d)).card := by
      apply Finset.sum_le_sum
      intro n hn
      have hn1 : 1 ≤ n := by
        have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by norm_num)
        have := (Finset.mem_Ico.mp hn).1
        omega
      have hn_lt : n < 2 ^ (j + 1) := (Finset.mem_Ico.mp hn).2
      set A := (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
          (fun p => P0 ≤ p ∧ n / p ^ Nat.log p n ≤ D)
      have hsub : A ⊆ (Finset.Icc 1 D).biUnion (fun d => (Q d).filter (fun p => p ≤ n ∧ n / p ^ Nat.log p n = d)) := by
        intro p hp
        have hp_f := Finset.mem_filter.mp hp
        have hinfo := c13_mem_primeFactors_gcd_harmA_harmL hn1 hp_f.1
        set d := n / p ^ Nat.log p n
        have hd1 : 1 ≤ d := by
          have hpow : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p (by omega)
          have hpos : 0 < p ^ Nat.log p n := pow_pos hinfo.1.pos _
          exact Nat.div_pos hpow hpos
        have hdD : d ≤ D := hp_f.2.2
        have hpdvd : p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i :=
          (c2_prime_dvd_harmA_iff_leading_digit hinfo.1 hn1).mp hinfo.2.2
        rw [Finset.mem_biUnion]
        refine ⟨d, Finset.mem_Icc.mpr ⟨hd1, hdD⟩, ?_⟩
        simp only [Q, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨⟨hp_f.2.1, lt_of_le_of_lt hinfo.2.1 hn_lt⟩, hinfo.1, hpdvd⟩, hinfo.2.1, rfl⟩
      calc
        A.card ≤ ((Finset.Icc 1 D).biUnion (fun d => (Q d).filter (fun p => p ≤ n ∧ n / p ^ Nat.log p n = d))).card :=
          Finset.card_le_card hsub
        _ ≤ ∑ d ∈ Finset.Icc 1 D, ((Q d).filter (fun p => p ≤ n ∧ n / p ^ Nat.log p n = d)).card :=
          Finset.card_biUnion_le
    calc
      _ ≤ ∑ n ∈ I, ∑ d ∈ Finset.Icc 1 D,
            ((Q d).filter (fun p => p ≤ n ∧ n / p ^ Nat.log p n = d)).card := h1
      _ = ∑ d ∈ Finset.Icc 1 D, ∑ n ∈ I,
            ((Q d).filter (fun p => p ≤ n ∧ n / p ^ Nat.log p n = d)).card := Finset.sum_comm
      _ = ∑ d ∈ Finset.Icc 1 D, ∑ p ∈ Q d,
            (I.filter (fun n => p ≤ n ∧ n / p ^ Nat.log p n = d)).card := by
          apply Finset.sum_congr rfl
          intro d _
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
  have hper_d : ∀ d ∈ Finset.Icc 1 D,
      k * ∑ p ∈ Q d, (I.filter (fun n => p ≤ n ∧ n / p ^ Nat.log p n = d)).card ≤ 10 * 2 ^ j := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hA := c13_harmA_pos_and_le_two_pow hd1
    have hQ_card : k * (Q d).card ≤ 5 * d := by
      have hprod_dvd : ∏ p ∈ Q d, p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i := by
        apply c13_prod_primes_dvd
        · intro p hp; exact (Finset.mem_filter.mp hp).2.1
        · intro p hp; exact (Finset.mem_filter.mp hp).2.2
      have hprod_le : ∏ p ∈ Q d, p ≤ 2 ^ (5 * d) :=
        le_trans (Nat.le_of_dvd hA.1 hprod_dvd) hA.2
      have hpow_le : 2 ^ (k * (Q d).card) ≤ ∏ p ∈ Q d, p := by
        rw [pow_mul, ← Finset.prod_const]
        apply Finset.prod_le_prod
        intro p hp
        exact le_trans hP0_gek (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (le_trans hpow_le hprod_le)
    have hmul_d : d * (k * ∑ p ∈ Q d, (I.filter (fun n => p ≤ n ∧ n / p ^ Nat.log p n = d)).card) ≤
        d * (10 * 2 ^ j) := by
      calc
        d * (k * ∑ p ∈ Q d, (I.filter (fun n => p ≤ n ∧ n / p ^ Nat.log p n = d)).card)
            = k * ∑ p ∈ Q d, d * (I.filter (fun n => p ≤ n ∧ n / p ^ Nat.log p n = d)).card := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro p _
              ring
        _ ≤ k * ∑ _p ∈ Q d, 2 ^ (j + 1) := by
              apply Nat.mul_le_mul_left
              apply Finset.sum_le_sum
              intro p hp
              have hp4 : 4 ≤ p := le_trans hP0_ge4 (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
              exact c13_region2_hits_mul_le hd1 hp4
        _ = (k * (Q d).card) * 2 ^ (j + 1) := by
              rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ (5 * d) * 2 ^ (j + 1) := Nat.mul_le_mul_right _ hQ_card
        _ = d * (10 * 2 ^ j) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul_d (by omega)
  have hk_sum : k * ∑ n ∈ I,
      ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
        (fun p => P0 ≤ p ∧ n / p ^ Nat.log p n ≤ D)).card
      ≤ 10 * 2 ^ (j + 2 * k) := by
    calc
      k * _ ≤ k * ∑ d ∈ Finset.Icc 1 D, ∑ p ∈ Q d,
              (I.filter (fun n => p ≤ n ∧ n / p ^ Nat.log p n = d)).card :=
            Nat.mul_le_mul_left k hstep1
      _ = ∑ d ∈ Finset.Icc 1 D, k * ∑ p ∈ Q d,
            (I.filter (fun n => p ≤ n ∧ n / p ^ Nat.log p n = d)).card := by
            rw [Finset.mul_sum]
      _ ≤ ∑ _d ∈ Finset.Icc 1 D, (10 * 2 ^ j) := Finset.sum_le_sum hper_d
      _ = D * (10 * 2 ^ j) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
      _ = 10 * 2 ^ (j + 2 * k) := by simp only [D]; rw [pow_add]; ring
  have h6_le : 6 * ∑ n ∈ I,
      ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
        (fun p => P0 ≤ p ∧ n / p ^ Nat.log p n ≤ D)).card
      ≤ 6 * (2 * 2 ^ (j + 2 * k)) := by
    calc
      6 * _ ≤ k * _ := Nat.mul_le_mul_right _ hk6
      _ ≤ 10 * 2 ^ (j + 2 * k) := hk_sum
      _ ≤ 6 * (2 * 2 ^ (j + 2 * k)) := by omega
  exact Nat.le_of_mul_le_mul_left h6_le (by norm_num)

private lemma c15_region3_mem_params {j k n p : ℕ} (hj : 30 ≤ j) (hk : k = j / 5)
    (hn : n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)))
    (hp_mem : p ∈ (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
      ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors)
    (hp_lo : 2 ^ ((3 * k + 6) / 2) ≤ p)
    (hd_hi : 2 ^ (2 * k) < n / p ^ Nat.log p n) :
    Nat.log p n = 1 ∧
      j / 2 ≤ Nat.log 2 p ∧
      Nat.log 2 p ≤ j - 2 * k ∧
      n / p ∈ (Finset.Ico 1 (2 ^ (j + 1 - Nat.log 2 p))).filter
        (fun d => d < p ∧ ∑ r ∈ Finset.Icc 1 d, (r : ZMod p)⁻¹ = 0) := by
  have hn_lo : 2 ^ j ≤ n := (Finset.mem_Ico.mp hn).1
  have hn_hi : n < 2 ^ (j + 1) := (Finset.mem_Ico.mp hn).2
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow j 2 (by omega)) hn_lo
  have hmem := c13_mem_primeFactors_gcd_harmA_harmL hn1 hp_mem
  have hp_prime : p.Prime := hmem.1
  have hp_le : p ≤ n := hmem.2.1
  have hp_dvd : p ∣ ∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i := hmem.2.2
  have hlog_ge1 : 1 ≤ Nat.log p n :=
    Nat.le_log_of_pow_le hp_prime.one_lt (by simpa using hp_le)
  have hlog_lt2 : Nat.log p n < 2 := by
    by_contra hge
    have h2 : 2 ≤ Nat.log p n := by omega
    have hpow : p ^ 2 ≤ p ^ Nat.log p n := Nat.pow_le_pow_right hp_prime.pos h2
    have hdiv : (2 ^ (2 * k) + 1) * p ^ Nat.log p n ≤ n :=
      le_trans (Nat.mul_le_mul_right _ hd_hi) (Nat.div_mul_le_self n _)
    have hsq : (2 ^ ((3 * k + 6) / 2)) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_lo 2
    have hexp : j + 1 ≤ 2 * k + ((3 * k + 6) / 2) * 2 := by omega
    have hpow2 : 2 ^ (j + 1) ≤ 2 ^ (2 * k) * (2 ^ ((3 * k + 6) / 2)) ^ 2 := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) hexp
    have hmul : 2 ^ (2 * k) * (2 ^ ((3 * k + 6) / 2)) ^ 2 ≤ 2 ^ (2 * k) * p ^ Nat.log p n :=
      Nat.mul_le_mul_left _ (le_trans hsq hpow)
    have hlt : 2 ^ (2 * k) * p ^ Nat.log p n < (2 ^ (2 * k) + 1) * p ^ Nat.log p n := by
      have hp_pow_pos : 0 < p ^ Nat.log p n := Nat.pow_pos hp_prime.pos
      nlinarith
    omega
  have hlog1 : Nat.log p n = 1 := by omega
  have hn_lt_p2 : n < p ^ 2 := by
    have h := Nat.lt_pow_succ_log_self hp_prime.one_lt n
    simpa [hlog1] using h
  have hq_lo : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hp_prime.ne_zero
  have hq_hi : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by omega) p
  have hq1 : j / 2 ≤ Nat.log 2 p := by
    have h1 : p ^ 2 < (2 ^ (Nat.log 2 p + 1)) ^ 2 := Nat.pow_lt_pow_left hq_hi (by omega)
    rw [← pow_mul] at h1
    have h2 : 2 ^ j < 2 ^ ((Nat.log 2 p + 1) * 2) := lt_of_le_of_lt hn_lo (lt_trans hn_lt_p2 h1)
    have h3 : j < (Nat.log 2 p + 1) * 2 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2
    omega
  have hd_gt : 2 ^ (2 * k) < n / p := by simpa [hlog1] using hd_hi
  have hq2 : Nat.log 2 p ≤ j - 2 * k := by
    have h1a : (2 ^ (2 * k) + 1) * p ≤ n :=
      le_trans (Nat.mul_le_mul_right _ hd_gt) (Nat.div_mul_le_self n p)
    have h1 : 2 ^ (2 * k) * p < n := by
      have hp_pos : 0 < p := hp_prime.pos
      nlinarith
    have h2 : 2 ^ (2 * k + Nat.log 2 p) < 2 ^ (j + 1) := by
      rw [pow_add]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hq_lo) (lt_trans h1 hn_hi)
    have h3 : 2 * k + Nat.log 2 p < j + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2
    omega
  have hd1 : 1 ≤ n / p := Nat.div_pos hp_le hp_prime.pos
  have hdp : n / p < p := (Nat.div_lt_iff_lt_mul hp_prime.pos).mpr (by simpa [sq] using hn_lt_p2)
  have hd_ub : n / p < 2 ^ (j + 1 - Nat.log 2 p) := by
    have h1 : n / p * 2 ^ Nat.log 2 p < 2 ^ (j + 1 - Nat.log 2 p) * 2 ^ Nat.log 2 p := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
      exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ hq_lo) (Nat.div_mul_le_self n p)) hn_hi
    exact Nat.lt_of_mul_lt_mul_right h1
  have hzmod : (∑ r ∈ Finset.Icc 1 (n / p), (r : ZMod p)⁻¹) = 0 := by
    have hlead := (c2_prime_dvd_harmA_iff_leading_digit hp_prime hn1).mp hp_dvd
    rw [hlog1, pow_one] at hlead
    exact (c3_prime_dvd_harmA_iff_zmod_sum hp_prime hd1 hdp).mp hlead
  exact ⟨hlog1, hq1, hq2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hd1, hd_ub⟩, hdp, hzmod⟩⟩

private lemma c15_region3_sum_le {j k : ℕ} (hj : 30 ≤ j) (hk : k = j / 5) :
    ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
        (fun p => 2 ^ ((3 * k + 6) / 2) ≤ p ∧ 2 ^ (2 * k) < n / p ^ Nat.log p n)).card
      ≤ 768 * 2 ^ (j + 2 * k) := by
  let f : ℕ → Finset ℕ := fun n =>
    (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
      ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
      (fun p => 2 ^ ((3 * k + 6) / 2) ≤ p ∧ 2 ^ (2 * k) < n / p ^ Nat.log p n)
  change ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (f n).card ≤ 768 * 2 ^ (j + 2 * k)
  have hstep1 :
      ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (f n).card ≤
      ∑ q ∈ Finset.Icc (j / 2) (j - 2 * k),
        ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
          ((f n).filter (fun p => Nat.log 2 p = q)).card := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun n hn => ?_
    have hsub : f n ⊆ (Finset.Icc (j / 2) (j - 2 * k)).biUnion
        (fun q => (f n).filter (fun p => Nat.log 2 p = q)) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpar := c15_region3_mem_params hj hk hn hp'.1 hp'.2.1 hp'.2.2
      exact Finset.mem_biUnion.mpr
        ⟨Nat.log 2 p, Finset.mem_Icc.mpr ⟨hpar.2.1, hpar.2.2.1⟩, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hstep2 :
      ∀ q ∈ Finset.Icc (j / 2) (j - 2 * k),
        ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
          ((f n).filter (fun p => Nat.log 2 p = q)).card ≤
        48 * 2 ^ j * 2 ^ (2 * (q / 3)) := by
    intro q hq
    have hq1 : j / 2 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq2 : q ≤ j - 2 * k := (Finset.mem_Icc.mp hq).2
    let Pq : Finset ℕ := (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime
    have hswap :
        ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
          ((f n).filter (fun p => Nat.log 2 p = q)).card ≤
        ∑ p ∈ Pq, ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => p ∈ f n)).card := by
      calc ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
              ((f n).filter (fun p => Nat.log 2 p = q)).card
          ≤ ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
              ∑ p ∈ Pq, if p ∈ f n then 1 else 0 := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [← Finset.card_filter]
            refine Finset.card_le_card fun p hp => ?_
            have hp1 := Finset.mem_filter.mp hp
            have hp2 := Finset.mem_filter.mp hp1.1
            have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow j 2 (by omega)) (Finset.mem_Ico.mp hn).1
            have hp_prime : p.Prime := (c13_mem_primeFactors_gcd_harmA_harmL hn1 hp2.1).1
            have hq_lo : 2 ^ q ≤ p := by
              rw [← hp1.2]; exact Nat.pow_log_le_self 2 hp_prime.ne_zero
            have hq_hi : p < 2 ^ (q + 1) := by
              rw [← hp1.2]; exact Nat.lt_pow_succ_log_self (by omega) p
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_lo, hq_hi⟩, hp_prime⟩, hp1.1⟩
        _ = ∑ p ∈ Pq, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), if p ∈ f n then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ p ∈ Pq, ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => p ∈ f n)).card := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.card_filter]
    have hper_p :
        ∀ p ∈ Pq,
          ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => p ∈ f n)).card ≤
          2 ^ (q + 1) * ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter
            (fun d => d < p ∧ ∑ r ∈ Finset.Icc 1 d, (r : ZMod p)⁻¹ = 0)).card := by
      intro p hp
      have hp_ico := (Finset.mem_filter.mp hp).1
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hp_lo : 2 ^ q ≤ p := (Finset.mem_Ico.mp hp_ico).1
      have hp_hi : p < 2 ^ (q + 1) := (Finset.mem_Ico.mp hp_ico).2
      have hlogp : Nat.log 2 p = q :=
        le_antisymm
          (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) hp_prime.ne_zero).mpr hp_hi))
          (Nat.le_log_of_pow_le (by omega) hp_lo)
      let Zp := (Finset.Ico 1 (2 ^ (j + 1 - q))).filter
        (fun d => d < p ∧ ∑ r ∈ Finset.Icc 1 d, (r : ZMod p)⁻¹ = 0)
      have hsub : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => p ∈ f n) ⊆
          Zp.biUnion (fun d => Finset.Ico (d * p) ((d + 1) * p)) := by
        intro n hn
        have hn1 := Finset.mem_filter.mp hn
        have hfn := Finset.mem_filter.mp hn1.2
        have hpar := c15_region3_mem_params hj hk hn1.1 hfn.1 hfn.2.1 hfn.2.2
        have hd_mem : n / p ∈ Zp := by simpa [Zp, hlogp] using hpar.2.2.2
        have hn_lo' : (n / p) * p ≤ n := Nat.div_mul_le_self n p
        have hn_hi' : n < (n / p + 1) * p := by
          have hdm := Nat.div_add_mod n p
          have hml := Nat.mod_lt n hp_prime.pos
          nlinarith
        exact Finset.mem_biUnion.mpr ⟨n / p, hd_mem, Finset.mem_Ico.mpr ⟨hn_lo', hn_hi'⟩⟩
      calc ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => p ∈ f n)).card
          ≤ (Zp.biUnion (fun d => Finset.Ico (d * p) ((d + 1) * p))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ d ∈ Zp, (Finset.Ico (d * p) ((d + 1) * p)).card := Finset.card_biUnion_le
        _ = ∑ _d ∈ Zp, p := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]
        _ = Zp.card * p := by simp
        _ ≤ Zp.card * 2 ^ (q + 1) := Nat.mul_le_mul_left _ (le_of_lt hp_hi)
        _ = 2 ^ (q + 1) * Zp.card := mul_comm _ _
    have hsum_p :
        ∑ p ∈ Pq, ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => p ∈ f n)).card ≤
        2 ^ (q + 1) * (12 * 2 ^ (j + 1 - q) * (2 ^ (q / 3)) ^ 2) := by
      calc ∑ p ∈ Pq, ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => p ∈ f n)).card
          ≤ ∑ p ∈ Pq, 2 ^ (q + 1) * ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter
              (fun d => d < p ∧ ∑ r ∈ Finset.Icc 1 d, (r : ZMod p)⁻¹ = 0)).card :=
            Finset.sum_le_sum hper_p
        _ = 2 ^ (q + 1) * ∑ p ∈ Pq, ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter
              (fun d => d < p ∧ ∑ r ∈ Finset.Icc 1 d, (r : ZMod p)⁻¹ = 0)).card := by
            rw [← Finset.mul_sum]
        _ ≤ 2 ^ (q + 1) * (12 * 2 ^ (j + 1 - q) * (2 ^ (q / 3)) ^ 2) :=
            Nat.mul_le_mul_left _ (c13_dyadic_block_zp_sum_le hj hk hq1 hq2)
    have hident :
        2 ^ (q + 1) * (12 * 2 ^ (j + 1 - q) * (2 ^ (q / 3)) ^ 2) =
        48 * 2 ^ j * 2 ^ (2 * (q / 3)) := by
      have hq_le_j : q ≤ j + 1 := by omega
      have h1 : 2 ^ (q + 1) * 2 ^ (j + 1 - q) = 4 * 2 ^ j := by
        rw [← pow_add]
        have heq : q + 1 + (j + 1 - q) = j + 2 := by omega
        rw [heq, pow_add]
        ring
      have h2 : (2 ^ (q / 3)) ^ 2 = 2 ^ (2 * (q / 3)) := by
        rw [← pow_mul, mul_comm]
      calc 2 ^ (q + 1) * (12 * 2 ^ (j + 1 - q) * (2 ^ (q / 3)) ^ 2)
          = 12 * (2 ^ (q + 1) * 2 ^ (j + 1 - q)) * (2 ^ (q / 3)) ^ 2 := by ring
        _ = 12 * (4 * 2 ^ j) * 2 ^ (2 * (q / 3)) := by rw [h1, h2]
        _ = 48 * 2 ^ j * 2 ^ (2 * (q / 3)) := by ring
    exact le_trans hswap (hident ▸ hsum_p)
  let M : ℕ := (j - 2 * k) / 3
  have hsub_q : Finset.Icc (j / 2) (j - 2 * k) ⊆ Finset.range (3 * (M + 1)) := by
    intro q hq
    have hq2 : q ≤ j - 2 * k := (Finset.mem_Icc.mp hq).2
    exact Finset.mem_range.mpr (by omega)
  have hM_le : M + 1 ≤ k + 2 := by omega
  have hpow4 : 4 ^ (M + 1) ≤ 16 * 2 ^ (2 * k) := by
    have h1 : 4 ^ (M + 1) ≤ 4 ^ (k + 2) := Nat.pow_le_pow_right (by omega) hM_le
    have h2 : 4 ^ (k + 2) = 16 * 2 ^ (2 * k) := by
      have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h4, ← pow_mul]
      have hexp : 2 * (k + 2) = 2 * k + 4 := by omega
      rw [hexp, pow_add]
      ring
    omega
  calc ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (f n).card
      ≤ ∑ q ∈ Finset.Icc (j / 2) (j - 2 * k),
          ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            ((f n).filter (fun p => Nat.log 2 p = q)).card := hstep1
    _ ≤ ∑ q ∈ Finset.Icc (j / 2) (j - 2 * k), (48 * 2 ^ j * 2 ^ (2 * (q / 3))) :=
        Finset.sum_le_sum hstep2
    _ = 48 * 2 ^ j * ∑ q ∈ Finset.Icc (j / 2) (j - 2 * k), 2 ^ (2 * (q / 3)) := by
        rw [← Finset.mul_sum]
    _ ≤ 48 * 2 ^ j * ∑ q ∈ Finset.range (3 * (M + 1)), 2 ^ (2 * (q / 3)) :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hsub_q)
    _ ≤ 48 * 2 ^ j * 4 ^ (M + 1) :=
        Nat.mul_le_mul_left _ (c13_sum_four_pow_div3_le M)
    _ ≤ 48 * 2 ^ j * (16 * 2 ^ (2 * k)) :=
        Nat.mul_le_mul_left _ hpow4
    _ = 768 * 2 ^ (j + 2 * k) := by
        rw [pow_add]; ring

private theorem c15_dyadic_sum_omega_gcd_two_fifths_le {j : ℕ} (hj : 30 ≤ j) :
    ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.card
      ≤ 800 * 2 ^ (j + 2 * (j / 5)) := by
  set k : ℕ := j / 5 with hk_def
  have hk : k = j / 5 := rfl
  have hsplit :
      ∀ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.card ≤
        ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
          (fun p => p < 2 ^ ((3 * k + 6) / 2))).card +
        ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
          (fun p => 2 ^ ((3 * k + 6) / 2) ≤ p ∧ n / p ^ Nat.log p n ≤ 2 ^ (2 * k))).card +
        ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
          (fun p => 2 ^ ((3 * k + 6) / 2) ≤ p ∧ 2 ^ (2 * k) < n / p ^ Nat.log p n)).card := by
    intro n _hn
    let S := (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
      ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors
    let S1 := S.filter (fun p => p < 2 ^ ((3 * k + 6) / 2))
    let S2 := S.filter (fun p => 2 ^ ((3 * k + 6) / 2) ≤ p ∧ n / p ^ Nat.log p n ≤ 2 ^ (2 * k))
    let S3 := S.filter (fun p => 2 ^ ((3 * k + 6) / 2) ≤ p ∧ 2 ^ (2 * k) < n / p ^ Nat.log p n)
    have hsub : S ⊆ (S1 ∪ S2) ∪ S3 := by
      intro p hp
      by_cases h1 : p < 2 ^ ((3 * k + 6) / 2)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩))
      · have h1' : 2 ^ ((3 * k + 6) / 2) ≤ p := by omega
        by_cases h2 : n / p ^ Nat.log p n ≤ 2 ^ (2 * k)
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1', h2⟩))
        · have h2' : 2 ^ (2 * k) < n / p ^ Nat.log p n := by omega
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1', h2'⟩)
    calc S.card ≤ ((S1 ∪ S2) ∪ S3).card := Finset.card_le_card hsub
      _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
      _ ≤ (S1.card + S2.card) + S3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have h1 := c13_region1_sum_le hj hk
  have h2 := c13_region2_sum_le hj hk
  have h3 := c15_region3_sum_le hj hk
  have hsum :
      ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.card ≤
      2 ^ (j + 2 * k) + 2 * 2 ^ (j + 2 * k) + 768 * 2 ^ (j + 2 * k) := by
    calc ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
              ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.card
        ≤ ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            (((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
              ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
              (fun p => p < 2 ^ ((3 * k + 6) / 2))).card +
            ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
              ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
              (fun p => 2 ^ ((3 * k + 6) / 2) ≤ p ∧ n / p ^ Nat.log p n ≤ 2 ^ (2 * k))).card +
            ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
              ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
              (fun p => 2 ^ ((3 * k + 6) / 2) ≤ p ∧ 2 ^ (2 * k) < n / p ^ Nat.log p n)).card) :=
          Finset.sum_le_sum hsplit
      _ = (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
              ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
              (fun p => p < 2 ^ ((3 * k + 6) / 2))).card) +
          (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
              ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
              (fun p => 2 ^ ((3 * k + 6) / 2) ≤ p ∧ n / p ^ Nat.log p n ≤ 2 ^ (2 * k))).card) +
          (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            ((Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
              ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.filter
              (fun p => 2 ^ ((3 * k + 6) / 2) ≤ p ∧ 2 ^ (2 * k) < n / p ^ Nat.log p n)).card) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ 2 ^ (j + 2 * k) + 2 * 2 ^ (j + 2 * k) + 768 * 2 ^ (j + 2 * k) := by omega
  omega

private lemma c16_toy_unique_max_prime_pow_dvd {n p q : ℕ} (_hn : 1 ≤ n) (hp : p.Prime) (hq : q.Prime)
    (hpn : p ≤ n) (hqn : q ≤ n)
    (hdp : p ^ Nat.log p n ∣ n + 1) (hdq : q ^ Nat.log q n ∣ n + 1) : p = q := by
  by_contra hneq
  set A := p ^ Nat.log p n
  set B := q ^ Nat.log q n
  have hlogp : 1 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpn)
  have hlogq : 1 ≤ Nat.log q n := Nat.le_log_of_pow_le hq.one_lt (by simpa using hqn)
  have hpA : p ≤ A := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ Nat.log p n := Nat.pow_le_pow_right hp.pos hlogp
  have hqB : q ≤ B := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ Nat.log q n := Nat.pow_le_pow_right hq.pos hlogq
  have hcop : Nat.Coprime A B := ((Nat.coprime_primes hp hq).mpr hneq).pow _ _
  have hAB_le : A * B ≤ n + 1 :=
    Nat.le_of_dvd (Nat.succ_pos n) (hcop.mul_dvd_of_dvd_of_dvd hdp hdq)
  have hlt_p : n < A * p := by
    have h := Nat.lt_pow_succ_log_self hp.one_lt n
    simpa only [A, pow_succ] using h
  have hlt_q : n < B * q := by
    have h := Nat.lt_pow_succ_log_self hq.one_lt n
    simpa only [B, pow_succ] using h
  have hne_p : n + 1 ≠ A * p := by
    intro heq
    have hq_dvd : q ∣ p ^ (Nat.log p n + 1) := by
      have hqB_dvd : q ∣ B := dvd_pow_self q (by omega)
      have h1 : q ∣ A * p := heq ▸ dvd_trans hqB_dvd hdq
      simpa only [A, pow_succ] using h1
    exact hneq (((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd)).symm)
  have hne_q : n + 1 ≠ B * q := by
    intro heq
    have hp_dvd : p ∣ q ^ (Nat.log q n + 1) := by
      have hpA_dvd : p ∣ A := dvd_pow_self p (by omega)
      have h1 : p ∣ B * q := heq ▸ dvd_trans hpA_dvd hdp
      simpa only [B, pow_succ] using h1
    exact hneq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hp_dvd))
  have hB_lt_p : B < p := by
    have h1 : A * B < A * p := by omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hA_lt_q : A < q := by
    have h1 : B * A < B * q := by
      rw [mul_comm]
      omega
    exact Nat.lt_of_mul_lt_mul_left h1
  omega

private lemma c16_mem_primeFactors_gcd_iff {n p : ℕ} (hn : 1 ≤ n) :
    p ∈ (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
      ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors ↔
      p.Prime ∧ p ≤ n ∧ p ∣ ∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i := by
  constructor
  · exact c13_mem_primeFactors_gcd_harmA_harmL hn
  · rintro ⟨hp, hpn, hpdvd⟩
    have hL : p ∣ (Finset.Icc 1 n).lcm (fun x => x) := by
      have h1 := (c2_prime_pow_dvd_harmL_iff (n := n) hp (le_refl 1)).mpr (by simpa using hpn)
      simpa using h1
    have hA_pos : 0 < ∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i :=
      (c13_harmA_pos_and_le_two_pow hn).1
    have hgcd_ne : Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x)) ≠ 0 := by
      intro h
      have h0 := (Nat.gcd_eq_zero_iff.mp h).1
      omega
    exact Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_gcd hpdvd hL, hgcd_ne⟩

private lemma c16_mem_symmDiff_primeFactors_gcd {n p : ℕ} (hn : 1 ≤ n)
    (hp_sd : p ∈ symmDiff
      (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors
      (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + 1), (Finset.Icc 1 (n + 1)).lcm (fun x => x) / i)
        ((Finset.Icc 1 (n + 1)).lcm (fun x => x))).primeFactors) :
    p.Prime ∧ p ≤ n ∧ p ^ Nat.log p n ∣ n + 1 := by
  rw [Finset.mem_symmDiff] at hp_sd
  have hpn_and_prime : p.Prime ∧ p ≤ n := by
    rcases hp_sd with ⟨h1, _⟩ | ⟨h2, _⟩
    · have h := (c16_mem_primeFactors_gcd_iff hn).mp h1
      exact ⟨h.1, h.2.1⟩
    · have h := (c16_mem_primeFactors_gcd_iff (by omega : 1 ≤ n + 1)).mp h2
      refine ⟨h.1, ?_⟩
      by_contra hgt
      have hpeq : p = n + 1 := by omega
      have hlead := (c2_prime_dvd_harmA_iff_leading_digit h.1 (by omega : 1 ≤ n + 1)).mp h.2.2
      have hlogp : Nat.log p p = 1 := by
        have h1 : Nat.log p (p ^ 1) = 1 := Nat.log_pow h.1.one_lt 1
        simpa only [pow_one] using h1
      have hdiv1 : (n + 1) / p ^ Nat.log p (n + 1) = 1 := by
        rw [← hpeq, hlogp, pow_one, Nat.div_self h.1.pos]
      rw [hdiv1] at hlead
      have hsum1 : ∑ k ∈ Finset.Icc 1 1, (Finset.Icc 1 1).lcm (fun x => x) / k = 1 := by decide
      rw [hsum1] at hlead
      exact h.1.not_dvd_one hlead
  refine ⟨hpn_and_prime.1, hpn_and_prime.2, ?_⟩
  have hp := hpn_and_prime.1
  have hpn := hpn_and_prime.2
  by_contra hndvd
  set e := Nat.log p n
  have hpe_le : p ^ e ≤ n := Nat.pow_log_le_self p (by omega)
  have hlt_pe1 : n < p ^ (e + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
  have hsucc_lt : n + 1 < p ^ (e + 1) := by
    by_contra hge
    have heq : n + 1 = p ^ (e + 1) := by omega
    apply hndvd
    rw [heq, pow_succ]
    exact dvd_mul_right (p ^ e) p
  have hlog_eq : Nat.log p (n + 1) = e := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hsucc_lt)
    · exact Nat.le_log_of_pow_le hp.one_lt (by omega)
  have hm_pos : 0 < p ^ e := pow_pos hp.pos e
  have hmod_lt : n % p ^ e + 1 < p ^ e := by
    have hlt := Nat.mod_lt n hm_pos
    by_contra hge
    have hmeq : n % p ^ e + 1 = p ^ e := by omega
    apply hndvd
    refine ⟨n / p ^ e + 1, ?_⟩
    have hdm := Nat.div_add_mod n (p ^ e)
    rw [mul_add, mul_one]
    omega
  have hdiv_eq : (n + 1) / p ^ e = n / p ^ e := by
    have hdm := Nat.div_add_mod n (p ^ e)
    have hrew : n + 1 = p ^ e * (n / p ^ e) + (n % p ^ e + 1) := by omega
    rw [hrew, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hmod_lt, add_zero]
  have hiff_dvd :
      (p ∣ ∑ i ∈ Finset.Icc 1 (n + 1), (Finset.Icc 1 (n + 1)).lcm (fun x => x) / i) ↔
      (p ∣ ∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i) := by
    rw [c2_prime_dvd_harmA_iff_leading_digit hp (by omega : 1 ≤ n + 1),
        c2_prime_dvd_harmA_iff_leading_digit hp hn, hlog_eq, hdiv_eq]
  have hiff_mem :
      p ∈ (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + 1), (Finset.Icc 1 (n + 1)).lcm (fun x => x) / i)
        ((Finset.Icc 1 (n + 1)).lcm (fun x => x))).primeFactors ↔
      p ∈ (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors := by
    rw [c16_mem_primeFactors_gcd_iff (by omega : 1 ≤ n + 1), c16_mem_primeFactors_gcd_iff hn]
    exact ⟨fun h => ⟨h.1, hpn, hiff_dvd.mp h.2.2⟩,
           fun h => ⟨h.1, by omega, hiff_dvd.mpr h.2.2⟩⟩
  rcases hp_sd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (hiff_mem.mpr h1)
  · exact h2 (hiff_mem.mp h1)

private theorem c16_symmDiff_primeFactors_gcd_card_le_one {n : ℕ} (hn : 1 ≤ n) :
    (symmDiff
      (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors
      (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + 1), (Finset.Icc 1 (n + 1)).lcm (fun x => x) / i)
        ((Finset.Icc 1 (n + 1)).lcm (fun x => x))).primeFactors).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro p hp q hq
  have hp' := c16_mem_symmDiff_primeFactors_gcd hn hp
  have hq' := c16_mem_symmDiff_primeFactors_gcd hn hq
  exact c16_toy_unique_max_prime_pow_dvd hn hp'.1 hq'.1 hp'.2.1 hq'.2.1 hp'.2.2 hq'.2.2

private lemma c17_bernoulli_nat (Q b : ℕ) : Q ^ b * (Q + b) ≤ (Q + 1) ^ b * Q := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hstep : Q * (Q + (b + 1)) ≤ (Q + b) * (Q + 1) := by
      have h : (Q + b) * (Q + 1) = Q * (Q + (b + 1)) + b := by ring
      omega
    calc
      Q ^ (b + 1) * (Q + (b + 1))
          = Q ^ b * (Q * (Q + (b + 1))) := by ring
      _ ≤ Q ^ b * ((Q + b) * (Q + 1)) := Nat.mul_le_mul_left (Q ^ b) hstep
      _ = (Q ^ b * (Q + b)) * (Q + 1) := by ring
      _ ≤ ((Q + 1) ^ b * Q) * (Q + 1) := Nat.mul_le_mul_right (Q + 1) ih
      _ = (Q + 1) ^ (b + 1) * Q := by ring

private lemma c17_bucket_ratio_of_same_bucket {Q b p p0 a1 a2 e0 X1 : ℕ}
    (hQ : 1 ≤ Q) (hp : 1 ≤ p) (hX1 : 1 ≤ X1) (ha : a1 ≤ a2)
    (hlo1 : (Q + 1) ^ b * p ^ a1 ≤ Q ^ b * X1)
    (hhi1 : Q ^ (b + 1) * X1 < (Q + 1) ^ (b + 1) * p ^ a1)
    (hlo2 : (Q + 1) ^ b * p ^ a2 ≤ Q ^ b * (X1 * p0 ^ e0))
    (hhi2 : Q ^ (b + 1) * (X1 * p0 ^ e0) < (Q + 1) ^ (b + 1) * p ^ a2) :
    Q * p0 ^ e0 < (Q + 1) * p ^ (a2 - a1) ∧ Q * p ^ (a2 - a1) < (Q + 1) * p0 ^ e0 := by
  have hQ0 : 0 < Q := by omega
  have hp0 : 0 < p := by omega
  have hX0 : 0 < X1 := by omega
  have hpa : p ^ a2 = p ^ a1 * p ^ (a2 - a1) := by
    rw [← pow_add, Nat.add_sub_of_le ha]
  rw [hpa] at hlo2 hhi2
  have hC : 0 < Q ^ b * (Q + 1) ^ b * X1 * p ^ a1 := by positivity
  constructor
  · have hmul1 : (Q + 1) ^ b * p ^ a1 * (Q ^ (b + 1) * (X1 * p0 ^ e0))
        < (Q + 1) ^ b * p ^ a1 * ((Q + 1) ^ (b + 1) * (p ^ a1 * p ^ (a2 - a1))) :=
      Nat.mul_lt_mul_of_pos_left hhi2 (by positivity)
    have hmul2 : (Q + 1) ^ b * p ^ a1 * ((Q + 1) ^ (b + 1) * (p ^ a1 * p ^ (a2 - a1)))
        ≤ Q ^ b * X1 * ((Q + 1) ^ (b + 1) * (p ^ a1 * p ^ (a2 - a1))) :=
      Nat.mul_le_mul_right _ hlo1
    have hlt := lt_of_lt_of_le hmul1 hmul2
    have hlt' : Q ^ b * (Q + 1) ^ b * X1 * p ^ a1 * (Q * p0 ^ e0)
        < Q ^ b * (Q + 1) ^ b * X1 * p ^ a1 * ((Q + 1) * p ^ (a2 - a1)) := by
      convert hlt using 1 <;> ring
    exact Nat.lt_of_mul_lt_mul_left hlt'
  · have hmul1 : (Q + 1) ^ b * (p ^ a1 * p ^ (a2 - a1)) * (Q ^ (b + 1) * X1)
        < (Q + 1) ^ b * (p ^ a1 * p ^ (a2 - a1)) * ((Q + 1) ^ (b + 1) * p ^ a1) :=
      Nat.mul_lt_mul_of_pos_left hhi1 (by positivity)
    have hmul2 : (Q + 1) ^ b * (p ^ a1 * p ^ (a2 - a1)) * ((Q + 1) ^ (b + 1) * p ^ a1)
        ≤ Q ^ b * (X1 * p0 ^ e0) * ((Q + 1) ^ (b + 1) * p ^ a1) :=
      Nat.mul_le_mul_right _ hlo2
    have hlt := lt_of_lt_of_le hmul1 hmul2
    have hlt' : Q ^ b * (Q + 1) ^ b * X1 * p ^ a1 * (Q * p ^ (a2 - a1))
        < Q ^ b * (Q + 1) ^ b * X1 * p ^ a1 * ((Q + 1) * p0 ^ e0) := by
      convert hlt using 1 <;> ring
    exact Nat.lt_of_mul_lt_mul_left hlt'

private lemma c17_log_eq_log_two_pow_of_pow_log_dvd_succ {j n p : ℕ}
    (hn : n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1))) (hp : 2 ≤ p)
    (hdvd : p ^ Nat.log p n ∣ n + 1) :
    Nat.log p n = Nat.log p (2 ^ j) := by
  have hlo : 2 ^ j ≤ n := (Finset.mem_Ico.mp hn).1
  have hhi : n < 2 ^ (j + 1) := (Finset.mem_Ico.mp hn).2
  have hge : Nat.log p (2 ^ j) ≤ Nat.log p n := Nat.log_mono_right hlo
  by_contra hne
  have hgt : Nat.log p (2 ^ j) + 1 ≤ Nat.log p n := by omega
  have hpow_ge : p ^ (Nat.log p (2 ^ j) + 1) ≤ p ^ Nat.log p n :=
    Nat.pow_le_pow_right (by omega) hgt
  have h2j_lt : 2 ^ j < p ^ (Nat.log p (2 ^ j) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (2 ^ j)
  have h2j_lt2 : 2 ^ j < p ^ Nat.log p n := lt_of_lt_of_le h2j_lt hpow_ge
  have hn0 : n ≠ 0 := by
    have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
    omega
  have hpe_le_n : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p hn0
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hk1 : k ≤ 1 := by omega
    have hmul : p ^ Nat.log p n * k ≤ p ^ Nat.log p n * 1 :=
      Nat.mul_le_mul_left _ hk1
    omega
  have h2pe : 2 * p ^ Nat.log p n ≤ n + 1 := by
    calc
      2 * p ^ Nat.log p n = p ^ Nat.log p n * 2 := by ring
      _ ≤ p ^ Nat.log p n * k := Nat.mul_le_mul_left _ hk2
      _ = n + 1 := hk.symm
  have hsucc_le : n + 1 ≤ 2 * 2 ^ j := by
    have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    omega
  omega

private lemma c17_sq_le_two_pow_of_log_ge_two_dvd_succ {j n p : ℕ}
    (hn : n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1))) (hp : 2 ≤ p)
    (he : 2 ≤ Nat.log p n) (hdvd : p ^ Nat.log p n ∣ n + 1) :
    p ^ 2 ≤ 2 ^ j := by
  have hlo : 2 ^ j ≤ n := (Finset.mem_Ico.mp hn).1
  have hhi : n < 2 ^ (j + 1) := (Finset.mem_Ico.mp hn).2
  have hn0 : n ≠ 0 := by
    have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
    omega
  have hpe_le_n : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p hn0
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hk1 : k ≤ 1 := by omega
    have hmul : p ^ Nat.log p n * k ≤ p ^ Nat.log p n * 1 :=
      Nat.mul_le_mul_left _ hk1
    omega
  have hp2_le : p ^ 2 ≤ p ^ Nat.log p n := Nat.pow_le_pow_right (by omega) he
  have h2pe : 2 * p ^ 2 ≤ n + 1 := by
    calc
      2 * p ^ 2 ≤ 2 * p ^ Nat.log p n := Nat.mul_le_mul_left 2 hp2_le
      _ = p ^ Nat.log p n * 2 := by ring
      _ ≤ p ^ Nat.log p n * k := Nat.mul_le_mul_left _ hk2
      _ = n + 1 := hk.symm
  have hsucc_le : n + 1 ≤ 2 * 2 ^ j := by
    have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    omega
  omega

private lemma c17_div_sq_le_sub_div {A p : ℕ} (hp : 2 ≤ p) :
    A / p ^ 2 ≤ A / (p - 1) - A / p := by
  have hpm1_pos : 0 < p - 1 := by omega
  have hp_pos : 0 < p := by omega
  have hd_pos : 0 < p * (p - 1) := Nat.mul_pos hp_pos hpm1_pos
  have hd_le : p * (p - 1) ≤ p ^ 2 := by
    have : p ^ 2 = p * p := by ring
    rw [this]
    exact Nat.mul_le_mul_left p (by omega)
  have h1 : A / p ^ 2 ≤ A / (p * (p - 1)) := Nat.div_le_div_left hd_le hd_pos
  set k := A / (p * (p - 1))
  set r := A % (p * (p - 1))
  have hA : A = p * (p - 1) * k + r := (Nat.div_add_mod A (p * (p - 1))).symm
  have hdiv1 : A / (p - 1) = p * k + r / (p - 1) := by
    have hmul : A = (p - 1) * (p * k) + r := by
      calc
        A = p * (p - 1) * k + r := hA
        _ = (p - 1) * (p * k) + r := by ring
    rw [hmul, Nat.mul_add_div hpm1_pos]
  have hdiv2 : A / p = (p - 1) * k + r / p := by
    have hmul : A = p * ((p - 1) * k) + r := by
      calc
        A = p * (p - 1) * k + r := hA
        _ = p * ((p - 1) * k) + r := by ring
    rw [hmul, Nat.mul_add_div hp_pos]
  have hr : r / p ≤ r / (p - 1) := Nat.div_le_div_left (by omega) hpm1_pos
  have hpk : (p - 1) * k + k = p * k := by
    have : (p - 1) + 1 = p := by omega
    calc
      (p - 1) * k + k = ((p - 1) + 1) * k := by ring
      _ = p * k := by rw [this]
  have h2 : k ≤ A / (p - 1) - A / p := by
    rw [hdiv1, hdiv2]
    omega
  exact le_trans h1 h2

private lemma c17_sum_Ioc_div_sq_le (A P1 P2 : ℕ) (hP1 : 1 ≤ P1) :
    ∑ p ∈ Finset.Ioc P1 P2, A / p ^ 2 ≤ A / P1 := by
  by_cases hle : P1 ≤ P2
  · have hstep : ∑ p ∈ Finset.Ioc P1 P2, A / p ^ 2 ≤
        ∑ p ∈ Finset.Ioc P1 P2, (A / (p - 1) - A / p) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp1 : P1 < p := (Finset.mem_Ioc.mp hp).1
      exact c17_div_sq_le_sub_div (by omega)
    have htel : ∀ m, P1 ≤ m → ∑ p ∈ Finset.Ioc P1 m, (A / (p - 1) - A / p) = A / P1 - A / m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIoc : Finset.Ioc P1 (m + 1) = insert (m + 1) (Finset.Ioc P1 m) := by
          ext x
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have hnot : m + 1 ∉ Finset.Ioc P1 m := by simp
        rw [hIoc, Finset.sum_insert hnot, ih]
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]
        have hmono1 : A / m ≤ A / P1 := Nat.div_le_div_left hm (by omega)
        have hmono2 : A / (m + 1) ≤ A / m := Nat.div_le_div_left (Nat.le_succ m) (by omega)
        omega
    calc
      ∑ p ∈ Finset.Ioc P1 P2, A / p ^ 2
          ≤ ∑ p ∈ Finset.Ioc P1 P2, (A / (p - 1) - A / p) := hstep
      _ = A / P1 - A / P2 := htel P2 hle
      _ ≤ A / P1 := Nat.sub_le _ _
  · have hemp : Finset.Ioc P1 P2 = ∅ := by
      ext x
      simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.sum_empty]
    exact Nat.zero_le _

private lemma c17_card_filter_dvd_succ_Ico_le (A d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Ico A (2 * A)).filter (fun n => d ∣ n + 1)).card ≤ A / d + 1 := by
  set S := (Finset.Ico A (2 * A)).filter (fun n => d ∣ n + 1)
  have hsub : S ⊆ (Finset.Ioc (A / d) ((2 * A) / d)).image (fun k => k * d - 1) := by
    intro n hn
    have hn_ico := (Finset.mem_filter.mp hn).1
    have hdvd := (Finset.mem_filter.mp hn).2
    have hlo : A ≤ n := (Finset.mem_Ico.mp hn_ico).1
    have hhi : n < 2 * A := (Finset.mem_Ico.mp hn_ico).2
    obtain ⟨k, hk⟩ := hdvd
    refine Finset.mem_image.mpr ⟨k, ?_, ?_⟩
    · refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
      · have hgt : A < k * d := by linarith
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
      · have hle : k * d ≤ 2 * A := by linarith
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    · rw [mul_comm]
      omega
  have hcard1 : S.card ≤ (Finset.Ioc (A / d) ((2 * A) / d)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_image_le
  rw [Nat.card_Ioc] at hcard1
  have hdiv : (2 * A) / d ≤ 2 * (A / d) + 1 := by
    have hmod : A % d < d := Nat.mod_lt A (by omega)
    have hEq : A = d * (A / d) + A % d := (Nat.div_add_mod A d).symm
    have hlt : 2 * A < d * (2 * (A / d) + 2) := by nlinarith
    have hdiv_lt : (2 * A) / d < 2 * (A / d) + 2 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
    omega
  omega

private lemma c18_sum_Icc_two_pow_sub_le {j u v : ℕ} (hv : v ≤ j) :
    ∑ t ∈ Finset.Icc u v, 2 ^ (j - t) ≤ 2 * 2 ^ (j - u) := by
  by_cases huv : u ≤ v
  · have haux : ∀ n : ℕ, u + n ≤ j →
        (∑ t ∈ Finset.Icc u (u + n), 2 ^ (j - t)) + 2 ^ (j - (u + n)) = 2 * 2 ^ (j - u) := by
      intro n
      induction n with
      | zero =>
        intro _
        simp [two_mul]
      | succ n ih =>
        intro hn
        have hIcc : Finset.Icc u (u + (n + 1)) =
            insert (u + (n + 1)) (Finset.Icc u (u + n)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hpow : 2 ^ (j - (u + (n + 1))) + 2 ^ (j - (u + (n + 1))) = 2 ^ (j - (u + n)) := by
          have hexp : j - (u + n) = (j - (u + (n + 1))) + 1 := by omega
          rw [hexp, pow_succ, mul_two]
        calc (∑ t ∈ Finset.Icc u (u + (n + 1)), 2 ^ (j - t)) + 2 ^ (j - (u + (n + 1)))
            = (2 ^ (j - (u + (n + 1))) + ∑ t ∈ Finset.Icc u (u + n), 2 ^ (j - t)) +
                2 ^ (j - (u + (n + 1))) := by
              rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          _ = (∑ t ∈ Finset.Icc u (u + n), 2 ^ (j - t)) +
                (2 ^ (j - (u + (n + 1))) + 2 ^ (j - (u + (n + 1)))) := by ring
          _ = (∑ t ∈ Finset.Icc u (u + n), 2 ^ (j - t)) + 2 ^ (j - (u + n)) := by rw [hpow]
          _ = 2 * 2 ^ (j - u) := ih (by omega)
    have h := haux (v - u) (by omega)
    have hvu : u + (v - u) = v := by omega
    rw [hvu] at h
    exact le_trans (Nat.le_add_right _ _) h.le
  · have hemp : Finset.Icc u v = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    exact Nat.zero_le _

private lemma c18_sum_Icc_four_pow_le (M : ℕ) :
    ∑ u ∈ Finset.Icc 1 M, 2 ^ (2 * u) ≤ 2 * 2 ^ (2 * M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hpow : 2 ^ (2 * (M + 1)) = 4 * 2 ^ (2 * M) := by
      have : 2 * (M + 1) = 2 * M + 2 := by omega
      rw [this, pow_add]
      ring
    omega

private lemma c18_sum_range_two_pow_sub_div6_le (L : ℕ) :
    ∑ j ∈ Finset.range L, 2 ^ (j - j / 6) ≤ 3 * 2 ^ (L - L / 6) := by
  have h6m : ∀ m : ℕ,
      31 * ∑ j ∈ Finset.range (6 * m), 2 ^ (j - j / 6) ≤ 63 * 2 ^ (5 * m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.range (6 * (m + 1)) =
          Finset.range (6 * m) ∪ Finset.Ico (6 * m) (6 * m + 6) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range (6 * m)) (Finset.Ico (6 * m) (6 * m + 6)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_range] at hx1
        rw [Finset.mem_Ico] at hx2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hblk : ∑ j ∈ Finset.Ico (6 * m) (6 * m + 6), 2 ^ (j - j / 6) =
          63 * 2 ^ (5 * m) := by
        have hbij : ∑ j ∈ Finset.Ico (6 * m) (6 * m + 6), 2 ^ (j - j / 6) =
            ∑ r ∈ Finset.range 6, 2 ^ (5 * m + r) := by
          apply Finset.sum_bij (fun j _ => j - 6 * m)
          · intro j hj
            rw [Finset.mem_Ico] at hj
            rw [Finset.mem_range]
            omega
          · intro j1 hj1 j2 hj2 heq
            rw [Finset.mem_Ico] at hj1 hj2
            omega
          · intro r hr
            rw [Finset.mem_range] at hr
            exact ⟨6 * m + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj
            rw [Finset.mem_Ico] at hj
            have hexp : j - j / 6 = 5 * m + (j - 6 * m) := by omega
            rw [hexp]
        rw [hbij]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_add]
        ring
      rw [hblk]
      have hpow : 2 ^ (5 * (m + 1)) = 32 * 2 ^ (5 * m) := by
        have : 5 * (m + 1) = 5 * m + 5 := by omega
        rw [this, pow_add]
        ring
      rw [hpow]
      omega
  let m := L / 6
  let r := L % 6
  have hL : L = 6 * m + r := (Nat.div_add_mod L 6).symm
  have hr : r < 6 := Nat.mod_lt L (by omega)
  have hsplit : Finset.range L = Finset.range (6 * m) ∪ Finset.Ico (6 * m) L := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (6 * m)) (Finset.Ico (6 * m) L) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_Ico] at hx2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ j ∈ Finset.range (6 * m), 2 ^ (j - j / 6) ≤ 3 * 2 ^ (5 * m) := by
    have := h6m m
    omega
  have htail : ∑ j ∈ Finset.Ico (6 * m) L, 2 ^ (j - j / 6) =
      (∑ i ∈ Finset.range r, 2 ^ i) * 2 ^ (5 * m) := by
    have hbij : ∑ j ∈ Finset.Ico (6 * m) L, 2 ^ (j - j / 6) =
        ∑ i ∈ Finset.range r, 2 ^ (5 * m + i) := by
      apply Finset.sum_bij (fun j _ => j - 6 * m)
      · intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_range]
        omega
      · intro j1 hj1 j2 hj2 heq
        rw [Finset.mem_Ico] at hj1 hj2
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        exact ⟨6 * m + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have hexp : j - j / 6 = 5 * m + (j - 6 * m) := by omega
        rw [hexp]
    rw [hbij, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add, mul_comm]
  have hgeom : (∑ i ∈ Finset.range r, 2 ^ i) + 1 = 2 ^ r := by
    clear h1 htail h6m hsplit hdisj hL hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hexpL : L - L / 6 = 5 * m + r := by omega
  rw [htail, hexpL, pow_add]
  have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
  have hmul1 : (∑ i ∈ Finset.range r, 2 ^ i) * 2 ^ (5 * m) + 2 ^ (5 * m) =
      2 ^ r * 2 ^ (5 * m) := by
    calc (∑ i ∈ Finset.range r, 2 ^ i) * 2 ^ (5 * m) + 2 ^ (5 * m)
        = ((∑ i ∈ Finset.range r, 2 ^ i) + 1) * 2 ^ (5 * m) := by ring
      _ = 2 ^ r * 2 ^ (5 * m) := by rw [hgeom]
  have hmul2 : 2 ^ (5 * m) ≤ 2 ^ (5 * m) * 2 ^ r := Nat.le_mul_of_pos_right _ (by omega)
  have hcomm : 2 ^ r * 2 ^ (5 * m) = 2 ^ (5 * m) * 2 ^ r := mul_comm _ _
  omega

private lemma c19_sum_Icc_two_pow_sub_div3_le {j u v : ℕ} (hv : v ≤ j) :
    ∑ q ∈ Finset.Icc u v, 2 ^ (j - q / 3) ≤ 6 * 2 ^ (j - u / 3) := by
  have hsub : Finset.Icc u v ⊆
      (Finset.Icc (u / 3) (v / 3)).biUnion (fun t => Finset.Ico (3 * t) (3 * t + 3)) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    rw [Finset.mem_biUnion]
    exact ⟨q / 3, Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hq.1, Nat.div_le_div_right hq.2⟩,
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (u / 3) (v / 3) : Set ℕ)
      (fun t => Finset.Ico (3 * t) (3 * t + 3)) := by
    intro t1 _ t2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq1 hq2
    rw [Finset.mem_Ico] at hq1 hq2
    omega
  calc ∑ q ∈ Finset.Icc u v, 2 ^ (j - q / 3)
      ≤ ∑ q ∈ (Finset.Icc (u / 3) (v / 3)).biUnion (fun t => Finset.Ico (3 * t) (3 * t + 3)),
          2 ^ (j - q / 3) :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ t ∈ Finset.Icc (u / 3) (v / 3),
          ∑ q ∈ Finset.Ico (3 * t) (3 * t + 3), 2 ^ (j - q / 3) :=
        Finset.sum_biUnion hdisj
    _ = ∑ t ∈ Finset.Icc (u / 3) (v / 3), 3 * 2 ^ (j - t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have hEq : ∀ q ∈ Finset.Ico (3 * t) (3 * t + 3), 2 ^ (j - q / 3) = 2 ^ (j - t) := by
          intro q hq
          rw [Finset.mem_Ico] at hq
          have : q / 3 = t := by omega
          rw [this]
        rw [Finset.sum_congr rfl hEq, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
        have : 3 * t + 3 - 3 * t = 3 := by omega
        rw [this]
    _ = 3 * ∑ t ∈ Finset.Icc (u / 3) (v / 3), 2 ^ (j - t) := by
        rw [Finset.mul_sum]
    _ ≤ 3 * (2 * 2 ^ (j - u / 3)) := by
        have hv3 : v / 3 ≤ j := le_trans (Nat.div_le_self v 3) hv
        exact Nat.mul_le_mul_left 3 (c18_sum_Icc_two_pow_sub_le hv3)
    _ = 6 * 2 ^ (j - u / 3) := by ring

private lemma c19_dyadic_variation_non_linear_le (j : ℕ) (hj : 6 ≤ j) :
    ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
      (fun n => ∃ p ∈ Finset.Icc 2 n, p.Prime ∧ 2 ≤ Nat.log p n ∧ p ^ Nat.log p n ∣ n + 1)).card ≤
    10 * 2 ^ (2 * (j / 3)) := by
  let I := Finset.Ico (2 ^ j) (2 ^ (j + 1))
  let P1 := 2 ^ (j / 3)
  let P2 := 2 ^ (j / 2 + 1)
  have hI_eq : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
  have hI' : I = Finset.Ico (2 ^ j) (2 * 2 ^ j) := by dsimp only [I]; rw [hI_eq]
  have hP1_pos : 1 ≤ P1 := Nat.one_le_pow _ _ (by norm_num)
  let S1 := (Finset.Icc 2 P1).biUnion (fun p => I.filter (fun n => p ^ Nat.log p (2 ^ j) ∣ n + 1))
  let S2 := (Finset.Ioc P1 P2).biUnion (fun p => I.filter (fun n => p ^ 2 ∣ n + 1))
  have hsub : I.filter (fun n => ∃ p ∈ Finset.Icc 2 n, p.Prime ∧ 2 ≤ Nat.log p n ∧ p ^ Nat.log p n ∣ n + 1) ⊆
      S1 ∪ S2 := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rcases hn with ⟨hnI, p, _hpIcc, hp, hlog2, hdvd⟩
    have hlog_eq : Nat.log p n = Nat.log p (2 ^ j) :=
      c17_log_eq_log_two_pow_of_pow_log_dvd_succ hnI hp.two_le hdvd
    have hsq : p ^ 2 ≤ 2 ^ j :=
      c17_sq_le_two_pow_of_log_ge_two_dvd_succ hnI hp.two_le hlog2 hdvd
    rw [Finset.mem_union]
    by_cases hp1 : p ≤ P1
    · left
      rw [Finset.mem_biUnion]
      refine ⟨p, Finset.mem_Icc.mpr ⟨hp.two_le, hp1⟩, Finset.mem_filter.mpr ⟨hnI, ?_⟩⟩
      rwa [← hlog_eq]
    · right
      have hp2 : p ≤ P2 := by
        by_contra hlt
        have hgt : P2 < p := by omega
        have hpow : 2 ^ j < P2 ^ 2 := by
          dsimp only [P2]
          rw [← pow_mul]
          exact Nat.pow_lt_pow_right (by norm_num) (by omega)
        have : P2 ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hgt (by norm_num)
        omega
      rw [Finset.mem_biUnion]
      refine ⟨p, Finset.mem_Ioc.mpr ⟨by omega, hp2⟩, Finset.mem_filter.mpr ⟨hnI, ?_⟩⟩
      exact dvd_trans (pow_dvd_pow p hlog2) hdvd
  have hS1 : S1.card ≤ 2 ^ (2 * (j / 3)) := by
    calc S1.card
        ≤ ∑ p ∈ Finset.Icc 2 P1, (I.filter (fun n => p ^ Nat.log p (2 ^ j) ∣ n + 1)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ Finset.Icc 2 P1, P1 := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Finset.mem_Icc] at hp
          have hd_pos : 1 ≤ p ^ Nat.log p (2 ^ j) := Nat.one_le_pow _ _ (by omega)
          have hc := c17_card_filter_dvd_succ_Ico_le (2 ^ j) (p ^ Nat.log p (2 ^ j)) hd_pos
          rw [hI']
          have hlt : 2 ^ j < p ^ (Nat.log p (2 ^ j) + 1) :=
            Nat.lt_pow_succ_log_self (by omega) (2 ^ j)
          have hdiv : 2 ^ j / p ^ Nat.log p (2 ^ j) < p := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]
            rwa [pow_succ, mul_comm] at hlt
          omega
      _ ≤ P1 * P1 := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          exact Nat.mul_le_mul_right P1 (by omega)
      _ = 2 ^ (2 * (j / 3)) := by
          dsimp only [P1]
          rw [← pow_add, two_mul]
  have hS2 : S2.card ≤ 6 * 2 ^ (2 * (j / 3)) := by
    calc S2.card
        ≤ ∑ p ∈ Finset.Ioc P1 P2, (I.filter (fun n => p ^ 2 ∣ n + 1)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ Finset.Ioc P1 P2, (2 ^ j / p ^ 2 + 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Finset.mem_Ioc] at hp
          rw [hI']
          exact c17_card_filter_dvd_succ_Ico_le (2 ^ j) (p ^ 2) (by nlinarith)
      _ = (∑ p ∈ Finset.Ioc P1 P2, 2 ^ j / p ^ 2) + (Finset.Ioc P1 P2).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ 2 ^ j / P1 + P2 := by
          have h1 := c17_sum_Ioc_div_sq_le (2 ^ j) P1 P2 hP1_pos
          have h2 : (Finset.Ioc P1 P2).card ≤ P2 := by rw [Nat.card_Ioc]; exact Nat.sub_le P2 P1
          exact Nat.add_le_add h1 h2
      _ ≤ 4 * 2 ^ (2 * (j / 3)) + 2 * 2 ^ (2 * (j / 3)) := by
          have hdiv_eq : 2 ^ j / P1 = 2 ^ (j - j / 3) := by
            dsimp only [P1]
            exact Nat.pow_div (Nat.div_le_self j 3) (by norm_num)
          have h1 : 2 ^ j / P1 ≤ 4 * 2 ^ (2 * (j / 3)) := by
            rw [hdiv_eq]
            have hle : 2 ^ (j - j / 3) ≤ 2 ^ (2 * (j / 3) + 2) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            rw [pow_add] at hle
            omega
          have h2 : P2 ≤ 2 * 2 ^ (2 * (j / 3)) := by
            dsimp only [P2]
            have hle : 2 ^ (j / 2 + 1) ≤ 2 ^ (2 * (j / 3) + 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            rw [pow_succ] at hle
            omega
          exact Nat.add_le_add h1 h2
      _ = 6 * 2 ^ (2 * (j / 3)) := by ring
  calc (I.filter (fun n => ∃ p ∈ Finset.Icc 2 n, p.Prime ∧ 2 ≤ Nat.log p n ∧ p ^ Nat.log p n ∣ n + 1)).card
      ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
    _ ≤ 10 * 2 ^ (2 * (j / 3)) := by omega

private lemma c19_mem_symmDiff_primeFactors_gcd_imp {n p : ℕ} (hn : 1 ≤ n)
    (hp_sd : p ∈ symmDiff
      (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors
      (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + 1), (Finset.Icc 1 (n + 1)).lcm (fun x => x) / i)
        ((Finset.Icc 1 (n + 1)).lcm (fun x => x))).primeFactors) :
    p.Prime ∧ p ≤ n ∧ p ^ Nat.log p n ∣ n + 1 := by
  have hmem_S : ∀ {m : ℕ}, 1 ≤ m → p.Prime → p ≤ m →
      p ∣ (∑ i ∈ Finset.Icc 1 m, (Finset.Icc 1 m).lcm (fun x => x) / i) →
      p ∈ (Nat.gcd (∑ i ∈ Finset.Icc 1 m, (Finset.Icc 1 m).lcm (fun x => x) / i)
        ((Finset.Icc 1 m).lcm (fun x => x))).primeFactors := by
    intro m hm1 hp hpm hdvdA
    rw [Nat.mem_primeFactors]
    refine ⟨hp, Nat.dvd_gcd hdvdA ?_,
      Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (c13_harmA_pos_and_le_two_pow hm1).1)⟩
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hp.one_le, hpm⟩)
  have hcore : p.Prime ∧ p ≤ n ∧
      ((p ∣ (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i) ∧
        ¬ (p ∣ (∑ i ∈ Finset.Icc 1 (n + 1), (Finset.Icc 1 (n + 1)).lcm (fun x => x) / i))) ∨
       (p ∣ (∑ i ∈ Finset.Icc 1 (n + 1), (Finset.Icc 1 (n + 1)).lcm (fun x => x) / i) ∧
        ¬ (p ∣ (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)))) := by
    rcases Finset.mem_symmDiff.mp hp_sd with ⟨hp_in, hp_not⟩ | ⟨hp_in, hp_not⟩
    · have hm := c13_mem_primeFactors_gcd_harmA_harmL hn hp_in
      refine ⟨hm.1, hm.2.1, Or.inl ⟨hm.2.2, fun hdvd1 => ?_⟩⟩
      exact hp_not (hmem_S (by omega) hm.1 (by omega) hdvd1)
    · have hm := c13_mem_primeFactors_gcd_harmA_harmL (by omega) hp_in
      have hpn : p ≤ n := by
        by_contra hgt
        have heq : p = n + 1 := by omega
        have hlog : Nat.log p (n + 1) = 1 := by
          rw [← heq]
          have h1 := Nat.log_pow hm.1.one_lt 1
          rwa [pow_one] at h1
        have hdvd_lead := (c2_prime_dvd_harmA_iff_leading_digit hm.1 (by omega)).mp hm.2.2
        rw [hlog, pow_one, ← heq, Nat.div_self hm.1.pos] at hdvd_lead
        have hA1 : (∑ i ∈ Finset.Icc 1 1, (Finset.Icc 1 1).lcm (fun x => x) / i) = 1 := by
          simp only [Finset.Icc_self, Finset.sum_singleton, Finset.lcm_singleton, Nat.div_one]
          simp
        rw [hA1] at hdvd_lead
        exact hm.1.not_dvd_one hdvd_lead
      refine ⟨hm.1, hpn, Or.inr ⟨hm.2.2, fun hdvd0 => ?_⟩⟩
      exact hp_not (hmem_S hn hm.1 hpn hdvd0)
  rcases hcore with ⟨hp, hpn, hdiff⟩
  refine ⟨hp, hpn, ?_⟩
  by_contra hndvd
  let e := Nat.log p n
  have hpe_le : p ^ e ≤ n := Nat.pow_log_le_self p (by omega)
  have hn_lt : n < p ^ (e + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
  have hsucc_lt : n + 1 < p ^ (e + 1) := by
    by_contra hge
    have heq : n + 1 = p ^ (e + 1) := by omega
    exact hndvd ⟨p, by rw [← pow_succ, heq]⟩
  have hlog_succ : Nat.log p (n + 1) = e := by
    have h1 : e ≤ Nat.log p (n + 1) := Nat.le_log_of_pow_le hp.one_lt (by omega)
    have h2 : Nat.log p (n + 1) < e + 1 := Nat.log_lt_of_lt_pow (by omega) hsucc_lt
    omega
  have hmod_ne : (n + 1) % p ^ e ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_pos : 1 ≤ (n + 1) % p ^ e := Nat.pos_of_ne_zero hmod_ne
  have hdiv_eq : (n + 1) / p ^ e = n / p ^ e := by
    have h1 := Nat.div_add_mod (n + 1) (p ^ e)
    have hle1 : (n + 1) / p ^ e ≤ n / p ^ e := by
      rw [Nat.le_div_iff_mul_le (pow_pos hp.pos e), mul_comm]
      linarith
    have hle2 : n / p ^ e ≤ (n + 1) / p ^ e := Nat.div_le_div_right (Nat.le_succ n)
    omega
  have hlead1 := c2_prime_dvd_harmA_iff_leading_digit hp (by omega : 1 ≤ n + 1)
  have hlead0 := c2_prime_dvd_harmA_iff_leading_digit hp hn
  rw [hlog_succ, hdiv_eq] at hlead1
  rcases hdiff with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · exact h1 (hlead1.mpr (hlead0.mp h0))
  · exact h0 (hlead0.mpr (hlead1.mp h1))

private lemma c20_card_large_primes_dvd_harmA_le (q d : ℕ) (_hq : 1 ≤ q) (hd : 1 ≤ d) :
    ((Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧
      p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card * q ≤ 5 * d := by
  set A := ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i
  set S := (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ p ∣ A)
  have hA := c13_harmA_pos_and_le_two_pow hd
  have hprod_dvd : (∏ p ∈ S, p) ∣ A := by
    refine Finset.prod_primes_dvd A (fun p hp => (Finset.mem_filter.mp hp).2.1.prime) ?_
    intro p hp
    exact (Finset.mem_filter.mp hp).2.2
  have hprod_le : ∏ p ∈ S, p ≤ A := Nat.le_of_dvd hA.1 hprod_dvd
  have hpow_le : (2 ^ q) ^ S.card ≤ ∏ p ∈ S, p := by
    calc (2 ^ q) ^ S.card = ∏ _p ∈ S, 2 ^ q := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod (fun p hp => (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
  have h2_le : 2 ^ (q * S.card) ≤ 2 ^ (5 * d) := by
    rw [pow_mul]
    exact le_trans hpow_le (le_trans hprod_le hA.2)
  have hle : q * S.card ≤ 5 * d := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2_le
  rw [Nat.mul_comm]
  exact hle

private lemma c20_linear_transition_mem_zp {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hlog : Nat.log p n = 1) (hdvd : p ∣ n + 1)
    (hsd : p ∈ symmDiff
      (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
               ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors
      (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + 1), (Finset.Icc 1 (n + 1)).lcm (fun x => x) / i)
               ((Finset.Icc 1 (n + 1)).lcm (fun x => x))).primeFactors) :
    (1 ≤ (n + 1) / p ∧ (n + 1) / p < p ∧
      p ∣ ∑ i ∈ Finset.Icc 1 ((n + 1) / p), (Finset.Icc 1 ((n + 1) / p)).lcm (fun x => x) / i) ∨
    (1 ≤ (n + 1) / p - 1 ∧ (n + 1) / p - 1 < p ∧
      p ∣ ∑ i ∈ Finset.Icc 1 ((n + 1) / p - 1), (Finset.Icc 1 ((n + 1) / p - 1)).lcm (fun x => x) / i) := by
  have hp1 : 1 < p := hp.one_lt
  have hlo : p ≤ n := by
    have h := Nat.pow_log_le_self p (by omega : n ≠ 0)
    rw [hlog, pow_one] at h
    exact h
  have hhi : n < p ^ 2 := by
    have h := Nat.lt_pow_succ_log_self hp1 n
    rw [hlog] at h
    exact h
  set d := (n + 1) / p with hd_def
  have hdp : d * p = n + 1 := Nat.div_mul_cancel hdvd
  have hd_ge2 : 2 ≤ d := by nlinarith
  have hd_le : d ≤ p := by nlinarith
  have hn_div : n / p ^ Nat.log p n = d - 1 := by
    rw [hlog, pow_one]
    have hsub : n = p * (d - 1) + (p - 1) := by
      have h1 : (d - 1) * p + p = d * p := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      rw [Nat.mul_comm p (d - 1)]
      omega
    rw [hsub, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
  rcases Finset.mem_symmDiff.mp hsd with ⟨hmem, _⟩ | ⟨hmem, _⟩
  · right
    refine ⟨by omega, by omega, ?_⟩
    have hdvdA : p ∣ ∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i :=
      dvd_trans (Nat.dvd_of_mem_primeFactors hmem) (Nat.gcd_dvd_left _ _)
    rw [c2_prime_dvd_harmA_iff_leading_digit hp hn, hn_div] at hdvdA
    exact hdvdA
  · have hdvdA : p ∣ ∑ i ∈ Finset.Icc 1 (n + 1), (Finset.Icc 1 (n + 1)).lcm (fun x => x) / i :=
      dvd_trans (Nat.dvd_of_mem_primeFactors hmem) (Nat.gcd_dvd_left _ _)
    by_cases hdp_eq : d = p
    · exfalso
      have hn1_eq : n + 1 = p ^ 2 := by
        rw [← hdp, hdp_eq, sq]
      have hlog2 : Nat.log p (n + 1) = 2 := by
        rw [hn1_eq, Nat.log_pow hp1]
      have hlead1 : (n + 1) / p ^ Nat.log p (n + 1) = 1 := by
        rw [hlog2, hn1_eq, Nat.div_self (by positivity)]
      exact c2_not_prime_dvd_harmA_of_leading_one hp (by omega) hlead1 hdvdA
    · left
      have hd_lt : d < p := by omega
      have hlog1 : Nat.log p (n + 1) = 1 := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) (by nlinarith))
        · exact Nat.le_log_of_pow_le hp1 (by rw [pow_one]; omega)
      have hlead : (n + 1) / p ^ Nat.log p (n + 1) = d := by
        rw [hlog1, pow_one]
      rw [c2_prime_dvd_harmA_iff_leading_digit hp (by omega), hlead] at hdvdA
      exact ⟨by omega, hd_lt, hdvdA⟩

private lemma c20_large_prime_zp_sum_le (j q : ℕ) (hq : 5 ≤ q) :
    ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime,
      ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter (fun d => d < p ∧
        p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card
    ≤ (2 ^ (j + 1 - q)) ^ 2 := by
  set P := (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime
  set D := Finset.Ico 1 (2 ^ (j + 1 - q))
  have hswap : ∑ p ∈ P, (D.filter (fun d => d < p ∧
        p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card
      ≤ ∑ d ∈ D, ((Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧
        p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card := by
    calc ∑ p ∈ P, (D.filter (fun d => d < p ∧
          p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card
        = ∑ p ∈ P, ∑ d ∈ D, if (d < p ∧
            p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i) then 1 else 0 := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.card_filter]
      _ = ∑ d ∈ D, ∑ p ∈ P, if (d < p ∧
            p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i) then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ d ∈ D, ∑ p ∈ Finset.Ico (2 ^ q) (2 ^ (q + 1)), if (p.Prime ∧
            p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i) then 1 else 0 := by
          refine Finset.sum_le_sum (fun d _ => ?_)
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum (fun p _ => ?_)
          by_cases hp : p.Prime <;> by_cases hdp : d < p <;>
            by_cases hdvd : p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i <;>
            simp [hp, hdp, hdvd]
      _ = ∑ d ∈ D, ((Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧
            p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [Finset.card_filter]
  have hterm : ∀ d ∈ D, ((Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧
      p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card ≤ 2 ^ (j + 1 - q) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    have hd2 : d < 2 ^ (j + 1 - q) := (Finset.mem_Ico.mp hd).2
    have hmul := c20_card_large_primes_dvd_harmA_le q d (by omega) hd1
    have h5 : ((Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧
        p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card * 5 ≤ 5 * d :=
      le_trans (Nat.mul_le_mul_left _ hq) hmul
    omega
  have hDcard : D.card ≤ 2 ^ (j + 1 - q) := by
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _
  calc ∑ p ∈ P, (D.filter (fun d => d < p ∧
        p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card
      ≤ ∑ d ∈ D, ((Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧
        p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card := hswap
    _ ≤ ∑ _d ∈ D, 2 ^ (j + 1 - q) := Finset.sum_le_sum hterm
    _ = D.card * 2 ^ (j + 1 - q) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ (j + 1 - q) * 2 ^ (j + 1 - q) := Nat.mul_le_mul_right _ hDcard
    _ = (2 ^ (j + 1 - q)) ^ 2 := by rw [sq]

private lemma c20_dyadic_variation_mid_sum_le (j : ℕ) (hj : 30 ≤ j) :
    ∑ q ∈ Finset.Icc (j / 2) (j - 2 * (j / 5)),
      2 * ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime,
        ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter (fun d => d < p ∧
          p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card
    ≤ 288 * 2 ^ (j - j / 6) := by
  have hterm : ∀ q ∈ Finset.Icc (j / 2) (j - 2 * (j / 5)),
      2 * ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime,
        ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter (fun d => d < p ∧
          p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card
      ≤ 48 * 2 ^ (j - q / 3) := by
    intro q hq
    rcases Finset.mem_Icc.mp hq with ⟨hq1, hq2⟩
    have hcongr : ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime,
        ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter (fun d => d < p ∧
          p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card
      = ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime,
        ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter (fun d => d < p ∧
          ∑ r ∈ Finset.Icc 1 d, (r : ZMod p)⁻¹ = 0)).card := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      congr 1
      refine Finset.filter_congr (fun d hd => ?_)
      have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
      exact and_congr_right (fun hdp => c3_prime_dvd_harmA_iff_zmod_sum hp_prime hd1 hdp)
    rw [hcongr]
    have hblk := c13_dyadic_block_zp_sum_le hj rfl hq1 hq2
    have hexp : 2 ^ (j + 1 - q) * (2 ^ (q / 3)) ^ 2 ≤ 2 * 2 ^ (j - q / 3) := by
      rw [← pow_mul, ← pow_add, ← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    calc 2 * ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime,
          ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter (fun d => d < p ∧
            ∑ r ∈ Finset.Icc 1 d, (r : ZMod p)⁻¹ = 0)).card
        ≤ 2 * (12 * 2 ^ (j + 1 - q) * (2 ^ (q / 3)) ^ 2) := Nat.mul_le_mul_left 2 hblk
      _ = 24 * (2 ^ (j + 1 - q) * (2 ^ (q / 3)) ^ 2) := by ring
      _ ≤ 24 * (2 * 2 ^ (j - q / 3)) := Nat.mul_le_mul_left 24 hexp
      _ = 48 * 2 ^ (j - q / 3) := by ring
  calc ∑ q ∈ Finset.Icc (j / 2) (j - 2 * (j / 5)),
        2 * ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime,
          ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter (fun d => d < p ∧
            p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card
      ≤ ∑ q ∈ Finset.Icc (j / 2) (j - 2 * (j / 5)), 48 * 2 ^ (j - q / 3) :=
        Finset.sum_le_sum hterm
    _ = 48 * ∑ q ∈ Finset.Icc (j / 2) (j - 2 * (j / 5)), 2 ^ (j - q / 3) := by
        rw [Finset.mul_sum]
    _ ≤ 48 * (6 * 2 ^ (j - (j / 2) / 3)) :=
        Nat.mul_le_mul_left 48 (c19_sum_Icc_two_pow_sub_div3_le (by omega))
    _ = 288 * 2 ^ (j - j / 6) := by
        have hdiv : (j / 2) / 3 = j / 6 := Nat.div_div_eq_div_mul j 2 3
        rw [hdiv]
        ring

private lemma c21_two_pow_le_sixteen_mul_sub_div6 {j : ℕ} (hj : j < 30) :
    2 ^ j ≤ 16 * 2 ^ (j - j / 6) := by
  have hexp : j ≤ (j - j / 6) + 4 := by omega
  calc 2 ^ j ≤ 2 ^ ((j - j / 6) + 4) := Nat.pow_le_pow_right (by omega) hexp
    _ = 16 * 2 ^ (j - j / 6) := by rw [pow_add]; ring

private lemma c21_two_pow_sub_div6_pow_six_le {L : ℕ} (hL : 1 ≤ L) :
    (2 ^ (L - L / 6)) ^ 6 ≤ 1024 * (2 ^ (L - 1)) ^ 5 := by
  have hexp : 6 * (L - L / 6) ≤ 10 + 5 * (L - 1) := by omega
  calc (2 ^ (L - L / 6)) ^ 6
      = 2 ^ (6 * (L - L / 6)) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (10 + 5 * (L - 1)) := Nat.pow_le_pow_right (by omega) hexp
    _ = 1024 * (2 ^ (L - 1)) ^ 5 := by rw [pow_add, mul_comm 5 (L - 1), pow_mul]; norm_num

private lemma c21_dyadic_variation_linear_block_le (j q : ℕ) (_hq : j / 2 ≤ q) (hqj : q ≤ j) :
    ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      ((symmDiff
        (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors
        (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + 1), (Finset.Icc 1 (n + 1)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + 1)).lcm (fun x => x))).primeFactors).filter
        (fun p => 2 ^ q ≤ p ∧ p < 2 ^ (q + 1) ∧ Nat.log p n = 1)).card
      ≤ 2 * ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime,
        ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter (fun d =>
          d < p ∧ p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card := by
  let S : ℕ → Finset ℕ := fun n =>
    (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
      ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors
  let P : Finset ℕ := (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime
  have hstep1 :
      ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        ((symmDiff (S n) (S (n + 1))).filter
          (fun p => 2 ^ q ≤ p ∧ p < 2 ^ (q + 1) ∧ Nat.log p n = 1)).card
      ≤ ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        ∑ p ∈ P, if p ∈ symmDiff (S n) (S (n + 1)) ∧ Nat.log p n = 1 then 1 else 0 := by
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hn.1
    rw [← Finset.card_filter]
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Ico, P] at hp ⊢
    have hprime := (c19_mem_symmDiff_primeFactors_gcd_imp hn1 hp.1).1
    exact ⟨⟨⟨hp.2.1, hp.2.2.1⟩, hprime⟩, hp.1, hp.2.2.2⟩
  rw [Finset.sum_comm] at hstep1
  refine le_trans hstep1 ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_Ico, P] at hp
  rcases hp with ⟨⟨hp_lo, hp_hi⟩, hp_prime⟩
  rw [← Finset.card_filter]
  let Zp : Finset ℕ := (Finset.Ico 1 (2 ^ (j + 1 - q))).filter (fun d =>
    d < p ∧ p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)
  have hsub :
      (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
        (fun n => p ∈ symmDiff (S n) (S (n + 1)) ∧ Nat.log p n = 1)
      ⊆ Zp.image (fun d => d * p - 1) ∪ Zp.image (fun d => (d + 1) * p - 1) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    rcases hn with ⟨⟨hn_lo, hn_hi⟩, hsd, hlog⟩
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hn_lo
    have hdvd_pow := (c19_mem_symmDiff_primeFactors_gcd_imp hn1 hsd).2.2
    rw [hlog, pow_one] at hdvd_pow
    have hzp := c20_linear_transition_mem_zp hn1 hp_prime hlog hdvd_pow hsd
    have hmul : ((n + 1) / p) * p = n + 1 := Nat.div_mul_cancel hdvd_pow
    have h2pow : 2 ^ (j + 1) = 2 ^ (j + 1 - q) * 2 ^ q := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [Finset.mem_union]
    rcases hzp with ⟨hd1, hdp, hdharm⟩ | ⟨hd1, hdp, hdharm⟩
    · left
      rw [Finset.mem_image]
      refine ⟨(n + 1) / p, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico, Zp]
      refine ⟨⟨hd1, ?_⟩, hdp, hdharm⟩
      have hp_ne_two : p ≠ 2 := by
        intro h2
        subst h2
        have hd_eq1 : (n + 1) / 2 = 1 := by omega
        rw [hd_eq1] at hdharm
        norm_num at hdharm
      have hp_gt : 2 ^ q < p := by
        by_contra hle
        have hpeq : p = 2 ^ q := by omega
        have hq_ne0 : q ≠ 0 := by
          intro hq0
          rw [hq0, pow_zero] at hpeq
          exact hp_prime.ne_one hpeq
        have h2dvd : 2 ∣ p := by
          rw [hpeq]
          exact dvd_pow_self 2 hq_ne0
        rcases (Nat.dvd_prime hp_prime).mp h2dvd with h21 | h2p
        · omega
        · exact hp_ne_two h2p.symm
      have hprod : ((n + 1) / p) * 2 ^ q < 2 ^ (j + 1 - q) * 2 ^ q := by
        calc ((n + 1) / p) * 2 ^ q
            < ((n + 1) / p) * p := Nat.mul_lt_mul_of_pos_left hp_gt (by omega)
          _ = n + 1 := hmul
          _ ≤ 2 ^ (j + 1) := by omega
          _ = 2 ^ (j + 1 - q) * 2 ^ q := h2pow
      exact lt_of_mul_lt_mul_right hprod (Nat.zero_le _)
    · right
      rw [Finset.mem_image]
      have hdiv_pos : 1 ≤ (n + 1) / p := by omega
      have hsub_add : (n + 1) / p - 1 + 1 = (n + 1) / p := by omega
      refine ⟨(n + 1) / p - 1, ?_, by rw [hsub_add, hmul]; omega⟩
      simp only [Finset.mem_filter, Finset.mem_Ico, Zp]
      refine ⟨⟨hd1, ?_⟩, hdp, hdharm⟩
      have hprod : ((n + 1) / p) * 2 ^ q ≤ 2 ^ (j + 1 - q) * 2 ^ q := by
        calc ((n + 1) / p) * 2 ^ q
            ≤ ((n + 1) / p) * p := Nat.mul_le_mul_left _ hp_lo
          _ = n + 1 := hmul
          _ ≤ 2 ^ (j + 1) := by omega
          _ = 2 ^ (j + 1 - q) * 2 ^ q := h2pow
      have hdiv_le : (n + 1) / p ≤ 2 ^ (j + 1 - q) :=
        le_of_mul_le_mul_right hprod (Nat.pos_of_ne_zero (by positivity))
      omega
  calc
    ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
      (fun n => p ∈ symmDiff (S n) (S (n + 1)) ∧ Nat.log p n = 1)).card
      ≤ (Zp.image (fun d => d * p - 1) ∪ Zp.image (fun d => (d + 1) * p - 1)).card :=
        Finset.card_le_card hsub
    _ ≤ (Zp.image (fun d => d * p - 1)).card + (Zp.image (fun d => (d + 1) * p - 1)).card :=
        Finset.card_union_le _ _
    _ ≤ Zp.card + Zp.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * Zp.card := by ring

private lemma c21_eq_of_forall_range_step_eq {α : Type*} (S : ℕ → α) (n H : ℕ)
    (hstep : ∀ k < H, S (n + k) = S (n + k + 1)) :
    ∀ k ≤ H, S (n + k) = S n := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : S (n + k) = S n := ih (by omega)
    have h2 : S (n + k) = S (n + k + 1) := hstep k (by omega)
    simpa [Nat.add_assoc] using h2.symm.trans h1

private lemma c21_dyadic_variation_large_sum_le (j : ℕ) (hj : 30 ≤ j) :
    ∑ q ∈ Finset.Icc (j - 2 * (j / 5) + 1) j,
      2 * ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime,
        ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter (fun d =>
          d < p ∧ p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card
      ≤ 4 * 2 ^ (j - j / 6) := by
  have h1 :
      ∑ q ∈ Finset.Icc (j - 2 * (j / 5) + 1) j,
        2 * ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime,
          ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter (fun d =>
            d < p ∧ p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card
      ≤ ∑ q ∈ Finset.Icc (j - 2 * (j / 5) + 1) j, 2 * (2 ^ (j + 1 - q)) ^ 2 := by
    refine Finset.sum_le_sum fun q hq => ?_
    rw [Finset.mem_Icc] at hq
    exact Nat.mul_le_mul_left 2 (c20_large_prime_zp_sum_le j q (by omega))
  have h2 :
      ∑ q ∈ Finset.Icc (j - 2 * (j / 5) + 1) j, 2 * (2 ^ (j + 1 - q)) ^ 2
      = 2 * ∑ u ∈ Finset.Icc 1 (2 * (j / 5)), 2 ^ (2 * u) := by
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij (fun q => j + 1 - q) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_Icc] at hq ⊢
      omega
    · intro q1 hq1 q2 hq2 heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hq1 hq2
      dsimp only at heq
      omega
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_Icc] at hu
      refine ⟨j + 1 - u, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · dsimp only
        omega
    · intro q _
      rw [← pow_mul, mul_comm]
  have h3 : ∑ u ∈ Finset.Icc 1 (2 * (j / 5)), 2 ^ (2 * u) ≤ 2 * 2 ^ (4 * (j / 5)) := by
    have h := c18_sum_Icc_four_pow_le (2 * (j / 5))
    have heq : 2 * (2 * (j / 5)) = 4 * (j / 5) := by omega
    rwa [heq] at h
  have h4 : 2 ^ (4 * (j / 5)) ≤ 2 ^ (j - j / 6) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc
    ∑ q ∈ Finset.Icc (j - 2 * (j / 5) + 1) j,
      2 * ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime,
        ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter (fun d =>
          d < p ∧ p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card
      ≤ 2 * ∑ u ∈ Finset.Icc 1 (2 * (j / 5)), 2 ^ (2 * u) := h2 ▸ h1
    _ ≤ 2 * (2 * 2 ^ (4 * (j / 5))) := Nat.mul_le_mul_left 2 h3
    _ = 4 * 2 ^ (4 * (j / 5)) := by ring
    _ ≤ 4 * 2 ^ (j - j / 6) := Nat.mul_le_mul_left 4 h4

private lemma c21_card_plateau_breakers_Icc_le (h X : ℕ) :
    ((Finset.Icc 1 X).filter (fun n =>
      ∃ k ∈ Finset.range h,
        (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + k), (Finset.Icc 1 (n + k)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + k)).lcm (fun x => x))).primeFactors ≠
        (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + k + 1), (Finset.Icc 1 (n + k + 1)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + k + 1)).lcm (fun x => x))).primeFactors)).card
    ≤ h * ∑ m ∈ Finset.Ico 1 (X + h),
        (symmDiff
          (Nat.gcd (∑ i ∈ Finset.Icc 1 m, (Finset.Icc 1 m).lcm (fun x => x) / i)
            ((Finset.Icc 1 m).lcm (fun x => x))).primeFactors
          (Nat.gcd (∑ i ∈ Finset.Icc 1 (m + 1), (Finset.Icc 1 (m + 1)).lcm (fun x => x) / i)
            ((Finset.Icc 1 (m + 1)).lcm (fun x => x))).primeFactors).card := by
  let S : ℕ → Finset ℕ := fun n =>
    (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
      ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors
  change ((Finset.Icc 1 X).filter (fun n => ∃ k ∈ Finset.range h, S (n + k) ≠ S (n + k + 1))).card
      ≤ h * ∑ m ∈ Finset.Ico 1 (X + h), (symmDiff (S m) (S (m + 1))).card
  rw [Finset.card_filter]
  have h1 :
      ∑ n ∈ Finset.Icc 1 X, (if ∃ k ∈ Finset.range h, S (n + k) ≠ S (n + k + 1) then 1 else 0)
      ≤ ∑ n ∈ Finset.Icc 1 X, ∑ k ∈ Finset.range h, (symmDiff (S (n + k)) (S (n + k + 1))).card := by
    refine Finset.sum_le_sum fun n _ => ?_
    split_ifs with hex
    · rcases hex with ⟨k, hk, hne⟩
      have hnonempty : (symmDiff (S (n + k)) (S (n + k + 1))).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hne
        ext x
        have hx := Finset.notMem_empty x
        rw [← hemp, Finset.mem_symmDiff] at hx
        tauto
      have hpos : 1 ≤ (symmDiff (S (n + k)) (S (n + k + 1))).card :=
        Finset.card_pos.mpr hnonempty
      exact le_trans hpos
        (Finset.single_le_sum
          (f := fun j => (symmDiff (S (n + j)) (S (n + j + 1))).card)
          (fun _ _ => Nat.zero_le _) hk)
    · exact Nat.zero_le _
  refine le_trans h1 ?_
  rw [Finset.sum_comm]
  have h2 :
      ∑ k ∈ Finset.range h, ∑ n ∈ Finset.Icc 1 X, (symmDiff (S (n + k)) (S (n + k + 1))).card
      ≤ ∑ _k ∈ Finset.range h, ∑ m ∈ Finset.Ico 1 (X + h), (symmDiff (S m) (S (m + 1))).card := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hinj : Set.InjOn (fun n => n + k) (Finset.Icc 1 X : Set ℕ) := fun a _ b _ hab => by
      dsimp only at hab; omega
    have himg :
        ∑ m ∈ (Finset.Icc 1 X).image (fun n => n + k), (symmDiff (S m) (S (m + 1))).card
        = ∑ n ∈ Finset.Icc 1 X, (symmDiff (S (n + k)) (S (n + k + 1))).card :=
      Finset.sum_image hinj
    rw [← himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨n, hn, rfl⟩
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_Ico]
    omega
  refine le_trans h2 ?_
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma c22_toy_multi_root_prime_card_le {d e J : ℕ} (hd : 1 ≤ d) (_he : 1 ≤ e) (_hJ : 3 ≤ J)
    (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧
      p ∣ (∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i) ∧
      2 ^ (J / 3) ≤ p ^ e) :
    T.card * (J / 3) ≤ 5 * e * d := by
  have hA := c13_harmA_pos_and_le_two_pow hd
  have hprod_dvd : (∏ p ∈ T, p) ∣ (∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i) :=
    Finset.prod_primes_dvd _ (fun p hp => (hT p hp).1.prime) (fun p hp => (hT p hp).2.1)
  have hprod_le : (∏ p ∈ T, p) ≤ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i :=
    Nat.le_of_dvd hA.1 hprod_dvd
  have hpow1 : 2 ^ (T.card * (J / 3)) ≤ (∏ p ∈ T, p) ^ e := by
    rw [mul_comm, pow_mul, ← Finset.prod_const, ← Finset.prod_pow]
    exact Finset.prod_le_prod (fun p hp => (hT p hp).2.2)
  have hpow2 : (∏ p ∈ T, p) ^ e ≤ 2 ^ (5 * e * d) := by
    calc (∏ p ∈ T, p) ^ e
        ≤ (2 ^ (5 * d)) ^ e := Nat.pow_le_pow_left (le_trans hprod_le hA.2) e
      _ = 2 ^ (5 * e * d) := by
          rw [← pow_mul]
          congr 1
          ring
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (le_trans hpow1 hpow2)

private theorem c22_dyadic_variation_five_sixths_le {j : ℕ} (hj : 30 ≤ j) :
    ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      (symmDiff
        (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors
        (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + 1), (Finset.Icc 1 (n + 1)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + 1)).lcm (fun x => x))).primeFactors).card
      ≤ 302 * 2 ^ (j - j / 6) := by
  classical
  let S : ℕ → Finset ℕ := fun n =>
    (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
      ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors
  change ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (symmDiff (S n) (S (n + 1))).card
    ≤ 302 * 2 ^ (j - j / 6)
  have hpt : ∀ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      (symmDiff (S n) (S (n + 1))).card ≤
        (if ∃ p ∈ Finset.Icc 2 n, p.Prime ∧ 2 ≤ Nat.log p n ∧ p ^ Nat.log p n ∣ n + 1
          then 1 else 0) +
        ∑ q ∈ Finset.Icc (j / 2) j,
          ((symmDiff (S n) (S (n + 1))).filter
            (fun p => 2 ^ q ≤ p ∧ p < 2 ^ (q + 1) ∧ Nat.log p n = 1)).card := by
    intro n hn
    have hn_lo : 2 ^ j ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_hi : n < 2 ^ (j + 1) := (Finset.mem_Ico.mp hn).2
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow j 2 (by omega)) hn_lo
    by_cases h0 : (symmDiff (S n) (S (n + 1))).card = 0
    · rw [h0]; exact Nat.zero_le _
    · have hcard_le : (symmDiff (S n) (S (n + 1))).card ≤ 1 :=
        c16_symmDiff_primeFactors_gcd_card_le_one hn1
      have hcard_eq : (symmDiff (S n) (S (n + 1))).card = 1 := by omega
      rw [hcard_eq]
      obtain ⟨p, hp_sd⟩ := Finset.card_pos.mp (by omega : 0 < (symmDiff (S n) (S (n + 1))).card)
      obtain ⟨hp_prime, hp_le, hp_dvd⟩ := c19_mem_symmDiff_primeFactors_gcd_imp hn1 hp_sd
      have hlog_ge1 : 1 ≤ Nat.log p n :=
        Nat.le_log_of_pow_le hp_prime.one_lt (by simpa using hp_le)
      by_cases hlog2 : 2 ≤ Nat.log p n
      · have hex : ∃ p ∈ Finset.Icc 2 n, p.Prime ∧ 2 ≤ Nat.log p n ∧ p ^ Nat.log p n ∣ n + 1 :=
          ⟨p, Finset.mem_Icc.mpr ⟨hp_prime.two_le, hp_le⟩, hp_prime, hlog2, hp_dvd⟩
        simp only [hex, ↓reduceIte]
        omega
      · have hlog1 : Nat.log p n = 1 := by omega
        let q := Nat.log 2 p
        have hq_lo : 2 ^ q ≤ p := Nat.pow_log_le_self 2 hp_prime.ne_zero
        have hq_hi : p < 2 ^ (q + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) p
        have hq_le_j : q ≤ j := by
          by_contra hlt
          have hlt' : j + 1 ≤ q := by omega
          have h1 : 2 ^ (j + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hlt'
          omega
        have hn_lt_p2 : n < p ^ 2 := by
          have h := Nat.lt_pow_succ_log_self hp_prime.one_lt n
          simpa [hlog1] using h
        have hp2_lt : p ^ 2 < 2 ^ (2 * (q + 1)) := by
          calc p ^ 2 < (2 ^ (q + 1)) ^ 2 := Nat.pow_lt_pow_left hq_hi (by omega)
            _ = 2 ^ (2 * (q + 1)) := by rw [← pow_mul, mul_comm]
        have hj_lt : j < 2 * (q + 1) := by
          by_contra hge
          have hge' : 2 * (q + 1) ≤ j := by omega
          have h1 : 2 ^ (2 * (q + 1)) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hge'
          omega
        have hj2_le_q : j / 2 ≤ q := by omega
        have hq_mem : q ∈ Finset.Icc (j / 2) j := Finset.mem_Icc.mpr ⟨hj2_le_q, hq_le_j⟩
        have hp_filt : p ∈ (symmDiff (S n) (S (n + 1))).filter
            (fun p => 2 ^ q ≤ p ∧ p < 2 ^ (q + 1) ∧ Nat.log p n = 1) :=
          Finset.mem_filter.mpr ⟨hp_sd, hq_lo, hq_hi, hlog1⟩
        have h1_le_card : 1 ≤ ((symmDiff (S n) (S (n + 1))).filter
            (fun p => 2 ^ q ≤ p ∧ p < 2 ^ (q + 1) ∧ Nat.log p n = 1)).card :=
          Finset.card_pos.mpr ⟨p, hp_filt⟩
        have hcard_le_sum :
            ((symmDiff (S n) (S (n + 1))).filter
              (fun p => 2 ^ q ≤ p ∧ p < 2 ^ (q + 1) ∧ Nat.log p n = 1)).card ≤
            ∑ q' ∈ Finset.Icc (j / 2) j,
              ((symmDiff (S n) (S (n + 1))).filter
                (fun p => 2 ^ q' ≤ p ∧ p < 2 ^ (q' + 1) ∧ Nat.log p n = 1)).card :=
          Finset.single_le_sum
            (f := fun q' => ((symmDiff (S n) (S (n + 1))).filter
              (fun p => 2 ^ q' ≤ p ∧ p < 2 ^ (q' + 1) ∧ Nat.log p n = 1)).card)
            (fun _ _ => Nat.zero_le _) hq_mem
        omega
  have hsum_le :
      ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (symmDiff (S n) (S (n + 1))).card ≤
        ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
          (fun n => ∃ p ∈ Finset.Icc 2 n, p.Prime ∧ 2 ≤ Nat.log p n ∧ p ^ Nat.log p n ∣ n + 1)).card +
        ∑ q ∈ Finset.Icc (j / 2) j,
          ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            ((symmDiff (S n) (S (n + 1))).filter
              (fun p => 2 ^ q ≤ p ∧ p < 2 ^ (q + 1) ∧ Nat.log p n = 1)).card := by
    calc ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (symmDiff (S n) (S (n + 1))).card
        ≤ ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            ((if ∃ p ∈ Finset.Icc 2 n, p.Prime ∧ 2 ≤ Nat.log p n ∧ p ^ Nat.log p n ∣ n + 1
                then 1 else 0) +
              ∑ q ∈ Finset.Icc (j / 2) j,
                ((symmDiff (S n) (S (n + 1))).filter
                  (fun p => 2 ^ q ≤ p ∧ p < 2 ^ (q + 1) ∧ Nat.log p n = 1)).card) :=
          Finset.sum_le_sum hpt
      _ = (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            if ∃ p ∈ Finset.Icc 2 n, p.Prime ∧ 2 ≤ Nat.log p n ∧ p ^ Nat.log p n ∣ n + 1
              then 1 else 0) +
          ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            ∑ q ∈ Finset.Icc (j / 2) j,
              ((symmDiff (S n) (S (n + 1))).filter
                (fun p => 2 ^ q ≤ p ∧ p < 2 ^ (q + 1) ∧ Nat.log p n = 1)).card :=
          Finset.sum_add_distrib
      _ = ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
            (fun n => ∃ p ∈ Finset.Icc 2 n, p.Prime ∧ 2 ≤ Nat.log p n ∧ p ^ Nat.log p n ∣ n + 1)).card +
          ∑ q ∈ Finset.Icc (j / 2) j,
            ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
              ((symmDiff (S n) (S (n + 1))).filter
                (fun p => 2 ^ q ≤ p ∧ p < 2 ^ (q + 1) ∧ Nat.log p n = 1)).card := by
          rw [Finset.sum_boole, Nat.cast_id, Finset.sum_comm]
  have hnonlin :
      ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
        (fun n => ∃ p ∈ Finset.Icc 2 n, p.Prime ∧ 2 ≤ Nat.log p n ∧ p ^ Nat.log p n ∣ n + 1)).card
        ≤ 10 * 2 ^ (j - j / 6) := by
    have h1 := c19_dyadic_variation_non_linear_le j (by omega)
    have h2 : 2 ^ (2 * (j / 3)) ≤ 2 ^ (j - j / 6) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans h1 (Nat.mul_le_mul_left 10 h2)
  have hlin_bound :
      ∑ q ∈ Finset.Icc (j / 2) j,
        ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
          ((symmDiff (S n) (S (n + 1))).filter
            (fun p => 2 ^ q ≤ p ∧ p < 2 ^ (q + 1) ∧ Nat.log p n = 1)).card
        ≤ ∑ q ∈ Finset.Icc (j / 2) j,
            2 * ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime,
              ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter
                (fun d => d < p ∧ p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card := by
    refine Finset.sum_le_sum (fun q hq => ?_)
    exact c21_dyadic_variation_linear_block_le j q (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2
  have hIcc_union :
      Finset.Icc (j / 2) j =
        Finset.Icc (j / 2) (j - 2 * (j / 5)) ∪ Finset.Icc (j - 2 * (j / 5) + 1) j := by
    ext q
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hIcc_disj :
      Disjoint (Finset.Icc (j / 2) (j - 2 * (j / 5))) (Finset.Icc (j - 2 * (j / 5) + 1) j) := by
    refine Finset.disjoint_left.mpr (fun q h1 h2 => ?_)
    simp only [Finset.mem_Icc] at h1 h2
    omega
  have hlin_split :
      ∑ q ∈ Finset.Icc (j / 2) j,
        2 * ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter Nat.Prime,
          ((Finset.Ico 1 (2 ^ (j + 1 - q))).filter
            (fun d => d < p ∧ p ∣ ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i)).card
        ≤ 288 * 2 ^ (j - j / 6) + 4 * 2 ^ (j - j / 6) := by
    rw [hIcc_union, Finset.sum_union hIcc_disj]
    exact Nat.add_le_add (c20_dyadic_variation_mid_sum_le j hj) (c21_dyadic_variation_large_sum_le j hj)
  have hlin :
      ∑ q ∈ Finset.Icc (j / 2) j,
        ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
          ((symmDiff (S n) (S (n + 1))).filter
            (fun p => 2 ^ q ≤ p ∧ p < 2 ^ (q + 1) ∧ Nat.log p n = 1)).card
        ≤ 288 * 2 ^ (j - j / 6) + 4 * 2 ^ (j - j / 6) :=
    le_trans hlin_bound hlin_split
  have htotal :
      ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (symmDiff (S n) (S (n + 1))).card
        ≤ 10 * 2 ^ (j - j / 6) + (288 * 2 ^ (j - j / 6) + 4 * 2 ^ (j - j / 6)) :=
    le_trans hsum_le (Nat.add_le_add hnonlin hlin)
  omega

private theorem c22_support_total_variation_five_sixths (X : ℕ) :
    (∑ n ∈ Finset.Ico 1 X,
      (symmDiff
        (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors
        (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + 1), (Finset.Icc 1 (n + 1)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + 1)).lcm (fun x => x))).primeFactors).card) ^ 6
      ≤ 906 ^ 6 * 1024 * X ^ 5 := by
  let f : ℕ → ℕ := fun n =>
    (symmDiff
      (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors
      (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + 1), (Finset.Icc 1 (n + 1)).lcm (fun x => x) / i)
        ((Finset.Icc 1 (n + 1)).lcm (fun x => x))).primeFactors).card
  change (∑ n ∈ Finset.Ico 1 X, f n) ^ 6 ≤ 906 ^ 6 * 1024 * X ^ 5
  by_cases hX : X ≤ 1
  · have hemp : Finset.Ico 1 X = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    exact Nat.zero_le _
  · let L := Nat.log 2 X + 1
    have hL1 : 1 ≤ L := by omega
    have h2L_le : 2 ^ (L - 1) ≤ X := by
      simpa [L] using Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have hX_lt : X < 2 ^ L := Nat.lt_pow_succ_log_self (by omega : 1 < 2) X
    have hsub : Finset.Ico 1 X ⊆ Finset.Ico (2 ^ 0) (2 ^ L) := by
      intro n hn
      simp only [Finset.mem_Ico] at hn ⊢
      omega
    have hsum1 : ∑ n ∈ Finset.Ico 1 X, f n ≤ ∑ j ∈ Finset.range L, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n := by
      calc ∑ n ∈ Finset.Ico 1 X, f n
          ≤ ∑ n ∈ Finset.Ico (2 ^ 0) (2 ^ L), f n := Finset.sum_le_sum_of_subset hsub
        _ = ∑ j ∈ Finset.Ico 0 L, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n :=
            c12_sum_Ico_two_pow_eq_sum_dyadic f (Nat.zero_le L)
        _ = ∑ j ∈ Finset.range L, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n := by
            rw [Nat.Ico_zero_eq_range]
    have hdyad : ∀ j ∈ Finset.range L,
        ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n ≤ 302 * 2 ^ (j - j / 6) := by
      intro j _
      by_cases hj : 30 ≤ j
      · exact c22_dyadic_variation_five_sixths_le hj
      · have hle1 : ∀ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n ≤ 1 := by
          intro n hn
          have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow j 2 (by omega)) (Finset.mem_Ico.mp hn).1
          exact c16_symmDiff_primeFactors_gcd_card_le_one hn1
        have hcard : ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n ≤ 2 ^ j := by
          calc ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n
              ≤ ∑ _n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), 1 := Finset.sum_le_sum hle1
            _ = (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card := by simp
            _ = 2 ^ (j + 1) - 2 ^ j := Nat.card_Ico _ _
            _ = 2 ^ j := by rw [pow_succ]; omega
        have h16 : 2 ^ j ≤ 16 * 2 ^ (j - j / 6) := c21_two_pow_le_sixteen_mul_sub_div6 (by omega)
        omega
    have hsum_le : ∑ n ∈ Finset.Ico 1 X, f n ≤ 906 * 2 ^ (L - L / 6) := by
      calc ∑ n ∈ Finset.Ico 1 X, f n
          ≤ ∑ j ∈ Finset.range L, 302 * 2 ^ (j - j / 6) := le_trans hsum1 (Finset.sum_le_sum hdyad)
        _ = 302 * ∑ j ∈ Finset.range L, 2 ^ (j - j / 6) := (Finset.mul_sum _ _ _).symm
        _ ≤ 302 * (3 * 2 ^ (L - L / 6)) := Nat.mul_le_mul_left 302 (c18_sum_range_two_pow_sub_div6_le L)
        _ = 906 * 2 ^ (L - L / 6) := by ring
    calc (∑ n ∈ Finset.Ico 1 X, f n) ^ 6
        ≤ (906 * 2 ^ (L - L / 6)) ^ 6 := Nat.pow_le_pow_left hsum_le 6
      _ = 906 ^ 6 * (2 ^ (L - L / 6)) ^ 6 := mul_pow 906 _ 6
      _ ≤ 906 ^ 6 * (1024 * (2 ^ (L - 1)) ^ 5) :=
          Nat.mul_le_mul_left _ (c21_two_pow_sub_div6_pow_six_le hL1)
      _ = 906 ^ 6 * 1024 * (2 ^ (L - 1)) ^ 5 := by ring
      _ ≤ 906 ^ 6 * 1024 * X ^ 5 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2L_le 5)

private theorem c22_infinitely_many_rigid_low_omega_plateaus (N : ℕ) :
    ∃ n ≥ N, ∃ H ≥ 1,
      64 * 32000 ^ 6 * H ^ 6 ≥ n ∧
      ∀ k ≤ H,
        (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + k), (Finset.Icc 1 (n + k)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + k)).lcm (fun x => x))).primeFactors =
        (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors ∧
        ((Nat.gcd (∑ i ∈ Finset.Icc 1 (n + k), (Finset.Icc 1 (n + k)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + k)).lcm (fun x => x))).primeFactors.card) ^ 5
          ≤ 3200 ^ 5 * (n + k) ^ 2 := by
  classical
  let S : ℕ → Finset ℕ := fun n =>
    (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
      ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors
  change ∃ n ≥ N, ∃ H ≥ 1,
      64 * 32000 ^ 6 * H ^ 6 ≥ n ∧
      ∀ k ≤ H, S (n + k) = S n ∧ ((S (n + k)).card) ^ 5 ≤ 3200 ^ 5 * (n + k) ^ 2
  let j := max 96 N
  have hj96 : 96 ≤ j := le_max_left 96 N
  have hjN : N ≤ j := le_max_right 96 N
  have hj30 : 30 ≤ j := by omega
  let H := 2 ^ (j / 6) / 16000
  have h2_ge : 16000 ≤ 2 ^ (j / 6) := by
    have h1 : 16 ≤ j / 6 := by omega
    have h2 : 2 ^ 16 ≤ 2 ^ (j / 6) := Nat.pow_le_pow_right (by omega) h1
    omega
  have hH1 : 1 ≤ H := Nat.div_pos h2_ge (by omega)
  have h16000H : 16000 * H ≤ 2 ^ (j / 6) := Nat.mul_div_le (2 ^ (j / 6)) 16000
  have hH_le_2j : H ≤ 2 ^ j := by
    have h1 : H ≤ 2 ^ (j / 6) := Nat.div_le_self _ _
    have h2 : 2 ^ (j / 6) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans h1 h2
  have h2j6_le_H : 2 ^ (j / 6) ≤ 32000 * H := by
    have hlt : 2 ^ (j / 6) < 16000 * (H + 1) := by
      have h := Nat.lt_div_mul_add (a := 2 ^ (j / 6)) (b := 16000) (by omega)
      omega
    omega
  let A := Finset.Ico (2 ^ j) (2 ^ (j + 1))
  have hA_card : A.card = 2 ^ j := by
    simp only [A, Nat.card_Ico, pow_succ]
    omega
  let B_break := A.filter (fun n => ∃ k ∈ Finset.range H, S (n + k) ≠ S (n + k + 1))
  let B_omega := A.filter (fun n => 3200 * 2 ^ (2 * (j / 5)) < (S n).card)
  have hV_le :
      ∑ m ∈ Finset.Ico 1 (2 ^ (j + 1) + H), (symmDiff (S m) (S (m + 1))).card
        ≤ 3624 * 2 ^ (j - j / 6) := by
    let f : ℕ → ℕ := fun m => (symmDiff (S m) (S (m + 1))).card
    have hsub : Finset.Ico 1 (2 ^ (j + 1) + H) ⊆ Finset.Ico (2 ^ 0) (2 ^ (j + 2)) := by
      intro m hm
      simp only [Finset.mem_Ico] at hm ⊢
      have h2j2 : 2 ^ (j + 1) + 2 ^ j ≤ 2 ^ (j + 2) := by
        rw [pow_succ, pow_succ]
        omega
      omega
    have hdyad : ∀ t ∈ Finset.range (j + 2),
        ∑ m ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)), f m ≤ 302 * 2 ^ (t - t / 6) := by
      intro t _
      by_cases ht : 30 ≤ t
      · exact c22_dyadic_variation_five_sixths_le ht
      · have hle1 : ∀ m ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)), f m ≤ 1 := by
          intro m hm
          have hm1 : 1 ≤ m := le_trans (Nat.one_le_pow t 2 (by omega)) (Finset.mem_Ico.mp hm).1
          exact c16_symmDiff_primeFactors_gcd_card_le_one hm1
        have hcard : ∑ m ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)), f m ≤ 2 ^ t := by
          calc ∑ m ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)), f m
              ≤ ∑ _m ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)), 1 := Finset.sum_le_sum hle1
            _ = (Finset.Ico (2 ^ t) (2 ^ (t + 1))).card := by simp
            _ = 2 ^ (t + 1) - 2 ^ t := Nat.card_Ico _ _
            _ = 2 ^ t := by rw [pow_succ]; omega
        have h16 : 2 ^ t ≤ 16 * 2 ^ (t - t / 6) := c21_two_pow_le_sixteen_mul_sub_div6 (by omega)
        omega
    have hstep1 : ∑ m ∈ Finset.Ico 1 (2 ^ (j + 1) + H), f m ≤ 906 * 2 ^ ((j + 2) - (j + 2) / 6) := by
      calc ∑ m ∈ Finset.Ico 1 (2 ^ (j + 1) + H), f m
          ≤ ∑ m ∈ Finset.Ico (2 ^ 0) (2 ^ (j + 2)), f m := Finset.sum_le_sum_of_subset hsub
        _ = ∑ t ∈ Finset.Ico 0 (j + 2), ∑ m ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)), f m :=
            c12_sum_Ico_two_pow_eq_sum_dyadic f (Nat.zero_le (j + 2))
        _ = ∑ t ∈ Finset.range (j + 2), ∑ m ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)), f m := by
            rw [Nat.Ico_zero_eq_range]
        _ ≤ ∑ t ∈ Finset.range (j + 2), 302 * 2 ^ (t - t / 6) := Finset.sum_le_sum hdyad
        _ = 302 * ∑ t ∈ Finset.range (j + 2), 2 ^ (t - t / 6) := (Finset.mul_sum _ _ _).symm
        _ ≤ 302 * (3 * 2 ^ ((j + 2) - (j + 2) / 6)) :=
            Nat.mul_le_mul_left 302 (c18_sum_range_two_pow_sub_div6_le (j + 2))
        _ = 906 * 2 ^ ((j + 2) - (j + 2) / 6) := by ring
    have hexp : 2 ^ ((j + 2) - (j + 2) / 6) ≤ 4 * 2 ^ (j - j / 6) := by
      have h1 : (j + 2) - (j + 2) / 6 ≤ (j - j / 6) + 2 := by omega
      calc 2 ^ ((j + 2) - (j + 2) / 6)
          ≤ 2 ^ ((j - j / 6) + 2) := Nat.pow_le_pow_right (by omega) h1
        _ = 4 * 2 ^ (j - j / 6) := by rw [pow_add]; ring
    exact le_trans hstep1 (by
      calc 906 * 2 ^ ((j + 2) - (j + 2) / 6)
          ≤ 906 * (4 * 2 ^ (j - j / 6)) := Nat.mul_le_mul_left 906 hexp
        _ = 3624 * 2 ^ (j - j / 6) := by ring)
  have hB_break_le : 4 * B_break.card < 2 ^ j := by
    have hsub : B_break ⊆
        (Finset.Icc 1 (2 ^ (j + 1))).filter (fun n => ∃ k ∈ Finset.range H, S (n + k) ≠ S (n + k + 1)) := by
      intro n hn
      simp only [B_break, A, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
      exact ⟨⟨by omega, by omega⟩, hn.2⟩
    have hc1 : B_break.card ≤ H * 3624 * 2 ^ (j - j / 6) := by
      calc B_break.card
          ≤ ((Finset.Icc 1 (2 ^ (j + 1))).filter
              (fun n => ∃ k ∈ Finset.range H, S (n + k) ≠ S (n + k + 1))).card :=
            Finset.card_le_card hsub
        _ ≤ H * ∑ m ∈ Finset.Ico 1 (2 ^ (j + 1) + H), (symmDiff (S m) (S (m + 1))).card :=
            c21_card_plateau_breakers_Icc_le H (2 ^ (j + 1))
        _ ≤ H * (3624 * 2 ^ (j - j / 6)) := Nat.mul_le_mul_left H hV_le
        _ = H * 3624 * 2 ^ (j - j / 6) := by ring
    have h2pos : 0 < 2 ^ (j - j / 6) := Nat.pos_of_ne_zero (by positivity)
    have hlt1 : 4 * (H * 3624 * 2 ^ (j - j / 6)) < 16000 * H * 2 ^ (j - j / 6) := by
      have hlt0 : 4 * (H * 3624) < 16000 * H := by omega
      calc 4 * (H * 3624 * 2 ^ (j - j / 6))
          = (4 * (H * 3624)) * 2 ^ (j - j / 6) := by ring
        _ < (16000 * H) * 2 ^ (j - j / 6) := Nat.mul_lt_mul_of_pos_right hlt0 h2pos
    have hle2 : 16000 * H * 2 ^ (j - j / 6) ≤ 2 ^ j := by
      calc 16000 * H * 2 ^ (j - j / 6)
          ≤ 2 ^ (j / 6) * 2 ^ (j - j / 6) := Nat.mul_le_mul_right _ h16000H
        _ = 2 ^ (j / 6 + (j - j / 6)) := (pow_add 2 _ _).symm
        _ = 2 ^ j := by congr 1; omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 hc1) (lt_of_lt_of_le hlt1 hle2)
  have hB_omega_le : 4 * B_omega.card ≤ 2 ^ j := by
    have hsum := c15_dyadic_sum_omega_gcd_two_fifths_le hj30
    have hsum' : ∑ n ∈ A, (S n).card ≤ (800 * 2 ^ (2 * (j / 5))) * 2 ^ j := by
      have hpow : 2 ^ (j + 2 * (j / 5)) = 2 ^ (2 * (j / 5)) * 2 ^ j := by
        rw [pow_add, mul_comm]
      calc ∑ n ∈ A, (S n).card
          ≤ 800 * 2 ^ (j + 2 * (j / 5)) := hsum
        _ = (800 * 2 ^ (2 * (j / 5))) * 2 ^ j := by rw [hpow]; ring
    have hCpos : 1 ≤ 800 * 2 ^ (2 * (j / 5)) :=
      Nat.mul_pos (by omega) (Nat.one_le_pow _ 2 (by omega))
    have hmk := c12_markov_mul_card_le (S := A) (f := fun n => (S n).card) (K := 4)
      (C := 800 * 2 ^ (2 * (j / 5))) (D := 2 ^ j) hCpos hsum'
    have hEq : 4 * (800 * 2 ^ (2 * (j / 5))) = 3200 * 2 ^ (2 * (j / 5)) := by ring
    simpa [B_omega, hEq] using hmk
  have hgood_pos : 0 < (A \ (B_break ∪ B_omega)).card := by
    have h1 : (B_break ∪ B_omega).card ≤ B_break.card + B_omega.card := Finset.card_union_le _ _
    have h2 : B_break.card + B_omega.card < A.card := by omega
    have h3 : (B_break ∪ B_omega).card < A.card := lt_of_le_of_lt h1 h2
    have h4 : A.card - (B_break ∪ B_omega).card ≤ (A \ (B_break ∪ B_omega)).card :=
      Finset.le_card_sdiff _ _
    omega
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hgood_pos
  rw [Finset.mem_sdiff, Finset.mem_union] at hn
  obtain ⟨hnA, hnNot⟩ := hn
  have hn_lo : 2 ^ j ≤ n := (Finset.mem_Ico.mp hnA).1
  have hn_hi : n < 2 ^ (j + 1) := (Finset.mem_Ico.mp hnA).2
  have hn_ge_N : N ≤ n := by
    have hlt : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  have hn_not_break : n ∉ B_break := fun h => hnNot (Or.inl h)
  have hn_not_omega : n ∉ B_omega := fun h => hnNot (Or.inr h)
  have hstep : ∀ k < H, S (n + k) = S (n + k + 1) := by
    intro k hk
    by_contra hne
    exact hn_not_break (Finset.mem_filter.mpr ⟨hnA, ⟨k, Finset.mem_range.mpr hk, hne⟩⟩)
  have hSn_le : (S n).card ≤ 3200 * 2 ^ (2 * (j / 5)) := by
    by_contra hgt
    have hgt' : 3200 * 2 ^ (2 * (j / 5)) < (S n).card := by omega
    exact hn_not_omega (Finset.mem_filter.mpr ⟨hnA, hgt'⟩)
  have hH_bound : 64 * 32000 ^ 6 * H ^ 6 ≥ n := by
    have hexp : j + 1 ≤ 6 * (j / 6) + 6 := by omega
    have h2 : 2 ^ (j + 1) ≤ 64 * (2 ^ (j / 6)) ^ 6 := by
      calc 2 ^ (j + 1)
          ≤ 2 ^ (6 * (j / 6) + 6) := Nat.pow_le_pow_right (by omega) hexp
        _ = 64 * 2 ^ (6 * (j / 6)) := by rw [pow_add]; ring
        _ = 64 * (2 ^ (j / 6)) ^ 6 := by rw [mul_comm 6 (j / 6), pow_mul]
    have h3 : (2 ^ (j / 6)) ^ 6 ≤ (32000 * H) ^ 6 := Nat.pow_le_pow_left h2j6_le_H 6
    calc n ≤ 2 ^ (j + 1) := le_of_lt hn_hi
      _ ≤ 64 * (2 ^ (j / 6)) ^ 6 := h2
      _ ≤ 64 * (32000 * H) ^ 6 := Nat.mul_le_mul_left 64 h3
      _ = 64 * 32000 ^ 6 * H ^ 6 := by rw [mul_pow]; ring
  refine ⟨n, hn_ge_N, H, hH1, hH_bound, ?_⟩
  intro k hk
  have heq : S (n + k) = S n := c21_eq_of_forall_range_step_eq S n H hstep k hk
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpow5 : (2 ^ (2 * (j / 5))) ^ 5 ≤ (2 ^ j) ^ 2 := by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h2j_le_nk : 2 ^ j ≤ n + k := by omega
  calc ((S n).card) ^ 5
      ≤ (3200 * 2 ^ (2 * (j / 5))) ^ 5 := Nat.pow_le_pow_left hSn_le 5
    _ = 3200 ^ 5 * (2 ^ (2 * (j / 5))) ^ 5 := mul_pow 3200 _ 5
    _ ≤ 3200 ^ 5 * (2 ^ j) ^ 2 := Nat.mul_le_mul_left _ hpow5
    _ ≤ 3200 ^ 5 * (n + k) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2j_le_nk 2)

private lemma c23_dyadic_multi_root_bad_set_avg_le
    {J E : ℕ} {D : ℕ → ℕ} (B : ℕ → Finset ℕ)
    (hJ : 120 ≤ J) (hD : ∀ e ∈ Finset.Icc 1 E, 2 * D e ≤ 2 ^ (J / 6))
    (hB : ∀ j ∈ Finset.Ico (J / 2) J, ∀ n ∈ B j,
      n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)) ∧
      ∃ e ∈ Finset.Icc 1 E, ∃ p, p.Prime ∧
        p ∈ (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors ∧
        Nat.log p n = e ∧ n / p ^ e ≤ D e) :
    (J / 3) * ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) * (B j).card
      ≤ 20 * 2 ^ J * ∑ e ∈ Finset.Icc 1 E, e * D e := by
  classical
  let harmA : ℕ → ℕ := fun m => ∑ i ∈ Finset.Icc 1 m, (Finset.Icc 1 m).lcm (fun x => x) / i
  let P : ℕ → ℕ → Finset ℕ := fun e d =>
    (Finset.Icc 2 (harmA d)).filter (fun p => p.Prime ∧ p ∣ harmA d ∧ 2 ^ (J / 3) ≤ p ^ e)
  let I : ℕ → ℕ → ℕ → ℕ → Finset ℕ := fun j e d p =>
    Finset.Ico (2 ^ j) (2 ^ (j + 1)) ∩ Finset.Ico (d * p ^ e) ((d + 1) * p ^ e)
  have hB_card : ∀ j ∈ Finset.Ico (J / 2) J,
      (B j).card ≤ ∑ e ∈ Finset.Icc 1 E, ∑ d ∈ Finset.Icc 1 (D e), ∑ p ∈ P e d, (I j e d p).card := by
    intro j hj
    have hj_lo : J / 2 ≤ j := (Finset.mem_Ico.mp hj).1
    have hsub : B j ⊆ (Finset.Icc 1 E).biUnion (fun e =>
        (Finset.Icc 1 (D e)).biUnion (fun d =>
          (P e d).biUnion (fun p => I j e d p))) := by
      intro n hnB
      obtain ⟨hn_Ico, e, he, p, hp, hp_pf, hlog, hdiv_le⟩ := hB j hj n hnB
      have hn_lo : 2 ^ j ≤ n := (Finset.mem_Ico.mp hn_Ico).1
      have hn_pos : 1 ≤ n := le_trans (Nat.one_le_pow j 2 (by omega)) hn_lo
      have hgcd_info := c13_mem_primeFactors_gcd_harmA_harmL hn_pos hp_pf
      have hp_dvd_n : p ∣ harmA n := hgcd_info.2.2
      have hpe_le_n : p ^ e ≤ n := by
        rw [← hlog]
        exact Nat.pow_log_le_self p (by omega)
      have hpe_pos : 0 < p ^ e := Nat.pow_pos hp.pos
      let d : ℕ := n / p ^ e
      have hd_pos : 1 ≤ d := Nat.div_pos hpe_le_n hpe_pos
      have hd_mem : d ∈ Finset.Icc 1 (D e) := Finset.mem_Icc.mpr ⟨hd_pos, hdiv_le⟩
      have hp_dvd_d : p ∣ harmA d := by
        have hiff := c2_prime_dvd_harmA_iff_leading_digit hp hn_pos
        rw [hlog] at hiff
        exact hiff.mp hp_dvd_n
      have hharmA_pos : 0 < harmA d := (c13_harmA_pos_and_le_two_pow hd_pos).1
      have hp_le_harmA : p ≤ harmA d := Nat.le_of_dvd hharmA_pos hp_dvd_d
      have hdivmod : p ^ e * d + n % p ^ e = n := Nat.div_add_mod n (p ^ e)
      have hmod_lt : n % p ^ e < p ^ e := Nat.mod_lt n hpe_pos
      have hn_ge_dpe : d * p ^ e ≤ n := by
        calc d * p ^ e = p ^ e * d := mul_comm _ _
          _ ≤ p ^ e * d + n % p ^ e := Nat.le_add_right _ _
          _ = n := hdivmod
      have hn_lt_d1pe : n < (d + 1) * p ^ e := by
        calc n = p ^ e * d + n % p ^ e := hdivmod.symm
          _ < p ^ e * d + p ^ e := Nat.add_lt_add_left hmod_lt _
          _ = (d + 1) * p ^ e := by ring
      have hd1_le : d + 1 ≤ 2 ^ (J / 6) := by
        have hDe := hD e he
        omega
      have hpe_ge : 2 ^ (J / 3) ≤ p ^ e := by
        have hmul_lt : 2 ^ (J / 6) * 2 ^ (J / 3) < 2 ^ (J / 6) * p ^ e := by
          calc 2 ^ (J / 6) * 2 ^ (J / 3)
              = 2 ^ (J / 6 + J / 3) := (pow_add 2 _ _).symm
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ n := hn_lo
            _ < (d + 1) * p ^ e := hn_lt_d1pe
            _ ≤ 2 ^ (J / 6) * p ^ e := Nat.mul_le_mul_right (p ^ e) hd1_le
        exact le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_lt)
      have hp_mem : p ∈ P e d := by
        simp only [P, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hp.two_le, hp_le_harmA⟩, hp, hp_dvd_d, hpe_ge⟩
      have hn_I : n ∈ I j e d p :=
        Finset.mem_inter.mpr ⟨hn_Ico, Finset.mem_Ico.mpr ⟨hn_ge_dpe, hn_lt_d1pe⟩⟩
      exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_biUnion.mpr ⟨d, hd_mem,
        Finset.mem_biUnion.mpr ⟨p, hp_mem, hn_I⟩⟩⟩
    calc (B j).card
        ≤ ((Finset.Icc 1 E).biUnion (fun e =>
            (Finset.Icc 1 (D e)).biUnion (fun d =>
              (P e d).biUnion (fun p => I j e d p)))).card := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ Finset.Icc 1 E,
            ((Finset.Icc 1 (D e)).biUnion (fun d =>
              (P e d).biUnion (fun p => I j e d p))).card := Finset.card_biUnion_le
      _ ≤ ∑ e ∈ Finset.Icc 1 E, ∑ d ∈ Finset.Icc 1 (D e),
            ((P e d).biUnion (fun p => I j e d p)).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
      _ ≤ ∑ e ∈ Finset.Icc 1 E, ∑ d ∈ Finset.Icc 1 (D e), ∑ p ∈ P e d, (I j e d p).card :=
          Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
  have hswap : ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) * (B j).card
      ≤ ∑ e ∈ Finset.Icc 1 E, ∑ d ∈ Finset.Icc 1 (D e), ∑ p ∈ P e d,
          ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) * (I j e d p).card := by
    calc ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) * (B j).card
        ≤ ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) *
            (∑ e ∈ Finset.Icc 1 E, ∑ d ∈ Finset.Icc 1 (D e), ∑ p ∈ P e d, (I j e d p).card) :=
          Finset.sum_le_sum (fun j hj => Nat.mul_le_mul_left _ (hB_card j hj))
      _ = ∑ j ∈ Finset.Ico (J / 2) J, ∑ e ∈ Finset.Icc 1 E, ∑ d ∈ Finset.Icc 1 (D e),
            ∑ p ∈ P e d, 2 ^ (J - j) * (I j e d p).card := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          rw [Finset.mul_sum]
      _ = ∑ e ∈ Finset.Icc 1 E, ∑ j ∈ Finset.Ico (J / 2) J, ∑ d ∈ Finset.Icc 1 (D e),
            ∑ p ∈ P e d, 2 ^ (J - j) * (I j e d p).card := Finset.sum_comm
      _ = ∑ e ∈ Finset.Icc 1 E, ∑ d ∈ Finset.Icc 1 (D e), ∑ j ∈ Finset.Ico (J / 2) J,
            ∑ p ∈ P e d, 2 ^ (J - j) * (I j e d p).card :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ e ∈ Finset.Icc 1 E, ∑ d ∈ Finset.Icc 1 (D e), ∑ p ∈ P e d,
            ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) * (I j e d p).card :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
  have hinner : ∀ e ∈ Finset.Icc 1 E, ∀ d ∈ Finset.Icc 1 (D e), ∀ p ∈ P e d,
      ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) * (I j e d p).card ≤ 2 * (2 ^ (J + 1) / d) := by
    intro e _he d hd p _hp
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    let H : Finset ℕ := (Finset.Ico (J / 2) J).filter (fun j =>
      d * p ^ e < 2 ^ (j + 1) ∧ 2 ^ j < (d + 1) * p ^ e)
    have hH_card : H.card ≤ 2 := c6_dyadic_hits_card_le_two (J / 2) J d (p ^ e) hd_pos
    have hsum_eq : ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) * (I j e d p).card
        = ∑ j ∈ H, 2 ^ (J - j) * (I j e d p).card := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hnotH
      have hI_empty : I j e d p = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        have hn1 := Finset.mem_Ico.mp (Finset.mem_inter.mp hn).1
        have hn2 := Finset.mem_Ico.mp (Finset.mem_inter.mp hn).2
        exact hnotH (Finset.mem_filter.mpr ⟨hj, lt_of_le_of_lt hn2.1 hn1.2, lt_of_le_of_lt hn1.1 hn2.2⟩)
      rw [hI_empty, Finset.card_empty, mul_zero]
    rw [hsum_eq]
    have hterm : ∀ j ∈ H, 2 ^ (J - j) * (I j e d p).card ≤ 2 ^ (J + 1) / d := by
      intro j hjH
      have hj_Ico : j ∈ Finset.Ico (J / 2) J := (Finset.mem_filter.mp hjH).1
      have hj_lt : j < J := (Finset.mem_Ico.mp hj_Ico).2
      have hhit1 : d * p ^ e < 2 ^ (j + 1) := (Finset.mem_filter.mp hjH).2.1
      have hI_le : (I j e d p).card ≤ p ^ e := by
        calc (I j e d p).card
            ≤ (Finset.Ico (d * p ^ e) ((d + 1) * p ^ e)).card :=
              Finset.card_le_card Finset.inter_subset_right
          _ = (d + 1) * p ^ e - d * p ^ e := Nat.card_Ico _ _
          _ = p ^ e := by
              have hadd : (d + 1) * p ^ e = d * p ^ e + p ^ e := by ring
              rw [hadd, Nat.add_sub_cancel_left]
      have hmul_le : 2 ^ (J - j) * p ^ e ≤ 2 ^ (J + 1) / d := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
        calc 2 ^ (J - j) * p ^ e * d
            = 2 ^ (J - j) * (d * p ^ e) := by ring
          _ ≤ 2 ^ (J - j) * 2 ^ (j + 1) := Nat.mul_le_mul_left _ (le_of_lt hhit1)
          _ = 2 ^ (J - j + (j + 1)) := (pow_add 2 _ _).symm
          _ = 2 ^ (J + 1) := by congr 1; omega
      exact le_trans (Nat.mul_le_mul_left _ hI_le) hmul_le
    calc ∑ j ∈ H, 2 ^ (J - j) * (I j e d p).card
        ≤ ∑ _j ∈ H, (2 ^ (J + 1) / d) := Finset.sum_le_sum hterm
      _ = H.card * (2 ^ (J + 1) / d) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * (2 ^ (J + 1) / d) := Nat.mul_le_mul_right _ hH_card
  have hmid : ∀ e ∈ Finset.Icc 1 E, ∀ d ∈ Finset.Icc 1 (D e),
      (J / 3) * ∑ p ∈ P e d, ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) * (I j e d p).card
        ≤ 20 * 2 ^ J * e := by
    intro e he d hd
    have he_pos : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hP_card : (P e d).card * (J / 3) ≤ 5 * e * d := by
      apply c22_toy_multi_root_prime_card_le hd_pos he_pos (by omega : 3 ≤ J) (P e d)
      intro p hp
      exact (Finset.mem_filter.mp hp).2
    have hsum_p : ∑ p ∈ P e d, ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) * (I j e d p).card
        ≤ (P e d).card * (2 * (2 ^ (J + 1) / d)) := by
      calc ∑ p ∈ P e d, ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) * (I j e d p).card
          ≤ ∑ _p ∈ P e d, (2 * (2 ^ (J + 1) / d)) := Finset.sum_le_sum (hinner e he d hd)
        _ = (P e d).card * (2 * (2 ^ (J + 1) / d)) := by rw [Finset.sum_const, smul_eq_mul]
    calc (J / 3) * ∑ p ∈ P e d, ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) * (I j e d p).card
        ≤ (J / 3) * ((P e d).card * (2 * (2 ^ (J + 1) / d))) := Nat.mul_le_mul_left _ hsum_p
      _ = ((P e d).card * (J / 3)) * (2 * (2 ^ (J + 1) / d)) := by ring
      _ ≤ (5 * e * d) * (2 * (2 ^ (J + 1) / d)) := Nat.mul_le_mul_right _ hP_card
      _ = 10 * e * (d * (2 ^ (J + 1) / d)) := by ring
      _ ≤ 10 * e * 2 ^ (J + 1) := Nat.mul_le_mul_left _ (Nat.mul_div_le (2 ^ (J + 1)) d)
      _ = 20 * 2 ^ J * e := by rw [pow_succ]; ring
  calc (J / 3) * ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) * (B j).card
      ≤ (J / 3) * ∑ e ∈ Finset.Icc 1 E, ∑ d ∈ Finset.Icc 1 (D e), ∑ p ∈ P e d,
          ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) * (I j e d p).card :=
        Nat.mul_le_mul_left _ hswap
    _ = ∑ e ∈ Finset.Icc 1 E, ∑ d ∈ Finset.Icc 1 (D e),
          (J / 3) * ∑ p ∈ P e d, ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) * (I j e d p).card := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.mul_sum]
    _ ≤ ∑ e ∈ Finset.Icc 1 E, ∑ _d ∈ Finset.Icc 1 (D e), (20 * 2 ^ J * e) :=
        Finset.sum_le_sum (fun e he => Finset.sum_le_sum (fun d hd => hmid e he d hd))
    _ = ∑ e ∈ Finset.Icc 1 E, 20 * 2 ^ J * (e * D e) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        have hsub : D e + 1 - 1 = D e := Nat.add_sub_cancel (D e) 1
        rw [hsub]
        ring
    _ = 20 * 2 ^ J * ∑ e ∈ Finset.Icc 1 E, e * D e := (Finset.mul_sum _ _ _).symm

private lemma c25_toy_prime_pow_slice_avoidance {j p e n : ℕ}
    (hj : 2 ≤ j) (hp : p.Prime)
    (hn : n ∈ Finset.Ico (5 * 2 ^ (j - 2)) (6 * 2 ^ (j - 2)))
    (hlo : 9 * p ^ e < 10 * 2 ^ j) (hhi : 9 * 2 ^ j < 10 * p ^ e) :
    p ^ e ≤ n ∧ n < 2 * p ^ e ∧
      p ∉ (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors := by
  have hn_lo : 5 * 2 ^ (j - 2) ≤ n := (Finset.mem_Ico.mp hn).1
  have hn_hi : n < 6 * 2 ^ (j - 2) := (Finset.mem_Ico.mp hn).2
  have h2j : 4 * 2 ^ (j - 2) = 2 ^ j := by
    have h1 : 4 * 2 ^ (j - 2) = 2 ^ 2 * 2 ^ (j - 2) := by norm_num
    rw [h1, ← pow_add, show 2 + (j - 2) = j by omega]
  have hpe_le : p ^ e ≤ n := by omega
  have hn_lt : n < 2 * p ^ e := by omega
  have hpow_pos : 0 < 2 ^ (j - 2) := Nat.pos_of_ne_zero (by positivity)
  have hn1 : 1 ≤ n := by omega
  have hlog : Nat.log p n = e := by
    have h1 : e ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hpe_le
    have hlt_pow : n < p ^ (e + 1) := by
      have hp2 : 2 ≤ p := hp.two_le
      have hmul : 2 * p ^ e ≤ p * p ^ e := Nat.mul_le_mul_right (p ^ e) hp2
      rw [pow_succ']
      omega
    have h2 : Nat.log p n < e + 1 := Nat.log_lt_of_lt_pow (by omega) hlt_pow
    omega
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hdiv : n / p ^ e = 1 := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpe_pos).mpr (by omega))
    · exact (Nat.le_div_iff_mul_le hpe_pos).mpr (by omega)
  refine ⟨hpe_le, hn_lt, ?_⟩
  intro hmem
  have hdvd := (c13_mem_primeFactors_gcd_harmA_harmL hn1 hmem).2.2
  rw [c2_prime_dvd_harmA_iff_leading_digit hp hn1, hlog, hdiv] at hdvd
  have hone : (∑ k ∈ Finset.Icc 1 1, (Finset.Icc 1 1).lcm (fun x => x) / k) = 1 := by
    simp
  rw [hone] at hdvd
  exact hp.not_dvd_one hdvd

private lemma c25_positive_density_simultaneous_approx_scales
    (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) {M : ℕ} (hM : 180 ≤ M) :
    let K := ∏ p ∈ F, (9 * p)
    let R := Nat.log 2 (4 * K) + 1
    ∃ J ≥ 2 * M, ∃ G : Finset ℕ,
      G ⊆ Finset.Ico (J / 2) J ∧
      3 * J ≤ 8 * K * R * G.card ∧
      ∀ j ∈ G, ∀ p ∈ F, ∃ e : ℕ, 9 * p ^ e < 10 * 2 ^ j ∧ 9 * 2 ^ j < 10 * p ^ e := by
  classical
  intro K R
  have hK_pos : 0 < K := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : 2 ≤ p := (hF p hp).two_le
    omega
  have hR_pos : 0 < R := Nat.succ_pos _
  -- Step 1: Bucket function b_fn x p < 9 * p via Finset.max'
  let b_set : ℕ → ℕ → Finset ℕ := fun x p =>
    (Finset.range (9 * p)).filter (fun b => 10 ^ b * p ^ Nat.log p (2 ^ x) ≤ 9 ^ b * 2 ^ x)
  have hb_ne : ∀ x p, p.Prime → (b_set x p).Nonempty := by
    intro x p hp
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hp.two_le; omega), ?_⟩⟩
    simpa using Nat.pow_log_le_self p (by positivity : 2 ^ x ≠ 0)
  let b_fn : ℕ → ℕ → ℕ := fun x p =>
    if h : (b_set x p).Nonempty then (b_set x p).max' h else 0
  have hb_spec : ∀ x p, p.Prime →
      b_fn x p < 9 * p ∧
      10 ^ (b_fn x p) * p ^ Nat.log p (2 ^ x) ≤ 9 ^ (b_fn x p) * 2 ^ x ∧
      9 ^ (b_fn x p + 1) * 2 ^ x < 10 ^ (b_fn x p + 1) * p ^ Nat.log p (2 ^ x) := by
    intro x p hp
    have hne := hb_ne x p hp
    have hbf : b_fn x p = (b_set x p).max' hne := by
      dsimp only [b_fn]
      split_ifs
      rfl
    rw [hbf]
    set b := (b_set x p).max' hne
    have hmem : b ∈ b_set x p := Finset.max'_mem (b_set x p) hne
    have hlt : b < 9 * p := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    have hlo : 10 ^ b * p ^ Nat.log p (2 ^ x) ≤ 9 ^ b * 2 ^ x := (Finset.mem_filter.mp hmem).2
    refine ⟨hlt, hlo, ?_⟩
    by_cases hlt1 : b + 1 < 9 * p
    · by_contra hge
      push Not at hge
      have hmem1 : b + 1 ∈ b_set x p :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt1, hge⟩
      have hle : b + 1 ≤ b := Finset.le_max' (b_set x p) (b + 1) hmem1
      omega
    · have heq : b + 1 = 9 * p := by omega
      rw [heq]
      have hbern : 9 ^ (9 * p) * (9 + 9 * p) ≤ 10 ^ (9 * p) * 9 := by
        simpa [show 9 + 1 = 10 by norm_num] using c17_bernoulli_nat 9 (9 * p)
      have hbern' : 9 ^ (9 * p) * (1 + p) ≤ 10 ^ (9 * p) := by
        have h1 : 9 * (9 ^ (9 * p) * (1 + p)) ≤ 9 * 10 ^ (9 * p) := by
          have hl : 9 * (9 ^ (9 * p) * (1 + p)) = 9 ^ (9 * p) * (9 + 9 * p) := by ring
          have hr : 9 * 10 ^ (9 * p) = 10 ^ (9 * p) * 9 := by ring
          rw [hl, hr]
          exact hbern
        exact Nat.le_of_mul_le_mul_left h1 (by norm_num)
      have hpow_gt : 2 ^ x < p * p ^ Nat.log p (2 ^ x) := by
        rw [← pow_succ']
        exact Nat.lt_pow_succ_log_self hp.one_lt (2 ^ x)
      have hmul1 : 9 ^ (9 * p) * 2 ^ x < 9 ^ (9 * p) * (p * p ^ Nat.log p (2 ^ x)) :=
        Nat.mul_lt_mul_of_pos_left hpow_gt (by positivity)
      have hmul2 : 9 ^ (9 * p) * (p * p ^ Nat.log p (2 ^ x)) ≤
          9 ^ (9 * p) * ((1 + p) * p ^ Nat.log p (2 ^ x)) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        omega
      have hmul3 : 9 ^ (9 * p) * ((1 + p) * p ^ Nat.log p (2 ^ x)) ≤
          10 ^ (9 * p) * p ^ Nat.log p (2 ^ x) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ hbern'
      omega
  -- Step 2: Pigeonhole on Finset.range (4 * K * M) -> F.pi (fun p => Finset.range (9 * p))
  let S_dom := Finset.range (4 * K * M)
  let T := F.pi (fun p => Finset.range (9 * p))
  have hT_card : T.card = K := by
    rw [Finset.card_pi]
    apply Finset.prod_congr rfl
    intro p _
    exact Finset.card_range (9 * p)
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  let f : ℕ → (∀ p ∈ F, ℕ) := fun x p _ => b_fn x p
  have hmaps : ∀ x ∈ S_dom, f x ∈ T := by
    intro x _
    rw [Finset.mem_pi]
    intro p hp
    exact Finset.mem_range.mpr (hb_spec x p (hF p hp)).1
  have hfib_sum : S_dom.card = ∑ t ∈ T, (S_dom.filter (fun x => f x = t)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hex_t : ∃ t ∈ T, 4 * M ≤ (S_dom.filter (fun x => f x = t)).card := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hT_ne hall
    simp only [Finset.sum_const, smul_eq_mul, hT_card] at hlt
    have hcard : S_dom.card = 4 * K * M := Finset.card_range _
    rw [← hfib_sum, hcard] at hlt
    have hmul : K * (4 * M) = 4 * K * M := by ring
    omega
  rcases hex_t with ⟨t0, _, ht0_card⟩
  -- Step 3: Shift fiber C by x0 = C.min' to get G_all ⊆ Ico M (4 * K * M) with |G_all| ≥ 3 * M
  set C := S_dom.filter (fun x => f x = t0)
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  set x0 := C.min' hC_ne
  have hx0_mem : x0 ∈ C := Finset.min'_mem C hC_ne
  set C' := C.filter (fun y => x0 + M ≤ y)
  have hC_sub : C ⊆ C' ∪ Finset.Ico x0 (x0 + M) := by
    intro y hy
    have hle : x0 ≤ y := Finset.min'_le C y hy
    by_cases hge : x0 + M ≤ y
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hge⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hle, by omega⟩)
  have hC'_card : 3 * M ≤ C'.card := by
    have h1 := Finset.card_le_card hC_sub
    have h2 := Finset.card_union_le C' (Finset.Ico x0 (x0 + M))
    have h3 : (Finset.Ico x0 (x0 + M)).card = M := by simp
    omega
  set G_all := C'.image (fun y => y - x0)
  have hG_all_card : 3 * M ≤ G_all.card := by
    have hinj : Set.InjOn (fun y => y - x0) C' := by
      intro y1 hy1 y2 hy2 heq
      dsimp only at heq
      have h1 : x0 + M ≤ y1 := (Finset.mem_filter.mp hy1).2
      have h2 : x0 + M ≤ y2 := (Finset.mem_filter.mp hy2).2
      omega
    rw [Finset.card_image_of_injOn hinj]
    exact hC'_card
  have hG_all_sub : G_all ⊆ Finset.Ico M (4 * K * M) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨y, hy, rfl⟩
    have hyC : y ∈ C := (Finset.mem_filter.mp hy).1
    have hyS : y ∈ S_dom := (Finset.mem_filter.mp hyC).1
    have hylt : y < 4 * K * M := Finset.mem_range.mp hyS
    have hyge : x0 + M ≤ y := (Finset.mem_filter.mp hy).2
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hG_all_approx : ∀ j ∈ G_all, ∀ p ∈ F,
      ∃ e : ℕ, 9 * p ^ e < 10 * 2 ^ j ∧ 9 * 2 ^ j < 10 * p ^ e := by
    intro j hj p hp
    rcases Finset.mem_image.mp hj with ⟨y, hy, rfl⟩
    have hyC : y ∈ C := (Finset.mem_filter.mp hy).1
    have hyge : x0 + M ≤ y := (Finset.mem_filter.mp hy).2
    have hxy : x0 ≤ y := by omega
    have hfx : f x0 = t0 := (Finset.mem_filter.mp hx0_mem).2
    have hfy : f y = t0 := (Finset.mem_filter.mp hyC).2
    have hbeq : b_fn x0 p = b_fn y p := by
      have h1 : f x0 p hp = t0 p hp := congrArg (fun g => g p hp) hfx
      have h2 : f y p hp = t0 p hp := congrArg (fun g => g p hp) hfy
      exact h1.trans h2.symm
    have hsp1 := hb_spec x0 p (hF p hp)
    have hsp2 := hb_spec y p (hF p hp)
    rw [← hbeq] at hsp2
    set a1 := Nat.log p (2 ^ x0)
    set a2 := Nat.log p (2 ^ y)
    have ha_le : a1 ≤ a2 :=
      Nat.log_mono_right (Nat.pow_le_pow_right (by norm_num) hxy)
    have hpow_eq : 2 ^ y = 2 ^ x0 * 2 ^ (y - x0) := by
      rw [← pow_add, Nat.add_sub_of_le hxy]
    have hlo2 : (9 + 1) ^ b_fn x0 p * p ^ a2 ≤ 9 ^ b_fn x0 p * (2 ^ x0 * 2 ^ (y - x0)) := by
      rw [← hpow_eq]
      exact hsp2.2.1
    have hhi2 : 9 ^ (b_fn x0 p + 1) * (2 ^ x0 * 2 ^ (y - x0)) < (9 + 1) ^ (b_fn x0 p + 1) * p ^ a2 := by
      rw [← hpow_eq]
      exact hsp2.2.2
    have hrat := c17_bucket_ratio_of_same_bucket (Q := 9) (b := b_fn x0 p)
      (p := p) (p0 := 2) (a1 := a1) (a2 := a2)
      (e0 := y - x0) (X1 := 2 ^ x0)
      (by norm_num) (hF p hp).one_lt.le Nat.one_le_two_pow ha_le
      hsp1.2.1 hsp1.2.2 hlo2 hhi2
    exact ⟨a2 - a1, hrat.2, hrat.1⟩
  -- Step 4: Dyadic cover of G_all by R blocks
  have h2R_gt : 4 * K < 2 ^ R := Nat.lt_pow_succ_log_self (by norm_num) (4 * K)
  have h2R_le : 2 ^ R ≤ 8 * K := by
    have h1 : 2 ^ Nat.log 2 (4 * K) ≤ 4 * K := Nat.pow_log_le_self 2 (by omega)
    have h2 : 2 ^ R = 2 * 2 ^ Nat.log 2 (4 * K) := by
      show 2 ^ (Nat.log 2 (4 * K) + 1) = 2 * 2 ^ Nat.log 2 (4 * K)
      rw [pow_succ']
    omega
  let blk : ℕ → Finset ℕ := fun r =>
    G_all.filter (fun j => 2 ^ r * M ≤ j ∧ j < 2 ^ (r + 1) * M)
  have hcov : G_all ⊆ (Finset.range R).biUnion blk := by
    intro j hj
    have hj_ico := hG_all_sub hj
    have hj_lo : M ≤ j := (Finset.mem_Ico.mp hj_ico).1
    have hj_hi : j < 4 * K * M := (Finset.mem_Ico.mp hj_ico).2
    have hq_pos : 0 < j / M := Nat.div_pos hj_lo (by omega)
    have hq_lt : j / M < 2 ^ R := by
      have h1 : j / M < 4 * K := (Nat.div_lt_iff_lt_mul (by omega)).mpr hj_hi
      omega
    let r := Nat.log 2 (j / M)
    have hr_lt : r < R := Nat.log_lt_of_lt_pow (by omega) hq_lt
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
    refine Finset.mem_filter.mpr ⟨hj, ?_, ?_⟩
    · have h1 : 2 ^ r ≤ j / M := Nat.pow_log_le_self 2 (by omega)
      calc 2 ^ r * M ≤ (j / M) * M := Nat.mul_le_mul_right M h1
        _ ≤ j := Nat.div_mul_le_self j M
    · have h1 : j / M < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) (j / M)
      exact (Nat.div_lt_iff_lt_mul (by omega)).mp h1
  have hsum_ge : 3 * M ≤ ∑ r ∈ Finset.range R, (blk r).card := by
    calc 3 * M ≤ G_all.card := hG_all_card
      _ ≤ ((Finset.range R).biUnion blk).card := Finset.card_le_card hcov
      _ ≤ ∑ r ∈ Finset.range R, (blk r).card := Finset.card_biUnion_le
  have hex_r : ∃ r ∈ Finset.range R, 3 * M ≤ R * (blk r).card := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
    rw [← Finset.mul_sum] at hlt
    have hmul : R * (3 * M) ≤ R * ∑ r ∈ Finset.range R, (blk r).card :=
      Nat.mul_le_mul_left R hsum_ge
    omega
  rcases hex_r with ⟨r, hr, hr_card⟩
  have hr_lt : r < R := Finset.mem_range.mp hr
  refine ⟨2 ^ (r + 1) * M, ?_, blk r, ?_, ?_, ?_⟩
  · have h2le : 2 ≤ 2 ^ (r + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.mul_le_mul_right M h2le
  · intro j hj
    have hcond := (Finset.mem_filter.mp hj).2
    have hhalf : 2 ^ (r + 1) * M / 2 = 2 ^ r * M := by
      have : 2 ^ (r + 1) * M = 2 * (2 ^ r * M) := by rw [pow_succ']; ring
      rw [this, Nat.mul_div_right _ (by norm_num)]
    rw [hhalf]
    exact Finset.mem_Ico.mpr hcond
  · have hpow_le : 2 ^ (r + 1) ≤ 8 * K := by
      calc 2 ^ (r + 1) ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 8 * K := h2R_le
    calc 3 * (2 ^ (r + 1) * M) = 2 ^ (r + 1) * (3 * M) := by ring
      _ ≤ (8 * K) * (R * (blk r).card) := Nat.mul_le_mul hpow_le hr_card
      _ = 8 * K * R * (blk r).card := by ring
  · intro j hj p hp
    exact hG_all_approx j (Finset.mem_filter.mp hj).1 p hp

private lemma c27_coprime_harmL_of_lt {p m : ℕ} (hp : p.Prime) (hm : m < p) :
    Nat.Coprime ((Finset.Icc 1 m).lcm (fun x => x)) p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have h1 : p ^ 1 ∣ (Finset.Icc 1 m).lcm (fun x => x) := by rwa [pow_one]
  have hle := (c2_prime_pow_dvd_harmL_iff (n := m) (e := 1) hp (by omega)).mp h1
  rw [pow_one] at hle
  omega

private lemma c27_zmod_cast_div_eq_mul_inv {p M u : ℕ} (hp : p.Prime)
    (hu : u ∣ M) (hndvd : ¬ p ∣ u) :
    ((M / u : ℕ) : ZMod p) = (M : ZMod p) * (u : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hu0 : (u : ZMod p) ≠ 0 := by
    intro h
    exact hndvd ((ZMod.natCast_eq_zero_iff u p).mp h)
  have hmul : (u : ZMod p) * ((M / u : ℕ) : ZMod p) = (M : ZMod p) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hu]
  calc ((M / u : ℕ) : ZMod p)
      = (u : ZMod p)⁻¹ * ((u : ZMod p) * ((M / u : ℕ) : ZMod p)) := by
          rw [inv_mul_cancel_left₀ hu0]
    _ = (u : ZMod p)⁻¹ * (M : ZMod p) := by rw [hmul]
    _ = (M : ZMod p) * (u : ZMod p)⁻¹ := mul_comm _ _

private lemma c27_harmL_pos (m : ℕ) : 0 < (Finset.Icc 1 m).lcm (fun x => x) := by
  refine Nat.pos_of_ne_zero ?_
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨x, hx, hx0⟩
  rw [Finset.mem_Icc] at hx
  omega

private lemma c27_stageE_top_layer {p e n M : ℕ} (hp : p.Prime)
    (hL : (Finset.Icc 1 n).lcm (fun x => x) = p ^ e * M) :
    let d := n / p ^ e
    (Finset.Icc 1 d).lcm (fun x => x) *
      (∑ i ∈ (Finset.Icc 1 n).filter (fun i => p ^ e ∣ i),
        (Finset.Icc 1 n).lcm (fun x => x) / i) =
      M * ∑ k ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / k := by
  intro d
  have hpe_pos : 0 < p ^ e := Nat.pow_pos hp.pos
  have hbij : ∑ i ∈ (Finset.Icc 1 n).filter (fun i => p ^ e ∣ i),
      (Finset.Icc 1 n).lcm (fun x => x) / i =
      ∑ k ∈ Finset.Icc 1 d, M / k := by
    refine Finset.sum_nbij' (fun i => i / p ^ e) (fun k => p ^ e * k) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      rw [Finset.mem_Icc]
      exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hi.2) hpe_pos, Nat.div_le_div_right hi.1.2⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hpe_pos (by omega), ?_⟩, dvd_mul_right _ _⟩
      exact le_trans (Nat.mul_le_mul_left _ hk.2) (Nat.mul_div_le n (p ^ e))
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact Nat.mul_div_cancel' hi.2
    · intro k _
      exact Nat.mul_div_cancel_left k hpe_pos
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [hL]
      have hi_eq : i = p ^ e * (i / p ^ e) := (Nat.mul_div_cancel' hi.2).symm
      conv_lhs => rw [hi_eq]
      rw [Nat.mul_div_mul_left M (i / p ^ e) hpe_pos]
  rw [hbij, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk_dvd_Ld : k ∣ (Finset.Icc 1 d).lcm (fun x => x) :=
    Finset.dvd_lcm (Finset.mem_Icc.mpr hk)
  have hk_dvd_M : k ∣ M := by
    have hmem : p ^ e * k ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      exact ⟨Nat.mul_pos hpe_pos (by omega), le_trans (Nat.mul_le_mul_left _ hk.2) (Nat.mul_div_le n (p ^ e))⟩
    have hdvd : p ^ e * k ∣ p ^ e * M := by
      rw [← hL]
      exact Finset.dvd_lcm hmem
    exact (Nat.mul_dvd_mul_iff_left hpe_pos).mp hdvd
  have hmul : (Finset.Icc 1 d).lcm (fun x => x) * (M / k) * k =
      M * ((Finset.Icc 1 d).lcm (fun x => x) / k) * k := by
    rw [Nat.mul_assoc, Nat.div_mul_cancel hk_dvd_M, Nat.mul_assoc, Nat.div_mul_cancel hk_dvd_Ld,
      Nat.mul_comm]
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) hmul

private lemma c27_sq_dvd_div_of_not_dvd_pow_sub_one_v2 {p e L i : ℕ} (hp : p.Prime)
    (he : 2 ≤ e) (hLpos : 0 < L) (hipos : 0 < i) (hiL : i ∣ L)
    (hpeL : p ^ e ∣ L) (hnot : ¬ p ^ (e - 1) ∣ i) :
    p ^ 2 ∣ L / i := by
  have hdiv_pos : 0 < L / i := Nat.div_pos (Nat.le_of_dvd hLpos hiL) hipos
  rw [hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hdiv_pos)]
  rw [Nat.factorization_div hiL, Finsupp.tsub_apply]
  have hLfac : e ≤ L.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hLpos)).mp hpeL
  have hifac : i.factorization p < e - 1 := by
    by_contra hge
    exact hnot ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hipos)).mpr (Nat.le_of_not_lt hge))
  omega

private lemma c27_not_prime_dvd_prod {α : Type*} {p : ℕ} (hp : p.Prime) (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, ¬ p ∣ f x) : ¬ p ∣ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact hf a (Finset.mem_insert_self a s) h1
    · exact ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) h2

private lemma c27_not_prime_dvd_harmL_of_lt {p d : ℕ} (hp : p.Prime) (hd : d < p) :
    ¬ p ∣ (Finset.Icc 1 d).lcm (fun x => x) := by
  have hdvd_prod : (Finset.Icc 1 d).lcm (fun x => x) ∣ ∏ x ∈ Finset.Icc 1 d, x := by
    refine Finset.lcm_dvd ?_
    intro x hx
    exact Finset.dvd_prod_of_mem (fun y => y) hx
  intro h
  have hprod : p ∣ ∏ x ∈ Finset.Icc 1 d, x := dvd_trans h hdvd_prod
  refine c27_not_prime_dvd_prod hp (Finset.Icc 1 d) (fun x => x) ?_ hprod
  intro x hx hpx
  rw [Finset.mem_Icc] at hx
  have hle : p ≤ x := Nat.le_of_dvd (by omega) hpx
  omega

private lemma c27_harmL_factor_prime_pow {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    ∃ M : ℕ, (Finset.Icc 1 n).lcm (fun x => x) = p ^ Nat.log p n * M ∧ ¬ p ∣ M := by
  set e := Nat.log p n
  set L := (Finset.Icc 1 n).lcm (fun x => x)
  have hpe_dvd : p ^ e ∣ L := by
    have hmem : p ^ e ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      exact ⟨Nat.pow_pos hp.pos, Nat.pow_log_le_self p (by omega)⟩
    exact Finset.dvd_lcm hmem
  refine ⟨L / p ^ e, (Nat.mul_div_cancel' hpe_dvd).symm, ?_⟩
  set B := ∏ y ∈ Finset.Icc 1 n, (y / p ^ (y.factorization p))
  have hB_not : ¬ p ∣ B := by
    refine c27_not_prime_dvd_prod hp (Finset.Icc 1 n) (fun y => y / p ^ (y.factorization p)) ?_
    intro y hy hpy
    rw [Finset.mem_Icc] at hy
    have hy0 : y ≠ 0 := by omega
    have hpow_dvd : p ^ (y.factorization p) ∣ y :=
      (hp.pow_dvd_iff_le_factorization hy0).mpr le_rfl
    have hmul_dvd : p ^ (y.factorization p + 1) ∣ y := by
      rw [pow_succ]
      have h1 : p ^ (y.factorization p) * p ∣ p ^ (y.factorization p) * (y / p ^ (y.factorization p)) :=
        Nat.mul_dvd_mul_left _ hpy
      rwa [Nat.mul_div_cancel' hpow_dvd] at h1
    have hle : y.factorization p + 1 ≤ y.factorization p :=
      (hp.pow_dvd_iff_le_factorization hy0).mp hmul_dvd
    omega
  have hL_dvd : L ∣ p ^ e * B := by
    refine Finset.lcm_dvd ?_
    intro y hy
    rw [Finset.mem_Icc] at hy
    have hy0 : y ≠ 0 := by omega
    have hpow_dvd : p ^ (y.factorization p) ∣ y :=
      (hp.pow_dvd_iff_le_factorization hy0).mpr le_rfl
    have hfac_le : y.factorization p ≤ e := by
      have hlt : p ^ (y.factorization p) < p ^ (e + 1) :=
        lt_of_le_of_lt (le_trans (Nat.le_of_dvd (by omega) hpow_dvd) hy.2)
          (Nat.lt_pow_succ_log_self hp.one_lt n)
      have hlt' : y.factorization p < e + 1 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
      omega
    have h1 : p ^ (y.factorization p) ∣ p ^ e := Nat.pow_dvd_pow p hfac_le
    have h2 : y / p ^ (y.factorization p) ∣ B :=
      Finset.dvd_prod_of_mem (fun z => z / p ^ (z.factorization p)) (Finset.mem_Icc.mpr hy)
    have h3 : p ^ (y.factorization p) * (y / p ^ (y.factorization p)) ∣ p ^ e * B :=
      Nat.mul_dvd_mul h1 h2
    rwa [Nat.mul_div_cancel' hpow_dvd] at h3
  have hM_dvd : L / p ^ e ∣ B := by
    have h1 : p ^ e * (L / p ^ e) ∣ p ^ e * B := by
      rwa [Nat.mul_div_cancel' hpe_dvd]
    exact (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos)).mp h1
  intro hpM
  exact hB_not (dvd_trans hpM hM_dvd)

private lemma c28_odd_prime_inv_sum_zero {p : ℕ} (hp : p.Prime) (hodd : 3 ≤ p) :
    ∑ t ∈ Finset.Icc 1 (p - 1), (t : ZMod p)⁻¹ = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hS : ∑ t ∈ Finset.Icc 1 (p - 1), (t : ZMod p)⁻¹ =
      ∑ t ∈ Finset.Icc 1 (p - 1), -((t : ZMod p)⁻¹) := by
    refine Finset.sum_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_Icc] at ht ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_Icc] at ha hb
      omega
    · intro b hb
      refine ⟨p - b, ?_, ?_⟩
      · simp only [Finset.mem_Icc] at hb ⊢
        omega
      · simp only [Finset.mem_Icc] at hb
        omega
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      have hcast : ((p - t : ℕ) : ZMod p) = -(t : ZMod p) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        rfl
      have h1 : (((p - t : ℕ) : ZMod p))⁻¹ = -((t : ZMod p)⁻¹) := by
        rw [hcast]
        exact inv_neg
      exact (neg_neg ((t : ZMod p)⁻¹)).symm.trans (congrArg Neg.neg h1.symm)
  have h2S : (2 : ZMod p) * (∑ t ∈ Finset.Icc 1 (p - 1), (t : ZMod p)⁻¹) = 0 := by
    rw [two_mul]
    calc (∑ t ∈ Finset.Icc 1 (p - 1), (t : ZMod p)⁻¹) +
          (∑ t ∈ Finset.Icc 1 (p - 1), (t : ZMod p)⁻¹)
        = (∑ t ∈ Finset.Icc 1 (p - 1), (t : ZMod p)⁻¹) +
          (∑ t ∈ Finset.Icc 1 (p - 1), -((t : ZMod p)⁻¹)) := congrArg _ hS
      _ = ∑ t ∈ Finset.Icc 1 (p - 1), ((t : ZMod p)⁻¹ + -((t : ZMod p)⁻¹)) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ _t ∈ Finset.Icc 1 (p - 1), (0 : ZMod p) :=
          Finset.sum_congr rfl fun t _ => add_neg_cancel _
      _ = 0 := Finset.sum_const_zero
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  exact (mul_eq_zero.mp h2S).resolve_left h2ne

private lemma c29_stageE_mid_layer_split_zmod {p e n M : ℕ} (hp : p.Prime) (hodd : 3 ≤ p) (he : 2 ≤ e)
    (hL : (Finset.Icc 1 n).lcm (fun x => x) = p ^ e * M) :
    let d_e := n / p ^ e
    let d_1 := (n % p ^ e) / p ^ (e - 1)
    let U := (Finset.Icc 1 (d_e * p + d_1)).filter (fun u => ¬ p ∣ u)
    (∑ i ∈ (Finset.Icc 1 n).filter (fun i => p ^ (e - 1) ∣ i ∧ ¬ p ^ e ∣ i),
        (Finset.Icc 1 n).lcm (fun x => x) / i) = p * (∑ u ∈ U, M / u) ∧
    ((∑ u ∈ U, M / u : ℕ) : ZMod p) = (M : ZMod p) * ∑ t ∈ Finset.Icc 1 d_1, (t : ZMod p)⁻¹ := by
  intro d_e d_1 U
  have hp_pos : 0 < p := hp.pos
  have hpe1_pos : 0 < p ^ (e - 1) := pow_pos hp_pos _
  have hpe_eq : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ e by omega), pow_succ]
  have hpe_pos : 0 < p ^ e := pow_pos hp_pos _
  have hdiv_eq : n / p ^ (e - 1) = d_e * p + d_1 := by
    have hn_eq : n = p ^ (e - 1) * (d_e * p) + n % p ^ e := by
      have h1 := Nat.div_add_mod n (p ^ e)
      dsimp only [d_e]
      calc n = p ^ e * (n / p ^ e) + n % p ^ e := h1.symm
        _ = (p ^ (e - 1) * p) * (n / p ^ e) + n % p ^ e := by rw [hpe_eq]
        _ = p ^ (e - 1) * ((n / p ^ e) * p) + n % p ^ e := by ring
    conv_lhs => rw [hn_eq]
    rw [Nat.mul_add_div hpe1_pos]
  have hd1_lt : d_1 < p := by
    dsimp only [d_1]
    rw [Nat.div_lt_iff_lt_mul hpe1_pos, mul_comm, ← hpe_eq]
    exact Nat.mod_lt n hpe_pos
  have hu_dvd_M : ∀ u ∈ U, u ∣ M := by
    intro u hu
    simp only [U, Finset.mem_filter, Finset.mem_Icc] at hu
    have hi_le : p ^ (e - 1) * u ≤ n := by
      have h1 : p ^ (e - 1) * u ≤ p ^ (e - 1) * (n / p ^ (e - 1)) := by
        apply Nat.mul_le_mul_left
        rw [hdiv_eq]
        exact hu.1.2
      exact le_trans h1 (Nat.mul_div_le n (p ^ (e - 1)))
    have hi_pos : 1 ≤ p ^ (e - 1) * u := Nat.mul_pos hpe1_pos hu.1.1
    have hi_dvd_L : p ^ (e - 1) * u ∣ (Finset.Icc 1 n).lcm (fun x => x) :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hi_pos, hi_le⟩)
    rw [hL, hpe_eq, mul_assoc] at hi_dvd_L
    have hu_dvd_pM : u ∣ p * M := (Nat.mul_dvd_mul_iff_left hpe1_pos).mp hi_dvd_L
    have hcop : Nat.Coprime u p := (hp.coprime_iff_not_dvd.mpr hu.2).symm
    exact hcop.dvd_of_dvd_mul_left hu_dvd_pM
  constructor
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_nbij (fun u => p ^ (e - 1) * u) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [U, Finset.mem_filter, Finset.mem_Icc] at hu
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.mul_pos hpe1_pos hu.1.1, ?_⟩, dvd_mul_right _ _, ?_⟩
      · have h1 : p ^ (e - 1) * u ≤ p ^ (e - 1) * (n / p ^ (e - 1)) := by
          apply Nat.mul_le_mul_left
          rw [hdiv_eq]
          exact hu.1.2
        exact le_trans h1 (Nat.mul_div_le n (p ^ (e - 1)))
      · rw [hpe_eq, Nat.mul_dvd_mul_iff_left hpe1_pos]
        exact hu.2
    · intro u1 _ u2 _ h
      exact Nat.eq_of_mul_eq_mul_left hpe1_pos h
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi
      rcases hi.2.1 with ⟨u, rfl⟩
      refine ⟨u, ?_, rfl⟩
      simp only [Finset.mem_coe, U, Finset.mem_filter, Finset.mem_Icc]
      have hu_pos : 1 ≤ u := by
        rcases Nat.eq_zero_or_pos u with rfl | hpos
        · have := hi.1.1; simp at this
        · exact hpos
      have hu_le : u ≤ d_e * p + d_1 := by
        rw [← hdiv_eq]
        exact (Nat.le_div_iff_mul_le hpe1_pos).mpr (by simpa [mul_comm] using hi.1.2)
      have hndvd : ¬ p ∣ u := by
        intro hpu
        apply hi.2.2
        rw [hpe_eq]
        exact mul_dvd_mul_left (p ^ (e - 1)) hpu
      exact ⟨⟨hu_pos, hu_le⟩, hndvd⟩
    · intro u hu
      rw [hL, hpe_eq, mul_assoc, Nat.mul_div_mul_left _ _ hpe1_pos,
        Nat.mul_div_assoc p (hu_dvd_M u hu)]
  · rw [Nat.cast_sum, Finset.mul_sum]
    have hterm : ∀ u ∈ U, ((M / u : ℕ) : ZMod p) = (M : ZMod p) * (u : ZMod p)⁻¹ := by
      intro u hu
      have hndvd : ¬ p ∣ u := (Finset.mem_filter.mp hu).2
      exact c27_zmod_cast_div_eq_mul_inv hp (hu_dvd_M u hu) hndvd
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not U (fun u => u ≤ d_e * p)]
    have hfull : ∑ u ∈ U.filter (fun u => u ≤ d_e * p), (u : ZMod p)⁻¹ = 0 := by
      have hbij : ∑ mt ∈ Finset.range d_e ×ˢ Finset.Icc 1 (p - 1),
          ((mt.1 * p + mt.2 : ℕ) : ZMod p)⁻¹ =
          ∑ u ∈ U.filter (fun u => u ≤ d_e * p), (u : ZMod p)⁻¹ := by
        refine Finset.sum_nbij (fun mt : ℕ × ℕ => mt.1 * p + mt.2) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro mt hmt
          simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hmt
          simp only [U, Finset.mem_filter, Finset.mem_Icc]
          have hle_dep : mt.1 * p + mt.2 ≤ d_e * p := by
            have h1 : mt.1 + 1 ≤ d_e := hmt.1
            have h2 : mt.2 ≤ p := by omega
            calc mt.1 * p + mt.2 ≤ mt.1 * p + p := Nat.add_le_add_left h2 _
              _ = (mt.1 + 1) * p := by ring
              _ ≤ d_e * p := Nat.mul_le_mul_right p h1
          have hndvd : ¬ p ∣ mt.1 * p + mt.2 := by
            rw [Nat.dvd_add_right (dvd_mul_left p mt.1)]
            intro hpt
            have hle := Nat.le_of_dvd (by omega) hpt
            omega
          exact ⟨⟨⟨by omega, le_trans hle_dep (Nat.le_add_right _ _)⟩, hndvd⟩, hle_dep⟩
        · intro a ha b hb hab
          dsimp only at hab
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at ha hb
          have ht_eq : a.2 = b.2 := by
            have hmod := congrArg (· % p) hab
            rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
            exact hmod
          have hm_eq : a.1 = b.1 := by
            rw [ht_eq] at hab
            have hmul : a.1 * p = b.1 * p := Nat.add_right_cancel hab
            exact Nat.eq_of_mul_eq_mul_right hp_pos hmul
          exact Prod.ext hm_eq ht_eq
        · intro u hu
          simp only [Finset.mem_coe, U, Finset.mem_filter, Finset.mem_Icc] at hu
          refine ⟨(u / p, u % p), ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
            have hne : u ≠ d_e * p := by
              intro heq
              apply hu.1.2
              rw [heq]
              exact dvd_mul_left p d_e
            have hlt : u < d_e * p := lt_of_le_of_ne hu.2 hne
            have hdiv_lt : u / p < d_e := (Nat.div_lt_iff_lt_mul hp_pos).mpr hlt
            have hmod_ne : u % p ≠ 0 := by
              intro h0
              exact hu.1.2 (Nat.dvd_of_mod_eq_zero h0)
            have hmod_lt : u % p < p := Nat.mod_lt u hp_pos
            exact ⟨hdiv_lt, by omega, by omega⟩
          · dsimp only
            rw [mul_comm]
            exact Nat.div_add_mod u p
      rw [← hbij, Finset.sum_product]
      apply Finset.sum_eq_zero
      intro m _
      have hinner : ∑ t ∈ Finset.Icc 1 (p - 1), ((m * p + t : ℕ) : ZMod p)⁻¹ =
          ∑ t ∈ Finset.Icc 1 (p - 1), (t : ZMod p)⁻¹ := by
        apply Finset.sum_congr rfl
        intro t _
        simp [Nat.cast_add, Nat.cast_mul]
      rw [hinner]
      exact c28_odd_prime_inv_sum_zero hp hodd
    have hpart : ∑ u ∈ U.filter (fun u => ¬ u ≤ d_e * p), (u : ZMod p)⁻¹ =
        ∑ t ∈ Finset.Icc 1 d_1, (t : ZMod p)⁻¹ := by
      symm
      refine Finset.sum_nbij (fun t => d_e * p + t) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_Icc] at ht
        simp only [U, Finset.mem_filter, Finset.mem_Icc]
        have hndvd : ¬ p ∣ d_e * p + t := by
          rw [Nat.dvd_add_right (dvd_mul_left p d_e)]
          intro hpt
          have hle := Nat.le_of_dvd (by omega) hpt
          omega
        exact ⟨⟨⟨by omega, by omega⟩, hndvd⟩, by omega⟩
      · intro t1 _ t2 _ h
        dsimp only at h
        omega
      · intro u hu
        simp only [Finset.mem_coe, U, Finset.mem_filter, Finset.mem_Icc] at hu
        refine ⟨u - d_e * p, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Icc]
          omega
        · dsimp only
          omega
      · intro t _
        simp [Nat.cast_add, Nat.cast_mul]
    rw [hfull, zero_add, hpart]

private theorem c29_prime_sq_dvd_harmA_iff_two_digits {p n : ℕ} (hp : p.Prime) (hodd : 3 ≤ p)
    (hn : p ^ 2 ≤ n) :
    let e := Nat.log p n
    let d_e := n / p ^ e
    let d_1 := (n % p ^ e) / p ^ (e - 1)
    p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i) ↔
    p ^ 2 ∣ ((∑ i ∈ Finset.Icc 1 d_e, (Finset.Icc 1 d_e).lcm (fun x => x) / i) *
              (Finset.Icc 1 d_1).lcm (fun x => x) +
            p * (Finset.Icc 1 d_e).lcm (fun x => x) *
              (∑ i ∈ Finset.Icc 1 d_1, (Finset.Icc 1 d_1).lcm (fun x => x) / i)) := by
  intro e d_e d_1
  have hp1 : 1 < p := hp.one_lt
  have hp_pos : 0 < p := hp.pos
  have he : 2 ≤ e := Nat.le_log_of_pow_le hp1 hn
  have hn1 : 1 ≤ n := le_trans (by nlinarith) hn
  have hpe_pos : 0 < p ^ e := pow_pos hp_pos e
  have hpe1_pos : 0 < p ^ (e - 1) := pow_pos hp_pos (e - 1)
  have hpe_eq : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ e by omega), pow_succ]
  have hde_lt : d_e < p := by
    dsimp only [d_e]
    rw [Nat.div_lt_iff_lt_mul hpe_pos, mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self hp1 n
  have hd1_lt : d_1 < p := by
    dsimp only [d_1]
    rw [Nat.div_lt_iff_lt_mul hpe1_pos, mul_comm, ← hpe_eq]
    exact Nat.mod_lt n hpe_pos
  rcases c27_harmL_factor_prime_pow hp hn1 with ⟨M, hL, hndvdM⟩
  set L_n := (Finset.Icc 1 n).lcm (fun x => x)
  set L_de := (Finset.Icc 1 d_e).lcm (fun x => x)
  set A_de := ∑ i ∈ Finset.Icc 1 d_e, L_de / i
  set L_d1 := (Finset.Icc 1 d_1).lcm (fun x => x)
  set A_d1 := ∑ i ∈ Finset.Icc 1 d_1, L_d1 / i
  set S_top := ∑ i ∈ (Finset.Icc 1 n).filter (fun i => p ^ e ∣ i), L_n / i
  set S_mid := ∑ i ∈ (Finset.Icc 1 n).filter (fun i => p ^ (e - 1) ∣ i ∧ ¬ p ^ e ∣ i), L_n / i
  set S_low := ∑ i ∈ (Finset.Icc 1 n).filter (fun i => ¬ p ^ (e - 1) ∣ i), L_n / i
  have hdecomp : (∑ i ∈ Finset.Icc 1 n, L_n / i) = S_top + S_mid + S_low := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun i => p ^ (e - 1) ∣ i)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 n).filter (fun i => p ^ (e - 1) ∣ i))
      (fun i => p ^ e ∣ i)]
    congr 1
    · congr 1
      ext i
      simp only [Finset.mem_filter]
      constructor
      · intro h; exact ⟨h.1.1, h.2⟩
      · intro h
        exact ⟨⟨h.1, dvd_trans (pow_dvd_pow p (Nat.sub_le e 1)) h.2⟩, h.2⟩
    · congr 1
      ext i
      simp only [Finset.mem_filter, and_assoc]
  have hp2_low : p ^ 2 ∣ S_low := by
    apply Finset.dvd_sum
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    exact c27_sq_dvd_div_of_not_dvd_pow_sub_one_v2 hp he (c27_harmL_pos n)
      hi.1.1 (Finset.dvd_lcm (Finset.mem_Icc.mpr hi.1)) ⟨M, hL⟩ hi.2
  rw [hdecomp, Nat.dvd_add_left hp2_low]
  have hcop_L : Nat.Coprime (L_de * L_d1) (p ^ 2) :=
    ((c27_coprime_harmL_of_lt hp hde_lt).mul_left (c27_coprime_harmL_of_lt hp hd1_lt)).pow_right 2
  have hcop_M : Nat.Coprime M (p ^ 2) :=
    (hp.coprime_iff_not_dvd.mpr hndvdM).symm.pow_right 2
  have hiff_lhs : p ^ 2 ∣ (S_top + S_mid) ↔ p ^ 2 ∣ (L_de * L_d1) * (S_top + S_mid) := by
    constructor
    · intro h; exact dvd_mul_of_dvd_right h _
    · intro h; exact hcop_L.symm.dvd_of_dvd_mul_left h
  have hiff_rhs : p ^ 2 ∣ (A_de * L_d1 + p * L_de * A_d1) ↔
      p ^ 2 ∣ M * (A_de * L_d1 + p * L_de * A_d1) := by
    constructor
    · intro h; exact dvd_mul_of_dvd_right h _
    · intro h; exact hcop_M.symm.dvd_of_dvd_mul_left h
  rw [hiff_lhs, hiff_rhs, ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  suffices hcong : (((L_de * L_d1) * (S_top + S_mid) : ℕ) : ZMod (p ^ 2)) =
      ((M * (A_de * L_d1 + p * L_de * A_d1) : ℕ) : ZMod (p ^ 2)) by
    rw [hcong]
  have htop : L_de * S_top = M * A_de := c27_stageE_top_layer hp hL
  have htop' : (L_de * L_d1) * S_top = M * (A_de * L_d1) := by
    calc (L_de * L_d1) * S_top = L_d1 * (L_de * S_top) := by ring
      _ = L_d1 * (M * A_de) := by rw [htop]
      _ = M * (A_de * L_d1) := by ring
  have hmid := c29_stageE_mid_layer_split_zmod hp hodd he hL
  set U := (Finset.Icc 1 (d_e * p + d_1)).filter (fun u => ¬ p ∣ u)
  set S_U := ∑ u ∈ U, M / u
  have hS_mid_eq : S_mid = p * S_U := hmid.1
  have hS_U_zmod : (S_U : ZMod p) = (M : ZMod p) * ∑ t ∈ Finset.Icc 1 d_1, (t : ZMod p)⁻¹ := hmid.2
  have hAd1_zmod : (A_d1 : ZMod p) = (L_d1 : ZMod p) * ∑ t ∈ Finset.Icc 1 d_1, (t : ZMod p)⁻¹ := by
    dsimp only [A_d1]
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_Icc] at ht
    have htdvd : t ∣ L_d1 := Finset.dvd_lcm (Finset.mem_Icc.mpr ht)
    have htndvd : ¬ p ∣ t := by
      intro hpt
      have hle := Nat.le_of_dvd (by omega) hpt
      omega
    exact c27_zmod_cast_div_eq_mul_inv hp htdvd htndvd
  have hmod_p : ((L_d1 * S_U : ℕ) : ZMod p) = ((M * A_d1 : ℕ) : ZMod p) := by
    push_cast
    rw [hS_U_zmod, hAd1_zmod]
    ring
  have hmod_p2 : ((p * (L_d1 * S_U) : ℕ) : ZMod (p ^ 2)) = ((p * (M * A_d1) : ℕ) : ZMod (p ^ 2)) := by
    have hmeq : L_d1 * S_U % p = M * A_d1 % p := (ZMod.natCast_eq_natCast_iff _ _ p).mp hmod_p
    have hmeq2 : p * (L_d1 * S_U) ≡ p * (M * A_d1) [MOD p ^ 2] := by
      change p * (L_d1 * S_U) % (p ^ 2) = p * (M * A_d1) % (p ^ 2)
      rw [sq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmeq]
    exact (ZMod.natCast_eq_natCast_iff _ _ (p ^ 2)).mpr hmeq2
  have hmid' : (((L_de * L_d1) * S_mid : ℕ) : ZMod (p ^ 2)) =
      ((M * (p * L_de * A_d1) : ℕ) : ZMod (p ^ 2)) := by
    have h1 : (L_de * L_d1) * S_mid = L_de * (p * (L_d1 * S_U)) := by
      rw [hS_mid_eq]; ring
    have h2 : M * (p * L_de * A_d1) = L_de * (p * (M * A_d1)) := by ring
    calc (((L_de * L_d1) * S_mid : ℕ) : ZMod (p ^ 2))
        = ((L_de * (p * (L_d1 * S_U)) : ℕ) : ZMod (p ^ 2)) := by rw [h1]
      _ = (L_de : ZMod (p ^ 2)) * ((p * (L_d1 * S_U) : ℕ) : ZMod (p ^ 2)) := Nat.cast_mul _ _
      _ = (L_de : ZMod (p ^ 2)) * ((p * (M * A_d1) : ℕ) : ZMod (p ^ 2)) := by rw [hmod_p2]
      _ = ((L_de * (p * (M * A_d1)) : ℕ) : ZMod (p ^ 2)) := (Nat.cast_mul _ _).symm
      _ = ((M * (p * L_de * A_d1) : ℕ) : ZMod (p ^ 2)) := by rw [h2]
  have hmul1 : (L_de * L_d1) * (S_top + S_mid) = (L_de * L_d1) * S_top + (L_de * L_d1) * S_mid := by
    ring
  have hmul2 : M * (A_de * L_d1 + p * L_de * A_d1) = M * (A_de * L_d1) + M * (p * L_de * A_d1) := by
    ring
  rw [hmul1, hmul2, Nat.cast_add, Nat.cast_add, htop', hmid']

private noncomputable def c30_gapPolyZMod (p g : ℕ) : Polynomial (ZMod p) :=
  ∑ i ∈ Finset.Icc 1 g, ∏ j ∈ (Finset.Icc 1 g).erase i,
    (Polynomial.X + Polynomial.C (j : ZMod p))

private lemma c30_card_shifted_gap_le {p g : ℕ} (hp : p.Prime) (hg1 : 1 ≤ g) (hgp : g < p) (c : ZMod p) :
    ((Finset.range p).filter (fun d =>
      d + g < p ∧
      (∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) = c ∧
      (∑ k ∈ Finset.Icc 1 (d + g), (k : ZMod p)⁻¹) = c)).card ≤ g - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let Q : Polynomial (ZMod p) := c30_gapPolyZMod p g
  have hterm_monic : ∀ i ∈ Finset.Icc 1 g,
      (∏ j ∈ (Finset.Icc 1 g).erase i, (Polynomial.X + Polynomial.C (j : ZMod p))).Monic := by
    intro i _
    exact Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)
  have hterm_deg : ∀ i ∈ Finset.Icc 1 g,
      (∏ j ∈ (Finset.Icc 1 g).erase i, (Polynomial.X + Polynomial.C (j : ZMod p))).natDegree = g - 1 := by
    intro i hi
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.card_erase_of_mem hi, Nat.card_Icc]
    omega
  have hQ_deg : Q.natDegree ≤ g - 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi => (hterm_deg i hi).le⟩
  have hQ_coeff : Q.coeff (g - 1) = (g : ZMod p) := by
    dsimp only [Q, c30_gapPolyZMod]
    rw [Polynomial.finsetSum_coeff]
    have h1 : ∀ i ∈ Finset.Icc 1 g,
        (∏ j ∈ (Finset.Icc 1 g).erase i, (Polynomial.X + Polynomial.C (j : ZMod p))).coeff (g - 1) = 1 := by
      intro i hi
      rw [← hterm_deg i hi]
      exact (hterm_monic i hi).leadingCoeff
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc]
    have hsub : g + 1 - 1 = g := by omega
    rw [hsub, nsmul_eq_mul, mul_one]
  have hg_ne : (g : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hQ_coeff
    exact hg_ne hQ_coeff.symm
  let S := (Finset.range p).filter (fun d =>
    d + g < p ∧
    (∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) = c ∧
    (∑ k ∈ Finset.Icc 1 (d + g), (k : ZMod p)⁻¹) = c)
  have hcard_le : S.card ≤ Q.roots.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun d : ℕ => (d : ZMod p)) ?_ ?_
    · intro d hd
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hd
      rcases hd with ⟨hdp, hdg, h1, h2⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
      have hsplit : Finset.Icc 1 (d + g) = Finset.Icc 1 d ∪ Finset.Icc (d + 1) (d + g) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 d) (Finset.Icc (d + 1) (d + g)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2
        omega
      have hdiff : ∑ k ∈ Finset.Icc (d + 1) (d + g), (k : ZMod p)⁻¹ = 0 := by
        rw [hsplit, Finset.sum_union hdisj, h1] at h2
        exact add_left_cancel (h2.trans (add_zero c).symm)
      have hshift : ∑ i ∈ Finset.Icc 1 g, ((d + i : ℕ) : ZMod p)⁻¹ = 0 := by
        have hbij : ∑ i ∈ Finset.Icc 1 g, ((d + i : ℕ) : ZMod p)⁻¹ =
            ∑ k ∈ Finset.Icc (d + 1) (d + g), (k : ZMod p)⁻¹ := by
          refine Finset.sum_bij (fun i _ => d + i) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
          · intro i1 _ i2 _ heq; omega
          · intro k hk; refine ⟨k - d, ?_, ?_⟩ <;> (simp only [Finset.mem_Icc] at hk ⊢; omega)
          · intro i _; rfl
        rw [hbij, hdiff]
      have heval : Q.eval (d : ZMod p) =
          ∑ i ∈ Finset.Icc 1 g, ∏ j ∈ (Finset.Icc 1 g).erase i, ((d + j : ℕ) : ZMod p) := by
        dsimp only [Q, c30_gapPolyZMod]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add]
      rw [heval]
      have hprod_mul :
          (∏ j ∈ Finset.Icc 1 g, ((d + j : ℕ) : ZMod p)) *
            (∑ i ∈ Finset.Icc 1 g, ((d + i : ℕ) : ZMod p)⁻¹) =
          ∑ i ∈ Finset.Icc 1 g, ∏ j ∈ (Finset.Icc 1 g).erase i, ((d + j : ℕ) : ZMod p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hdi_ne : ((d + i : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          rw [ZMod.natCast_eq_zero_iff] at h0
          simp only [Finset.mem_Icc] at hi
          exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)
        rw [← Finset.mul_prod_erase _ _ hi, mul_comm (((d + i : ℕ) : ZMod p)), mul_assoc,
          mul_inv_cancel₀ hdi_ne, mul_one]
      rw [← hprod_mul, hshift, mul_zero]
    · intro d1 hd1 d2 hd2 heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hd1 hd2
      have h1 := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hd1.1, ZMod.val_natCast_of_lt hd2.1] at h1
      exact h1
  exact hcard_le.trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hQ_deg))

private lemma c30_nat_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
      2 * ((s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        (s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
          ∑ j ∈ s, (f j : ℤ) ^ 2 := by
      intro i _
      calc ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2
          = ∑ j ∈ s, ((f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (f j : ℤ) + (f j : ℤ) ^ 2) :=
            Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ _j ∈ s, (f i : ℤ) ^ 2) - (∑ j ∈ s, 2 * (f i : ℤ) * (f j : ℤ)) +
              (∑ j ∈ s, (f j : ℤ) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
              ∑ j ∈ s, (f j : ℤ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hz : (∑ i ∈ s, (f i : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 := by linarith
  exact_mod_cast hz

private lemma c31_card_primeFactors_harmA_le (d : ℕ) :
    (∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i).primeFactors.card ≤ 5 * d := by
  by_cases hd : d = 0
  · subst hd
    simp
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
    set A := ∑ i ∈ Finset.Icc 1 d, (Finset.Icc 1 d).lcm (fun x => x) / i
    have hA := c13_harmA_pos_and_le_two_pow hd1
    have hpow_le : 2 ^ A.primeFactors.card ≤ A := by
      calc 2 ^ A.primeFactors.card
          = ∏ _p ∈ A.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ A.primeFactors, p := by
            apply Finset.prod_le_prod
            intro p hp
            exact (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ A := Nat.le_of_dvd hA.1 (Nat.prod_primeFactors_dvd A)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le_trans hpow_le hA.2)

private lemma c31_stageE_two_digit_implies_dvd_and_shifted_level {p n : ℕ}
    (hp : p.Prime) (hodd : 3 ≤ p) (hn : p ^ 2 ≤ n)
    (hdvd : p ^ 2 ∣ ∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x : ℕ => x) / i) :
    let e := Nat.log p n
    let d_e := n / p ^ e
    let d_1 := (n % p ^ e) / p ^ (e - 1)
    p ∣ (∑ i ∈ Finset.Icc 1 d_e, ((Finset.Icc 1 d_e).lcm fun x : ℕ => x) / i) ∧
    (∑ k ∈ Finset.Icc 1 d_1, (k : ZMod p)⁻¹) =
      -(((∑ i ∈ Finset.Icc 1 d_e, ((Finset.Icc 1 d_e).lcm fun x : ℕ => x) / i) / p : ℕ) : ZMod p) *
        (((((Finset.Icc 1 d_e).lcm fun x : ℕ => x) : ℕ) : ZMod p)⁻¹) := by
  intro e d_e d_1
  have hiff := (c29_prime_sq_dvd_harmA_iff_two_digits hp hodd hn).mp hdvd
  set A_de := ∑ i ∈ Finset.Icc 1 d_e, ((Finset.Icc 1 d_e).lcm fun x : ℕ => x) / i
  set L_de := (Finset.Icc 1 d_e).lcm fun x : ℕ => x
  set A_d1 := ∑ i ∈ Finset.Icc 1 d_1, ((Finset.Icc 1 d_1).lcm fun x : ℕ => x) / i
  set L_d1 := (Finset.Icc 1 d_1).lcm fun x : ℕ => x
  have he2 : 2 ≤ e := Nat.le_log_of_pow_le hp.one_lt hn
  have hde_lt : d_e < p := by
    have hlt := Nat.lt_pow_succ_log_self hp.one_lt n
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    exact (Nat.div_lt_iff_lt_mul hpe_pos).mpr (by simpa [pow_succ, mul_comm] using hlt)
  have hd1_lt : d_1 < p := by
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    have hmod_lt : n % p ^ e < p ^ e := Nat.mod_lt n hpe_pos
    have hpe_eq : p ^ e = p * p ^ (e - 1) := by
      have : e = (e - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    have hpe1_pos : 0 < p ^ (e - 1) := pow_pos hp.pos (e - 1)
    exact (Nat.div_lt_iff_lt_mul hpe1_pos).mpr (by rw [← hpe_eq]; exact hmod_lt)
  have hndvd_Lde : ¬ p ∣ L_de := c27_not_prime_dvd_harmL_of_lt hp hde_lt
  have hndvd_Ld1 : ¬ p ∣ L_d1 := c27_not_prime_dvd_harmL_of_lt hp hd1_lt
  have hp_dvd_sum : p ∣ A_de * L_d1 + p * L_de * A_d1 :=
    dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hiff
  have hp_dvd_term2 : p ∣ p * L_de * A_d1 := ⟨L_de * A_d1, by ring⟩
  have hp_dvd_prod : p ∣ A_de * L_d1 := (Nat.dvd_add_left hp_dvd_term2).mp hp_dvd_sum
  have hp_dvd_Ade : p ∣ A_de := by
    rcases hp.dvd_mul.mp hp_dvd_prod with h1 | h2
    · exact h1
    · exact absurd h2 hndvd_Ld1
  refine ⟨hp_dvd_Ade, ?_⟩
  have hrewrite : A_de * L_d1 + p * L_de * A_d1 = p * ((A_de / p) * L_d1 + L_de * A_d1) := by
    have hmul : p * (A_de / p) = A_de := Nat.mul_div_cancel' hp_dvd_Ade
    calc A_de * L_d1 + p * L_de * A_d1
        = (p * (A_de / p)) * L_d1 + p * L_de * A_d1 := by rw [hmul]
      _ = p * ((A_de / p) * L_d1 + L_de * A_d1) := by ring
  have hp_dvd_inner : p ∣ (A_de / p) * L_d1 + L_de * A_d1 := by
    have hsq : p * p ∣ p * ((A_de / p) * L_d1 + L_de * A_d1) := by
      rw [← sq, ← hrewrite]
      exact hiff
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hsq
  have hz0 : ((((A_de / p) * L_d1 + L_de * A_d1 : ℕ) : ZMod p)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_inner
  have hz_eq : ((A_de / p : ℕ) : ZMod p) * (L_d1 : ZMod p) + (L_de : ZMod p) * (A_d1 : ZMod p) = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul] using hz0
  have hAd1_cast : (A_d1 : ZMod p) = (L_d1 : ZMod p) * ∑ k ∈ Finset.Icc 1 d_1, (k : ZMod p)⁻¹ := by
    rw [Finset.mul_sum]
    dsimp [A_d1]
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkd1 : k ≤ d_1 := (Finset.mem_Icc.mp hk).2
    have hkdvd : k ∣ L_d1 := Finset.dvd_lcm hk
    have hkndvd : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt hkd1 hd1_lt)
    exact c27_zmod_cast_div_eq_mul_inv hp hkdvd hkndvd
  have : Fact p.Prime := ⟨hp⟩
  have hLd1_ne : (L_d1 : ZMod p) ≠ 0 := by
    intro h
    exact hndvd_Ld1 ((ZMod.natCast_eq_zero_iff L_d1 p).mp h)
  have hLde_ne : (L_de : ZMod p) ≠ 0 := by
    intro h
    exact hndvd_Lde ((ZMod.natCast_eq_zero_iff L_de p).mp h)
  rw [hAd1_cast] at hz_eq
  have hfac : (L_d1 : ZMod p) *
      (((A_de / p : ℕ) : ZMod p) + (L_de : ZMod p) * ∑ k ∈ Finset.Icc 1 d_1, (k : ZMod p)⁻¹) = 0 := by
    linear_combination hz_eq
  have hlin : ((A_de / p : ℕ) : ZMod p) +
      (L_de : ZMod p) * ∑ k ∈ Finset.Icc 1 d_1, (k : ZMod p)⁻¹ = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hLd1_ne
  have hmul_eq : (L_de : ZMod p) * ∑ k ∈ Finset.Icc 1 d_1, (k : ZMod p)⁻¹ =
      -((A_de / p : ℕ) : ZMod p) := eq_neg_of_add_eq_zero_right hlin
  calc ∑ k ∈ Finset.Icc 1 d_1, (k : ZMod p)⁻¹
      = (L_de : ZMod p)⁻¹ * ((L_de : ZMod p) * ∑ k ∈ Finset.Icc 1 d_1, (k : ZMod p)⁻¹) := by
          rw [← mul_assoc, inv_mul_cancel₀ hLde_ne, one_mul]
    _ = (L_de : ZMod p)⁻¹ * (-((A_de / p : ℕ) : ZMod p)) := by rw [hmul_eq]
    _ = -((A_de / p : ℕ) : ZMod p) * (L_de : ZMod p)⁻¹ := by ring

private lemma c32_card_shifted_harm_level_set_range_le {p L : ℕ} (hp : p.Prime)
    (hL1 : 1 ≤ L) (hLp : L ≤ p) (c : ZMod p) :
    ((Finset.range L).filter
      (fun d : ℕ => (∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) = c)).card ^ 3
      ≤ 64 * L ^ 2 := by
  set S := (Finset.range L).filter
    (fun d : ℕ => (∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) = c)
  set m := S.card
  by_cases hm4 : m ≤ 4
  · have hL2 : 1 ≤ L ^ 2 := by nlinarith
    have hm3 : m ^ 3 ≤ 64 := by
      calc
        m ^ 3 ≤ 4 ^ 3 := Nat.pow_le_pow_left hm4 3
        _ = 64 := by norm_num
    nlinarith
  · have hm5 : 5 ≤ m := by omega
    have hmL : m ≤ L := by
      calc
        m ≤ (Finset.range L).card := Finset.card_filter_le _ _
        _ = L := Finset.card_range L
    have hL5 : 5 ≤ L := le_trans hm5 hmL
    set B := m / 2
    set W := L / B + 1
    have hB2 : 2 ≤ B := by omega
    have hBpos : 0 < B := by omega
    have h2Bm : 2 * B ≤ m := by omega
    have hm3B : m ≤ 3 * B := by omega
    have hmul : B * (L / B) ≤ L := Nat.mul_div_le L B
    have hBW : B * W = B * (L / B) + B := by
      dsimp [W]
      ring
    have hBL_lt : L < B * W := by
      have hdm := Nat.div_add_mod L B
      have hmod := Nat.mod_lt L hBpos
      omega
    have hBW_le : B * W ≤ 2 * L := by
      have hBL : B ≤ L := by omega
      omega
    have hW_lt_L : W < L := by
      have h2div : 2 * (L / B) ≤ B * (L / B) := Nat.mul_le_mul_right _ hB2
      change L / B + 1 < L
      omega
    have hW_lt_p : W < p := lt_of_lt_of_le hW_lt_L hLp
    have hWpos : 0 < W := Nat.succ_pos _
    have hmaps : ∀ d ∈ S, d / W ∈ Finset.range B := by
      intro d hd
      rw [Finset.mem_range]
      have hdL : d < L := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_trans hdL hBL_lt)
    have hm_sum : m = ∑ i ∈ Finset.range B, (S.filter (fun d => d / W = i)).card := by
      simpa [m] using
        (Finset.card_eq_sum_card_fiberwise (f := fun d => d / W) (s := S) (t := Finset.range B) hmaps)
    have hcs := c30_nat_sq_sum_le_card_mul_sum_sq (Finset.range B)
      (fun i => (S.filter (fun d => d / W = i)).card)
    rw [Finset.card_range, ← hm_sum] at hcs
    set P := (S ×ˢ S).filter (fun x => x.1 < x.2 ∧ x.1 / W = x.2 / W)
    have hfiber_sq : ∀ i ∈ Finset.range B,
        (S.filter (fun d => d / W = i)).card ^ 2 =
          (S.filter (fun d => d / W = i)).card +
            2 * (((S.filter (fun d => d / W = i)) ×ˢ (S.filter (fun d => d / W = i))).filter
              (fun x => x.1 < x.2)).card := by
      intro i _
      set T := S.filter (fun d => d / W = i)
      have hprod : T.card ^ 2 = (T ×ˢ T).card := by
        rw [Finset.card_product, pow_two]
      rw [hprod]
      set Teq := (T ×ˢ T).filter (fun x => x.1 = x.2)
      set Tlt := (T ×ˢ T).filter (fun x => x.1 < x.2)
      set Tgt := (T ×ˢ T).filter (fun x => x.2 < x.1)
      have hdisj1 : Disjoint Teq Tlt := by
        rw [Finset.disjoint_filter]
        intro x _ h1 h2
        omega
      have hdisj2 : Disjoint (Teq ∪ Tlt) Tgt := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_union] at hx1
        have hgt := (Finset.mem_filter.mp hx2).2
        rcases hx1 with h1 | h1
        · have heq := (Finset.mem_filter.mp h1).2; omega
        · have hlt := (Finset.mem_filter.mp h1).2; omega
      have hunion : T ×ˢ T = (Teq ∪ Tlt) ∪ Tgt := by
        ext x
        simp only [Teq, Tlt, Tgt, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hx
          rcases lt_trichotomy x.1 x.2 with h | h | h
          · exact Or.inl (Or.inr ⟨hx, h⟩)
          · exact Or.inl (Or.inl ⟨hx, h⟩)
          · exact Or.inr ⟨hx, h⟩
        · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      have hcard_eq : Teq.card = T.card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
        · intro x hx y hy hxy
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          exact Prod.ext hxy (by omega)
        · intro a ha
          refine ⟨(a, a), ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩
      have hcard_gt : Tgt.card = Tlt.card := by
        refine Finset.card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hmem, hlt⟩
          rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
        · intro x _ y _ hxy
          exact Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hmem, hlt⟩
          rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
          exact ⟨(x.2, x.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        hcard_eq, hcard_gt]
      ring
    have hP_sum : P.card =
        ∑ i ∈ Finset.range B,
          (((S.filter (fun d => d / W = i)) ×ˢ (S.filter (fun d => d / W = i))).filter
            (fun x => x.1 < x.2)).card := by
      have hPmaps : ∀ x ∈ P, x.1 / W ∈ Finset.range B := by
        intro x hx
        exact hmaps x.1 (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x : ℕ × ℕ => x.1 / W) (s := P) (t := Finset.range B) hPmaps]
      refine Finset.sum_congr rfl ?_
      intro i _
      congr 1
      ext x
      simp only [P, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hlt, hdiv⟩, hi⟩
        exact ⟨⟨⟨h1, hi⟩, ⟨h2, hdiv.symm.trans hi⟩⟩, hlt⟩
      · rintro ⟨⟨⟨h1, hi1⟩, ⟨h2, hi2⟩⟩, hlt⟩
        exact ⟨⟨⟨h1, h2⟩, hlt, hi1.trans hi2.symm⟩, hi1⟩
    have hsum_sq :
        ∑ i ∈ Finset.range B, (S.filter (fun d => d / W = i)).card ^ 2 = m + 2 * P.card := by
      rw [Finset.sum_congr rfl hfiber_sq, Finset.sum_add_distrib, ← Finset.mul_sum, ← hm_sum, ← hP_sum]
    rw [hsum_sq] at hcs
    have h2Bm_sq : 2 * B * m ≤ m ^ 2 := by
      calc
        2 * B * m ≤ m * m := Nat.mul_le_mul_right m h2Bm
        _ = m ^ 2 := (pow_two m).symm
    have hm_sq_le : m ^ 2 ≤ 4 * B * P.card := by
      have hcs2 : 2 * m ^ 2 ≤ 2 * B * m + 4 * B * P.card := by nlinarith
      linarith
    have hP_le : P.card ≤ W ^ 2 := by
      have hPgap : ∀ x ∈ P, x.2 - x.1 ∈ Finset.Ico 1 W := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, hlt, hdiv⟩
        rw [Finset.mem_Ico]
        have hdm1 := Nat.div_add_mod x.1 W
        have hdm2 := Nat.div_add_mod x.2 W
        have hmod2 := Nat.mod_lt x.2 hWpos
        rw [hdiv] at hdm1
        omega
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x : ℕ × ℕ => x.2 - x.1) (s := P) (t := Finset.Ico 1 W) hPgap]
      have hterm : ∀ g ∈ Finset.Ico 1 W,
          (P.filter (fun x => x.2 - x.1 = g)).card ≤ W := by
        intro g hg
        rw [Finset.mem_Ico] at hg
        have hgp : g < p := lt_trans hg.2 hW_lt_p
        have hgap := c30_card_shifted_gap_le hp hg.1 hgp c
        have hinj : (P.filter (fun x => x.2 - x.1 = g)).card ≤
            ((Finset.range p).filter (fun d : ℕ => d + g < p ∧
              (∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) = c ∧
              (∑ k ∈ Finset.Icc 1 (d + g), (k : ZMod p)⁻¹) = c)).card := by
          refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
            rcases hx with ⟨hxP, hsub⟩
            rcases Finset.mem_filter.mp hxP with ⟨hmem, hlt, _⟩
            rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
            rcases Finset.mem_filter.mp h1 with ⟨h1r, h1c⟩
            rcases Finset.mem_filter.mp h2 with ⟨h2r, h2c⟩
            rw [Finset.mem_range] at h1r h2r ⊢
            have hadd : x.1 + g = x.2 := by omega
            refine ⟨lt_of_lt_of_le h1r hLp, ?_, h1c, ?_⟩
            · rw [hadd]; exact lt_of_lt_of_le h2r hLp
            · rw [hadd]; exact h2c
          · intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
            have hlt1 : x.1 < x.2 := (Finset.mem_filter.mp hx.1).2.1
            have hlt2 : y.1 < y.2 := (Finset.mem_filter.mp hy.1).2.1
            have h1 : x.2 - x.1 = g := hx.2
            have h2 : y.2 - y.1 = g := hy.2
            have hxy' : x.1 = y.1 := hxy
            exact Prod.ext hxy' (by omega)
        have hgw : g - 1 ≤ W := le_trans (Nat.sub_le g 1) (le_of_lt hg.2)
        exact le_trans hinj (le_trans hgap hgw)
      calc
        ∑ g ∈ Finset.Ico 1 W, (P.filter (fun x => x.2 - x.1 = g)).card
            ≤ ∑ _g ∈ Finset.Ico 1 W, W := Finset.sum_le_sum hterm
        _ = (Finset.Ico 1 W).card * W := by rw [Finset.sum_const, smul_eq_mul]
        _ = (W - 1) * W := by rw [Nat.card_Ico]
        _ ≤ W * W := Nat.mul_le_mul_right W (Nat.sub_le W 1)
        _ = W ^ 2 := (pow_two W).symm
    calc
      m ^ 3 = m * m ^ 2 := by ring
      _ ≤ (3 * B) * (4 * B * P.card) := Nat.mul_le_mul hm3B hm_sq_le
      _ ≤ (3 * B) * (4 * B * W ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP_le)
      _ = 12 * (B * W) ^ 2 := by ring
      _ ≤ 12 * (2 * L) ^ 2 := Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hBW_le 2)
      _ = 48 * L ^ 2 := by ring
      _ ≤ 64 * L ^ 2 := by nlinarith

private lemma c32_card_shifted_harm_level_set_dyadic_le {p q : ℕ} (hp : p.Prime)
    (hp_lt : p < 2 ^ (q + 1)) (c : ZMod p) :
    ((Finset.range p).filter
      (fun d : ℕ => (∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) = c)).card
      ≤ 16 * 2 ^ (2 * q / 3) := by
  have hcube := c32_card_shifted_harm_level_set_range_le hp hp.one_le le_rfl c
  set m := ((Finset.range p).filter
    (fun d : ℕ => (∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) = c)).card
  set K := 16 * 2 ^ (2 * q / 3)
  have hp_le : p ≤ 2 ^ (q + 1) := le_of_lt hp_lt
  have hp2 : p ^ 2 ≤ 4 * 2 ^ (2 * q) := by
    calc
      p ^ 2 ≤ (2 ^ (q + 1)) ^ 2 := Nat.pow_le_pow_left hp_le 2
      _ = 2 ^ (2 * q + 2) := by rw [← pow_mul]; congr 1; ring
      _ = 4 * 2 ^ (2 * q) := by rw [pow_add]; ring
  have hexp : 2 * q ≤ 3 * (2 * q / 3) + 2 := by omega
  have h2pow : 2 ^ (2 * q) ≤ 4 * 2 ^ (3 * (2 * q / 3)) := by
    calc
      2 ^ (2 * q) ≤ 2 ^ (3 * (2 * q / 3) + 2) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = 4 * 2 ^ (3 * (2 * q / 3)) := by rw [pow_add]; ring
  have hmK : m ^ 3 ≤ K ^ 3 := by
    calc
      m ^ 3 ≤ 64 * p ^ 2 := hcube
      _ ≤ 64 * (4 * 2 ^ (2 * q)) := Nat.mul_le_mul_left 64 hp2
      _ = 256 * 2 ^ (2 * q) := by ring
      _ ≤ 256 * (4 * 2 ^ (3 * (2 * q / 3))) := Nat.mul_le_mul_left 256 h2pow
      _ = 1024 * 2 ^ (3 * (2 * q / 3)) := by ring
      _ ≤ 4096 * 2 ^ (3 * (2 * q / 3)) := by nlinarith
      _ = (16 * 2 ^ (2 * q / 3)) ^ 3 := by
        rw [mul_pow, ← pow_mul, mul_comm (2 * q / 3) 3]
        norm_num
  by_contra hnot
  have hlt : K < m := Nat.lt_of_not_ge hnot
  have hlt3 : K ^ 3 < m ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
  omega

private lemma c34_mem_symmDiff_sq_support_imp_pow_dvd {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hdiff : (p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)) ↔
      ¬ (p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (n + 1)).lcm fun x => x))) :
    p ^ (Nat.log p (n + 1) - 1) ∣ n + 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_ne2 : p ≠ 2 := by
    intro h2
    subst h2
    have hnot_n : ¬ (2 ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)) := by
      intro hd
      have h2A : 2 ∣ ∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i :=
        dvd_trans (⟨2, by ring⟩ : 2 ∣ 2 ^ 2) (dvd_trans hd (Nat.gcd_dvd_left _ _))
      exact c2_not_two_dvd_harmA hn h2A
    have hnot_n1 : ¬ (2 ^ 2 ∣ (∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (n + 1)).lcm fun x => x)) := by
      intro hd
      have h2A : 2 ∣ ∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i :=
        dvd_trans (⟨2, by ring⟩ : 2 ∣ 2 ^ 2) (dvd_trans hd (Nat.gcd_dvd_left _ _))
      exact c2_not_two_dvd_harmA (by omega) h2A
    exact hnot_n (hdiff.mpr hnot_n1)
  have hodd : 3 ≤ p := by omega
  by_cases hlt : n + 1 < p ^ 2
  · exfalso
    have hnot_n : ¬ (p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)) := by
      intro hd
      have hL := (c2_prime_pow_dvd_harmL_iff hp (by norm_num : 1 ≤ 2)).mp
        (dvd_trans hd (Nat.gcd_dvd_right _ _))
      omega
    have hnot_n1 : ¬ (p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (n + 1)).lcm fun x => x)) := by
      intro hd
      have hL := (c2_prime_pow_dvd_harmL_iff hp (by norm_num : 1 ≤ 2)).mp
        (dvd_trans hd (Nat.gcd_dvd_right _ _))
      omega
    exact hnot_n (hdiff.mpr hnot_n1)
  by_cases heq : n + 1 = p ^ 2
  · rw [heq, Nat.log_pow hp.one_lt 2]
    exact ⟨p, by ring⟩
  have hn_ge : p ^ 2 ≤ n := by omega
  set e := Nat.log p (n + 1) with he_def
  have he2 : 2 ≤ e := Nat.le_log_of_pow_le hp.one_lt (by omega)
  by_contra hndvd
  have hpe_le : p ^ e ≤ n + 1 := Nat.pow_log_le_self p (by omega)
  have hpe1_gt : n + 1 < p ^ (e + 1) := Nat.lt_pow_succ_log_self hp.one_lt (n + 1)
  have hne_pe : n + 1 ≠ p ^ e := by
    intro h
    exact hndvd (h ▸ Nat.pow_dvd_pow p (Nat.sub_le e 1))
  have hpe_le_n : p ^ e ≤ n := by omega
  have he_n : Nat.log p n = e :=
    (Nat.log_eq_iff (Or.inr ⟨hp.one_lt, by omega⟩)).mpr ⟨hpe_le_n, by omega⟩
  set M := p ^ (e - 1) with hM_def
  have hMpos : 0 < M := pow_pos hp.pos _
  set q := (n + 1) / M with hq_def
  set r := (n + 1) % M with hr_def
  have hr_pos : 1 ≤ r := by
    have hr_ne : r ≠ 0 := by
      intro h0
      exact hndvd (Nat.dvd_iff_mod_eq_zero.mpr h0)
    omega
  have hr_lt : r < M := Nat.mod_lt (n + 1) hMpos
  have hdiv_mod : M * q + r = n + 1 := Nat.div_add_mod (n + 1) M
  have hn_eq : n = M * q + (r - 1) := by omega
  have hdiv_eq : n / M = q := by
    rw [hn_eq, Nat.mul_add_div hMpos, Nat.div_eq_of_lt (by omega), add_zero]
  have hpe_eq : p ^ e = M * p := by
    rw [hM_def, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hde_eq : n / p ^ e = (n + 1) / p ^ e := by
    rw [hpe_eq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq, hq_def]
  have hrem_lt_n1 : M * (q % p) + r < M * p := by
    have hqp_le : q % p + 1 ≤ p := Nat.mod_lt q hp.pos
    have hmul : M * (q % p + 1) ≤ M * p := Nat.mul_le_mul_left M hqp_le
    rw [mul_add, mul_one] at hmul
    omega
  have hrem_lt_n : M * (q % p) + (r - 1) < M * p := by omega
  have hmod_n1 : (n + 1) % p ^ e = M * (q % p) + r := by
    have hq_decomp : p * (q / p) + q % p = q := Nat.div_add_mod q p
    have hn1_decomp : n + 1 = p ^ e * (q / p) + (M * (q % p) + r) := by
      rw [hpe_eq]
      calc n + 1 = M * q + r := hdiv_mod.symm
        _ = M * (p * (q / p) + q % p) + r := by rw [hq_decomp]
        _ = M * p * (q / p) + (M * (q % p) + r) := by ring
    rw [hn1_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hpe_eq]; exact hrem_lt_n1)]
  have hmod_n : n % p ^ e = M * (q % p) + (r - 1) := by
    have hq_decomp : p * (q / p) + q % p = q := Nat.div_add_mod q p
    have hn_decomp : n = p ^ e * (q / p) + (M * (q % p) + (r - 1)) := by
      rw [hpe_eq]
      calc n = M * q + (r - 1) := hn_eq
        _ = M * (p * (q / p) + q % p) + (r - 1) := by rw [hq_decomp]
        _ = M * p * (q / p) + (M * (q % p) + (r - 1)) := by ring
    rw [hn_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hpe_eq]; exact hrem_lt_n)]
  have hd1_eq : n % p ^ e / M = (n + 1) % p ^ e / M := by
    rw [hmod_n, hmod_n1, Nat.mul_add_div hMpos, Nat.mul_add_div hMpos,
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt hr_lt]
  have hiff_n := c29_prime_sq_dvd_harmA_iff_two_digits hp hodd hn_ge
  have hiff_n1 := c29_prime_sq_dvd_harmA_iff_two_digits hp hodd (by omega : p ^ 2 ≤ n + 1)
  dsimp only at hiff_n hiff_n1
  rw [he_n] at hiff_n
  rw [← he_def] at hiff_n1
  rw [← hM_def, hde_eq, hd1_eq] at hiff_n
  rw [← hM_def] at hiff_n1
  have hA_iff : (p ^ 2 ∣ ∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i) ↔
      (p ^ 2 ∣ ∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i) :=
    hiff_n.trans hiff_n1.symm
  have hLn : p ^ 2 ∣ (Finset.Icc 1 n).lcm (fun x => x) :=
    (c2_prime_pow_dvd_harmL_iff hp (by norm_num : 1 ≤ 2)).mpr hn_ge
  have hLn1 : p ^ 2 ∣ (Finset.Icc 1 (n + 1)).lcm (fun x => x) :=
    (c2_prime_pow_dvd_harmL_iff hp (by norm_num : 1 ≤ 2)).mpr (by omega)
  have hg_iff : (p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)) ↔
      (p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (n + 1)).lcm fun x => x)) := by
    rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff, hA_iff]
    exact ⟨fun ⟨h, _⟩ => ⟨h, hLn1⟩, fun ⟨h, _⟩ => ⟨h, hLn⟩⟩
  tauto

private lemma c35_wolstenholme_prime_sq_dvd_harmA {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ^ 2 ∣ ∑ i ∈ Finset.Icc 1 (p - 1), (Finset.Icc 1 (p - 1)).lcm (fun x => x) / i := by
  set L := (Finset.Icc 1 (p - 1)).lcm (fun x => x)
  set A := ∑ i ∈ Finset.Icc 1 (p - 1), L / i
  have hA_rev : A = ∑ k ∈ Finset.Icc 1 (p - 1), L / (p - k) := by
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      exact ⟨p - b, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [show p - (p - k) = k by omega]
  have hmul_dvd : ∀ k ∈ Finset.Icc 1 (p - 1), k * (p - k) ∣ L := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hkL : k ∣ L := Finset.dvd_lcm (by simp only [Finset.mem_Icc]; omega)
    have hpkL : p - k ∣ L := Finset.dvd_lcm (by simp only [Finset.mem_Icc]; omega)
    have hcop : Nat.Coprime k (p - k) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : k.gcd (p - k) ∣ k := Nat.gcd_dvd_left k (p - k)
      have hd2 : k.gcd (p - k) ∣ p - k := Nat.gcd_dvd_right k (p - k)
      have hdp : k.gcd (p - k) ∣ p := by
        have hadd : k.gcd (p - k) ∣ k + (p - k) := Nat.dvd_add hd1 hd2
        rwa [show k + (p - k) = p by omega] at hadd
      rcases (Nat.dvd_prime hp).mp hdp with h1 | hp_eq
      · exact h1
      · exfalso
        have hle := Nat.le_of_dvd (by omega) (hp_eq ▸ hd1)
        omega
    exact hcop.mul_dvd_of_dvd_of_dvd hkL hpkL
  have h2A : 2 * A = p * ∑ k ∈ Finset.Icc 1 (p - 1), L / (k * (p - k)) := by
    calc 2 * A = A + A := two_mul A
      _ = ∑ k ∈ Finset.Icc 1 (p - 1), L / k +
          ∑ k ∈ Finset.Icc 1 (p - 1), L / (p - k) := by
          conv_lhs => rhs; rw [hA_rev]
      _ = ∑ k ∈ Finset.Icc 1 (p - 1), (L / k + L / (p - k)) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ k ∈ Finset.Icc 1 (p - 1), p * (L / (k * (p - k))) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' := hk
          simp only [Finset.mem_Icc] at hk'
          obtain ⟨q, hq⟩ := hmul_dvd k hk
          have hkpos : 0 < k := by omega
          have hpkpos : 0 < p - k := by omega
          have hL1 : L / k = (p - k) * q := by
            rw [hq, mul_assoc, Nat.mul_div_cancel_left _ hkpos]
          have hL2 : L / (p - k) = k * q := by
            rw [hq, show k * (p - k) * q = (p - k) * (k * q) by ring,
                Nat.mul_div_cancel_left _ hpkpos]
          have hL3 : L / (k * (p - k)) = q := by
            rw [hq, Nat.mul_div_cancel_left _ (Nat.mul_pos hkpos hpkpos)]
          rw [hL1, hL2, hL3, ← add_mul, show (p - k) + k = p by omega]
      _ = p * ∑ k ∈ Finset.Icc 1 (p - 1), L / (k * (p - k)) :=
          (Finset.mul_sum _ _ _).symm
  set S := ∑ k ∈ Finset.Icc 1 (p - 1), L / (k * (p - k))
  have hS_zmod : (S : ZMod p) =
      -(L : ZMod p) * ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 2 := by
    change ((∑ k ∈ Finset.Icc 1 (p - 1), L / (k * (p - k)) : ℕ) : ZMod p) = _
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := hk
    simp only [Finset.mem_Icc] at hk'
    have hnotdvd : ¬ p ∣ k * (p - k) := by
      intro hd
      rcases hp.dvd_mul.mp hd with h1 | h2
      · have := Nat.le_of_dvd (by omega) h1; omega
      · have := Nat.le_of_dvd (by omega) h2; omega
    have hdiv : ((L / (k * (p - k)) : ℕ) : ZMod p) =
        (L : ZMod p) * ((k * (p - k) : ℕ) : ZMod p)⁻¹ :=
      c27_zmod_cast_div_eq_mul_inv hp (hmul_dvd k hk) hnotdvd
    have hcast : ((p - k : ℕ) : ZMod p) = -(k : ZMod p) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    have hprod : ((k * (p - k) : ℕ) : ZMod p) = -((k : ZMod p) ^ 2) := by
      rw [Nat.cast_mul, hcast]
      ring
    rw [hdiv, hprod]
    have : Fact p.Prime := ⟨hp⟩
    rw [inv_neg, inv_pow]
    ring
  have hsum_zero : ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 2 = 0 := by
    have : Fact p.Prime := ⟨hp⟩
    have hbij : ∑ k ∈ Finset.Icc 1 (p - 1), ((k : ZMod p)⁻¹) ^ 2 =
        ∑ x ∈ Finset.univ.erase (0 : ZMod p), (x⁻¹) ^ 2 := by
      refine Finset.sum_bij (fun k _ => (k : ZMod p)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h0
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0)
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_Icc] at hk₁ hk₂
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        exact hv
      · intro b hb
        have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
        have hlt : b.val < p := ZMod.val_lt b
        have hpos : 0 < b.val := Nat.pos_of_ne_zero fun h0 =>
          hb0 (by rw [← ZMod.natCast_zmod_val b, h0, Nat.cast_zero])
        exact ⟨b.val, by simp only [Finset.mem_Icc]; omega, ZMod.natCast_zmod_val b⟩
    rw [hbij]
    set T : ZMod p := ∑ x : ZMod p, (x⁻¹) ^ 2
    have hTeq : ∑ x ∈ Finset.univ.erase (0 : ZMod p), (x⁻¹) ^ 2 = T := by
      have h0 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
        (fun x => (x⁻¹) ^ 2) (Finset.mem_univ 0)
      simp only [inv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h0
      exact h0
    rw [hTeq]
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    have hTscale : ((2 : ZMod p)⁻¹) ^ 2 * T = T := by
      have hcomp : ∑ x : ZMod p, (((2 : ZMod p) * x)⁻¹) ^ 2 = T :=
        Equiv.sum_comp (Equiv.mulLeft₀ (2 : ZMod p) h2ne) (fun x : ZMod p => (x⁻¹) ^ 2)
      calc ((2 : ZMod p)⁻¹) ^ 2 * T
          = ∑ x : ZMod p, ((2 : ZMod p)⁻¹) ^ 2 * (x⁻¹) ^ 2 := Finset.mul_sum _ _ _
        _ = ∑ x : ZMod p, (((2 : ZMod p) * x)⁻¹) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_inv, mul_pow]
        _ = T := hcomp
    have h4T : (2 : ZMod p) ^ 2 * T = T := by
      calc (2 : ZMod p) ^ 2 * T
          = (2 : ZMod p) ^ 2 * (((2 : ZMod p)⁻¹) ^ 2 * T) := by rw [hTscale]
        _ = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ 2 * T := by rw [← mul_assoc, ← mul_pow]
        _ = T := by rw [mul_inv_cancel₀ h2ne, one_pow, one_mul]
    have h3T : (3 : ZMod p) * T = 0 := by
      have hsub : ((2 : ZMod p) ^ 2 - 1) * T = 0 := by rw [sub_mul, one_mul, h4T, sub_self]
      have h3eq : (3 : ZMod p) = (2 : ZMod p) ^ 2 - 1 := by ring
      rw [h3eq]
      exact hsub
    have h3ne : (3 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    exact (mul_eq_zero.mp h3T).resolve_left h3ne
  have hpS : p ∣ S := by
    rw [← ZMod.natCast_eq_zero_iff, hS_zmod, hsum_zero, mul_zero]
  have hp2_2A : p ^ 2 ∣ 2 * A := by
    rw [h2A, sq]
    exact mul_dvd_mul_left p hpS
  have hcop2 : Nat.Coprime (p ^ 2) 2 := by
    refine (hp.coprime_iff_not_dvd.mpr fun hd => ?_).pow_left 2
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  exact hcop2.dvd_of_dvd_mul_left hp2_2A

private lemma c35_wolstenholme_interval_sq_dvd_gcd {p e n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 2 ≤ e) (hn_lo : p ^ (e + 1) - p ^ (e - 1) ≤ n) (hn_lt : n < p ^ (e + 1)) :
    p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 n).lcm fun x => x) := by
  have hp_pos : 0 < p := hp.pos
  have hpe1_pos : 0 < p ^ (e - 1) := pow_pos hp_pos (e - 1)
  have hpe_pos : 0 < p ^ e := pow_pos hp_pos e
  have hpe_eq : p * p ^ (e - 1) = p ^ e := by
    rw [← pow_succ', show e - 1 + 1 = e by omega]
  have hpe_succ : p * p ^ e = p ^ (e + 1) := by rw [← pow_succ']
  have hlo_eq : p ^ (e + 1) - p ^ (e - 1) = (p - 1) * p ^ e + (p - 1) * p ^ (e - 1) := by
    have hadd : (p - 1) * p ^ e + (p - 1) * p ^ (e - 1) + p ^ (e - 1) = p ^ (e + 1) := by
      calc (p - 1) * p ^ e + (p - 1) * p ^ (e - 1) + p ^ (e - 1)
          = (p - 1) * p ^ e + ((p - 1) + 1) * p ^ (e - 1) := by ring
        _ = (p - 1) * p ^ e + p * p ^ (e - 1) := by rw [show p - 1 + 1 = p by omega]
        _ = (p - 1) * p ^ e + p ^ e := by rw [hpe_eq]
        _ = ((p - 1) + 1) * p ^ e := by ring
        _ = p * p ^ e := by rw [show p - 1 + 1 = p by omega]
        _ = p ^ (e + 1) := hpe_succ
    omega
  have hge_pe : p ^ e ≤ n := by
    have h1 : 1 * p ^ e ≤ (p - 1) * p ^ e := Nat.mul_le_mul_right _ (by omega)
    omega
  have hp2n : p ^ 2 ≤ n := le_trans (Nat.pow_le_pow_right hp_pos he) hge_pe
  have hn_ne : n ≠ 0 := by omega
  have hlog_eq : Nat.log p n = e := by
    have hge : e ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hge_pe
    have hlt : Nat.log p n < e + 1 := Nat.log_lt_of_lt_pow hn_ne hn_lt
    omega
  have hde_eq : n / p ^ e = p - 1 := by
    have hle : p - 1 ≤ n / p ^ e := by
      refine (Nat.le_div_iff_mul_le hpe_pos).mpr ?_
      omega
    have hlt : n / p ^ e < p := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [mul_comm, hpe_succ]
      exact hn_lt
    omega
  have hmod_ge : (p - 1) * p ^ (e - 1) ≤ n % p ^ e := by
    have hdivmod := Nat.div_add_mod n (p ^ e)
    rw [hde_eq, mul_comm (p ^ e) (p - 1)] at hdivmod
    omega
  have hd1_eq : n % p ^ e / p ^ (e - 1) = p - 1 := by
    have hle : p - 1 ≤ n % p ^ e / p ^ (e - 1) :=
      (Nat.le_div_iff_mul_le hpe1_pos).mpr hmod_ge
    have hlt : n % p ^ e / p ^ (e - 1) < p := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [mul_comm, hpe_eq]
      exact Nat.mod_lt n hpe_pos
    omega
  have hiff := c29_prime_sq_dvd_harmA_iff_two_digits hp (by omega) hp2n
  dsimp only at hiff
  rw [hlog_eq, hde_eq, hd1_eq] at hiff
  have hwolst := c35_wolstenholme_prime_sq_dvd_harmA hp hp5
  have hdvdA : p ^ 2 ∣ ∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i := by
    rw [hiff]
    exact dvd_add (dvd_mul_of_dvd_left hwolst _) (dvd_mul_of_dvd_right hwolst _)
  have hdvdL : p ^ 2 ∣ (Finset.Icc 1 n).lcm fun x => x :=
    (c2_prime_pow_dvd_harmL_iff hp (by norm_num : 1 ≤ 2)).mpr hp2n
  exact Nat.dvd_gcd hdvdA hdvdL

private lemma c35_sum_two_pow_two_thirds_le (m : ℕ) :
    ∑ q ∈ Finset.range m, 2 ^ (2 * q / 3) ≤ 4 * 2 ^ (2 * m / 3) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 3
    · interval_cases m <;> decide
    · set k := m - 3
      have hm_eq : m = k + 3 := by omega
      rw [hm_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hk : ∑ q ∈ Finset.range k, 2 ^ (2 * q / 3) ≤ 4 * 2 ^ (2 * k / 3) :=
        ih k (by omega)
      have h1 : 2 ^ (2 * (k + 1) / 3) ≤ 2 * 2 ^ (2 * k / 3) := by
        calc 2 ^ (2 * (k + 1) / 3)
            ≤ 2 ^ (2 * k / 3 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2 * 2 ^ (2 * k / 3) := by rw [pow_succ']
      have h2 : 2 ^ (2 * (k + 2) / 3) ≤ 4 * 2 ^ (2 * k / 3) := by
        calc 2 ^ (2 * (k + 2) / 3)
            ≤ 2 ^ (2 * k / 3 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 4 * 2 ^ (2 * k / 3) := by rw [pow_add]; ring
      have h3 : 4 * 2 ^ (2 * (k + 3) / 3) = 16 * 2 ^ (2 * k / 3) := by
        rw [show 2 * (k + 3) / 3 = 2 * k / 3 + 2 by omega, pow_add]
        ring
      omega

private lemma c35_stageE_range1_shell_le {j q : ℕ} (_hq1 : 1 ≤ q) (hq2 : 2 * q ≤ j) :
    ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p),
      ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n =>
        p ^ 2 ≤ n ∧ p ^ 2 ∣ ∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i)).card
    ≤ 128 * 2 ^ j * 2 ^ (2 * q / 3) := by
  have hper_p : ∀ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p),
      ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n =>
        p ^ 2 ≤ n ∧ p ^ 2 ∣ ∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i)).card
      ≤ 32 * 2 ^ (j + 2 - q) * 2 ^ (2 * q / 3) := by
    intro p hp_mem
    simp only [Finset.mem_filter, Finset.mem_Ico] at hp_mem
    rcases hp_mem with ⟨⟨hp_lo, hp_lt⟩, hp, hodd⟩
    set e0 := Nat.log p (2 ^ j)
    set targetC : ℕ → ZMod p := fun d =>
      -(((∑ i ∈ Finset.Icc 1 d, ((Finset.Icc 1 d).lcm fun x => x) / i) / p : ℕ) : ZMod p) *
        (((Finset.Icc 1 d).lcm fun x => x : ℕ) : ZMod p)⁻¹
    set base := Finset.Icc e0 (e0 + 1) ×ˢ Finset.range (2 ^ (j + 2 - q))
    set fiber : ℕ × ℕ → Finset ℕ := fun em =>
      (Finset.range p).filter (fun d =>
        (∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) = targetC (em.2 / p ^ (em.1 - 1)))
    set f : ℕ → Σ _ : ℕ × ℕ, ℕ := fun n =>
      let e := Nat.log p n
      let d_e := n / p ^ e
      let d_1 := (n % p ^ e) / p ^ (e - 1)
      let r := (n % p ^ e) % p ^ (e - 1)
      ⟨(e, d_e * p ^ (e - 1) + r), d_1⟩
    have hcard_le : ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n =>
        p ^ 2 ≤ n ∧ p ^ 2 ∣ ∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i)).card
        ≤ (base.sigma fiber).card := by
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn
        rcases hn with ⟨⟨hn_lo, hn_lt⟩, hp2n, hdvd⟩
        set e := Nat.log p n
        set d_e := n / p ^ e
        set d_1 := (n % p ^ e) / p ^ (e - 1)
        set r := (n % p ^ e) % p ^ (e - 1)
        have he2 : 2 ≤ e := Nat.le_log_of_pow_le hp.one_lt hp2n
        have he_lo : e0 ≤ e := Nat.log_mono_right hn_lo
        have hn_ne : n ≠ 0 := by
          have : 0 < 2 ^ j := Nat.two_pow_pos j
          omega
        have he_hi : e ≤ e0 + 1 := by
          have hlt_pow : n < p ^ (e0 + 2) := by
            have h2j : 2 ^ j < p ^ (e0 + 1) := Nat.lt_pow_succ_log_self hp.one_lt (2 ^ j)
            calc n < 2 ^ (j + 1) := hn_lt
              _ = 2 * 2 ^ j := by rw [pow_succ']
              _ < 2 * p ^ (e0 + 1) := Nat.mul_lt_mul_of_pos_left h2j (by norm_num)
              _ ≤ p * p ^ (e0 + 1) := Nat.mul_le_mul_right _ (by omega)
              _ = p ^ (e0 + 2) := by rw [← pow_succ']
          have hlt_log : e < e0 + 2 := Nat.log_lt_of_lt_pow hn_ne hlt_pow
          omega
        have hpe_pos : 0 < p ^ (e - 1) := pow_pos hp.pos _
        have hpe_eq : p * p ^ (e - 1) = p ^ e := by
          rw [← pow_succ', show e - 1 + 1 = e by omega]
        have hr_lt : r < p ^ (e - 1) := Nat.mod_lt _ hpe_pos
        have hm_div : (d_e * p ^ (e - 1) + r) / p ^ (e - 1) = d_e := by
          rw [mul_comm d_e (p ^ (e - 1)), Nat.mul_add_div hpe_pos, Nat.div_eq_of_lt hr_lt, add_zero]
        have hm_lt : d_e * p ^ (e - 1) + r < 2 ^ (j + 2 - q) := by
          have h1 : 2 ^ q * (d_e * p ^ (e - 1)) < 2 ^ (j + 1) := by
            calc 2 ^ q * (d_e * p ^ (e - 1))
                ≤ p * (d_e * p ^ (e - 1)) := Nat.mul_le_mul_right _ hp_lo
              _ = d_e * (p * p ^ (e - 1)) := by ring
              _ = d_e * p ^ e := by rw [hpe_eq]
              _ ≤ n := Nat.div_mul_le_self n (p ^ e)
              _ < 2 ^ (j + 1) := hn_lt
          have h2 : 2 ^ q * r < 2 ^ (j + 1) := by
            calc 2 ^ q * r
                ≤ p * r := Nat.mul_le_mul_right _ hp_lo
              _ < p * p ^ (e - 1) := Nat.mul_lt_mul_of_pos_left hr_lt hp.pos
              _ = p ^ e := hpe_eq
              _ ≤ n := Nat.pow_log_le_self p hn_ne
              _ < 2 ^ (j + 1) := hn_lt
          have hsum : 2 ^ q * (d_e * p ^ (e - 1) + r) < 2 ^ q * 2 ^ (j + 2 - q) := by
            calc 2 ^ q * (d_e * p ^ (e - 1) + r)
                = 2 ^ q * (d_e * p ^ (e - 1)) + 2 ^ q * r := mul_add _ _ _
              _ < 2 ^ (j + 1) + 2 ^ (j + 1) := add_lt_add h1 h2
              _ = 2 ^ (j + 2) := by rw [pow_add, pow_add]; ring
              _ = 2 ^ q * 2 ^ (j + 2 - q) := by rw [← pow_add, show q + (j + 2 - q) = j + 2 by omega]
          exact Nat.lt_of_mul_lt_mul_left hsum
        have hd1_lt : d_1 < p := by
          refine Nat.div_lt_of_lt_mul ?_
          rw [mul_comm, hpe_eq]
          exact Nat.mod_lt n (pow_pos hp.pos e)
        have hst := c31_stageE_two_digit_implies_dvd_and_shifted_level hp hodd hp2n hdvd
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_range, Finset.mem_filter, base, fiber, f]
        refine ⟨⟨⟨he_lo, he_hi⟩, hm_lt⟩, hd1_lt, ?_⟩
        rw [hm_div]
        exact hst.2
      · intro n₁ _hn₁ n₂ _hn₂ hEq
        simp only [f, Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at hEq
        rcases hEq with ⟨⟨he_eq, hm_eq⟩, hd1_eq⟩
        rw [← he_eq] at hm_eq hd1_eq
        set e := Nat.log p n₁
        have hpe_pos : 0 < p ^ (e - 1) := pow_pos hp.pos _
        have hr1_lt : n₁ % p ^ e % p ^ (e - 1) < p ^ (e - 1) := Nat.mod_lt _ hpe_pos
        have hr2_lt : n₂ % p ^ e % p ^ (e - 1) < p ^ (e - 1) := Nat.mod_lt _ hpe_pos
        have hde_eq : n₁ / p ^ e = n₂ / p ^ e := by
          have hL : (n₁ / p ^ e * p ^ (e - 1) + n₁ % p ^ e % p ^ (e - 1)) / p ^ (e - 1) = n₁ / p ^ e := by
            rw [mul_comm (n₁ / p ^ e) (p ^ (e - 1)), Nat.mul_add_div hpe_pos, Nat.div_eq_of_lt hr1_lt, add_zero]
          have hR : (n₂ / p ^ e * p ^ (e - 1) + n₂ % p ^ e % p ^ (e - 1)) / p ^ (e - 1) = n₂ / p ^ e := by
            rw [mul_comm (n₂ / p ^ e) (p ^ (e - 1)), Nat.mul_add_div hpe_pos, Nat.div_eq_of_lt hr2_lt, add_zero]
          rw [← hL, ← hR, hm_eq]
        have hr_eq : n₁ % p ^ e % p ^ (e - 1) = n₂ % p ^ e % p ^ (e - 1) := by
          have hL : (n₁ / p ^ e * p ^ (e - 1) + n₁ % p ^ e % p ^ (e - 1)) % p ^ (e - 1) =
              n₁ % p ^ e % p ^ (e - 1) := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr1_lt]
          have hR : (n₂ / p ^ e * p ^ (e - 1) + n₂ % p ^ e % p ^ (e - 1)) % p ^ (e - 1) =
              n₂ % p ^ e % p ^ (e - 1) := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr2_lt]
          rw [← hL, ← hR, hm_eq]
        have hmod_eq : n₁ % p ^ e = n₂ % p ^ e := by
          rw [← Nat.div_add_mod (n₁ % p ^ e) (p ^ (e - 1)),
              ← Nat.div_add_mod (n₂ % p ^ e) (p ^ (e - 1)), hd1_eq, hr_eq]
        rw [← Nat.div_add_mod n₁ (p ^ e), ← Nat.div_add_mod n₂ (p ^ e), hde_eq, hmod_eq]
    calc ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n =>
          p ^ 2 ≤ n ∧ p ^ 2 ∣ ∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i)).card
        ≤ (base.sigma fiber).card := hcard_le
      _ = ∑ em ∈ base, (fiber em).card := Finset.card_sigma _ _
      _ ≤ ∑ _em ∈ base, (16 * 2 ^ (2 * q / 3)) := by
          refine Finset.sum_le_sum fun em _ => ?_
          exact c32_card_shifted_harm_level_set_dyadic_le hp hp_lt _
      _ = base.card * (16 * 2 ^ (2 * q / 3)) := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * 2 ^ (j + 2 - q) * (16 * 2 ^ (2 * q / 3)) := by
          simp only [base, Finset.card_product, Nat.card_Icc, Finset.card_range]
          rw [show e0 + 1 + 1 - e0 = 2 by omega]
      _ = 32 * 2 ^ (j + 2 - q) * 2 ^ (2 * q / 3) := by ring
  calc ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p),
        ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n =>
          p ^ 2 ≤ n ∧ p ^ 2 ∣ ∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i)).card
      ≤ ∑ _p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p),
          (32 * 2 ^ (j + 2 - q) * 2 ^ (2 * q / 3)) := Finset.sum_le_sum hper_p
    _ = ((Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p)).card *
          (32 * 2 ^ (j + 2 - q) * 2 ^ (2 * q / 3)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).card *
          (32 * 2 ^ (j + 2 - q) * 2 ^ (2 * q / 3)) :=
          Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ = 2 ^ q * (32 * 2 ^ (j + 2 - q) * 2 ^ (2 * q / 3)) := by
          rw [Nat.card_Ico, show 2 ^ (q + 1) - 2 ^ q = 2 ^ q by rw [pow_succ']; omega]
    _ = 32 * (2 ^ q * 2 ^ (j + 2 - q)) * 2 ^ (2 * q / 3) := by ring
    _ = 32 * 2 ^ (j + 2) * 2 ^ (2 * q / 3) := by
          rw [← pow_add, show q + (j + 2 - q) = j + 2 by omega]
    _ = 128 * 2 ^ j * 2 ^ (2 * q / 3) := by
          rw [show 2 ^ (j + 2) = 4 * 2 ^ j by rw [pow_add]; ring]; ring

private lemma c35_stageE_range2_shell_le {j q : ℕ} (hq_lo : (j + 1) / 3 + 1 ≤ q) (hq_hi : 2 * q ≤ j) :
    ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p),
      ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n =>
        p ^ 2 ≤ n ∧ p ^ 2 ∣ ∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i)).card
    ≤ 640 * 2 ^ (2 * j - (3 * q - 2 * q / 3)) := by
  set Pq := (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p)
  set Fp : ℕ → Finset ℕ := fun p =>
    (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n =>
      p ^ 2 ≤ n ∧ p ^ 2 ∣ ∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i)
  set L := 2 ^ (j + 1 - 2 * q)
  set harmA : ℕ → ℕ := fun d => ∑ i ∈ Finset.Icc 1 d, ((Finset.Icc 1 d).lcm fun x => x) / i
  set dpSet := (Finset.Ico 1 L).sigma (fun d2 =>
    (harmA d2).primeFactors.filter (fun p => 2 ^ q ≤ p ∧ p < 2 ^ (q + 1)))
  set fiber : (Σ _ : ℕ, ℕ) → Finset (ℕ × ℕ) := fun dp =>
    ((Finset.range dp.2).filter (fun d1 : ℕ =>
      (∑ k ∈ Finset.Icc 1 d1, (k : ZMod dp.2)⁻¹) =
        -(((harmA dp.1 / dp.2 : ℕ) : ZMod dp.2)) *
          (((Finset.Icc 1 dp.1).lcm fun x => x : ℕ) : ZMod dp.2)⁻¹))
    ×ˢ Finset.range (2 ^ (q + 1))
  set g : (Σ _ : ℕ, ℕ) → (Σ _ : (Σ _ : ℕ, ℕ), ℕ × ℕ) := fun pn =>
    ⟨⟨pn.2 / pn.1 ^ 2, pn.1⟩, ((pn.2 % pn.1 ^ 2) / pn.1, pn.2 % pn.1)⟩
  have hsum_eq : ∑ p ∈ Pq, (Fp p).card = (Pq.sigma Fp).card := (Finset.card_sigma Pq Fp).symm
  rw [hsum_eq]
  have hcard_le : (Pq.sigma Fp).card ≤ (dpSet.sigma fiber).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro pn hpn
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ico, Pq, Fp] at hpn
      rcases hpn with ⟨⟨⟨hp_lo, hp_lt⟩, hp, hodd⟩, ⟨⟨hn_lo, hn_lt⟩, hp2n, hdvd⟩⟩
      set p := pn.1
      set n := pn.2
      have hn_lt_p3 : n < p ^ 3 := by
        calc n < 2 ^ (j + 1) := hn_lt
          _ ≤ 2 ^ (3 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = (2 ^ q) ^ 3 := by rw [mul_comm, pow_mul]
          _ ≤ p ^ 3 := Nat.pow_le_pow_left hp_lo 3
      have hlog_eq : Nat.log p n = 2 := by
        have hge : 2 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hp2n
        have hn_ne : n ≠ 0 := by
          have : 0 < 2 ^ j := Nat.two_pow_pos j
          omega
        have hlt : Nat.log p n < 3 := Nat.log_lt_of_lt_pow hn_ne hn_lt_p3
        omega
      have hd2_ge : 1 ≤ n / p ^ 2 := Nat.div_pos hp2n (pow_pos hp.pos 2)
      have hd2_lt : n / p ^ 2 < L := by
        refine Nat.div_lt_of_lt_mul ?_
        calc n < 2 ^ (j + 1) := hn_lt
          _ = 2 ^ (2 * q) * 2 ^ (j + 1 - 2 * q) := by
              rw [← pow_add, show 2 * q + (j + 1 - 2 * q) = j + 1 by omega]
          _ = (2 ^ q) ^ 2 * L := by
              rw [show 2 ^ (2 * q) = (2 ^ q) ^ 2 by rw [mul_comm, pow_mul]]
          _ ≤ p ^ 2 * L := Nat.mul_le_mul_right L (Nat.pow_le_pow_left hp_lo 2)
      have hst := c31_stageE_two_digit_implies_dvd_and_shifted_level hp hodd hp2n hdvd
      dsimp only at hst
      rw [hlog_eq] at hst
      simp only [show 2 - 1 = 1 by norm_num, pow_one] at hst
      have hA_pos : 0 < harmA (n / p ^ 2) := (c13_harmA_pos_and_le_two_pow hd2_ge).1
      have hp_pf : p ∈ (harmA (n / p ^ 2)).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hst.1, hA_pos.ne'⟩
      have hd1_lt : n % p ^ 2 / p < p := by
        refine Nat.div_lt_of_lt_mul ?_
        rw [← sq]
        exact Nat.mod_lt n (pow_pos hp.pos 2)
      have hr_lt : n % p < 2 ^ (q + 1) := lt_trans (Nat.mod_lt n hp.pos) hp_lt
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range, dpSet, fiber, g, harmA]
      exact ⟨⟨⟨hd2_ge, hd2_lt⟩, hp_pf, hp_lo, hp_lt⟩, ⟨hd1_lt, hst.2⟩, hr_lt⟩
    · intro x _hx y _hy hEq
      rcases x with ⟨px, nx⟩
      rcases y with ⟨py, ny⟩
      simp only [g, Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at hEq
      rcases hEq with ⟨⟨hd2_eq, hp_eq⟩, hd1_eq, hr_eq⟩
      subst hp_eq
      have hmod_mod : ∀ m : ℕ, (m % px ^ 2) % px = m % px := fun m => by
        rw [Nat.mod_mod_of_dvd m (dvd_pow_self px (by norm_num : 2 ≠ 0))]
      have hmod2_eq : nx % px ^ 2 = ny % px ^ 2 := by
        rw [← Nat.div_add_mod (nx % px ^ 2) px, ← Nat.div_add_mod (ny % px ^ 2) px,
            hd1_eq, hmod_mod, hmod_mod, hr_eq]
      have hn_eq : nx = ny := by
        rw [← Nat.div_add_mod nx (px ^ 2), ← Nat.div_add_mod ny (px ^ 2), hd2_eq, hmod2_eq]
      rw [hn_eq]
  have hdp_card : dpSet.card ≤ 5 * L ^ 2 := by
    rw [Finset.card_sigma]
    calc ∑ d2 ∈ Finset.Ico 1 L, ((harmA d2).primeFactors.filter (fun p => 2 ^ q ≤ p ∧ p < 2 ^ (q + 1))).card
        ≤ ∑ d2 ∈ Finset.Ico 1 L, (harmA d2).primeFactors.card :=
          Finset.sum_le_sum fun d2 _ => Finset.card_filter_le _ _
      _ ≤ ∑ d2 ∈ Finset.Ico 1 L, (5 * d2) :=
          Finset.sum_le_sum fun d2 _ => c31_card_primeFactors_harmA_le d2
      _ ≤ ∑ _d2 ∈ Finset.Ico 1 L, (5 * L) := by
          refine Finset.sum_le_sum fun d2 hd2 => ?_
          simp only [Finset.mem_Ico] at hd2
          exact Nat.mul_le_mul_left 5 hd2.2.le
      _ = (Finset.Ico 1 L).card * (5 * L) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * (5 * L) := Nat.mul_le_mul_right _ (by rw [Nat.card_Ico]; exact Nat.sub_le L 1)
      _ = 5 * L ^ 2 := by ring
  have hfiber_le : ∀ dp ∈ dpSet, (fiber dp).card ≤ 16 * 2 ^ (2 * q / 3) * 2 ^ (q + 1) := by
    intro dp hdp
    simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Nat.mem_primeFactors, dpSet] at hdp
    rcases hdp with ⟨_, ⟨⟨hp, _, _⟩, _, hp_lt⟩⟩
    simp only [fiber, Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_right _ (c32_card_shifted_harm_level_set_dyadic_le hp hp_lt _)
  have hexp_eq : 2 * (j + 1 - 2 * q) + (q + 1) + 2 * q / 3 =
      3 + (2 * j - (3 * q - 2 * q / 3)) := by omega
  calc (Pq.sigma Fp).card
      ≤ (dpSet.sigma fiber).card := hcard_le
    _ = ∑ dp ∈ dpSet, (fiber dp).card := Finset.card_sigma _ _
    _ ≤ ∑ _dp ∈ dpSet, (16 * 2 ^ (2 * q / 3) * 2 ^ (q + 1)) := Finset.sum_le_sum hfiber_le
    _ = dpSet.card * (16 * 2 ^ (2 * q / 3) * 2 ^ (q + 1)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (5 * L ^ 2) * (16 * 2 ^ (2 * q / 3) * 2 ^ (q + 1)) := Nat.mul_le_mul_right _ hdp_card
    _ = 80 * (L ^ 2 * 2 ^ (q + 1) * 2 ^ (2 * q / 3)) := by ring
    _ = 80 * 2 ^ (2 * (j + 1 - 2 * q) + (q + 1) + 2 * q / 3) := by
        simp only [L]
        rw [← pow_mul, mul_comm (j + 1 - 2 * q) 2, ← pow_add, ← pow_add]
    _ = 80 * 2 ^ (3 + (2 * j - (3 * q - 2 * q / 3))) := by rw [hexp_eq]
    _ = 640 * 2 ^ (2 * j - (3 * q - 2 * q / 3)) := by
        rw [pow_add]
        ring

private theorem c35_dyadic_sum_omega_sq_gcd_two_ninths_le {j : ℕ} (hj : 36 ≤ j) :
    ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      (((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter (fun p =>
          p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 n).lcm fun x => x))).card
    ≤ 8192 * 2 ^ (j + 2 * (j / 9)) := by
  set U := Finset.Ico (2 ^ j) (2 ^ (j + 1))
  set harmL : ℕ → ℕ := fun n => (Finset.Icc 1 n).lcm fun x => x
  set harmA : ℕ → ℕ := fun n => ∑ i ∈ Finset.Icc 1 n, harmL n / i
  set Pq : ℕ → Finset ℕ := fun q =>
    (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p)
  have hper_n : ∀ n ∈ U,
      (((harmA n).gcd (harmL n)).primeFactors.filter (fun p =>
        p ^ 2 ∣ (harmA n).gcd (harmL n))).card
      ≤ ∑ q ∈ Finset.Icc 1 (j / 2),
          ((Pq q).filter (fun p => p ^ 2 ≤ n ∧ p ^ 2 ∣ harmA n)).card := by
    intro n hn
    simp only [U, Finset.mem_Ico] at hn
    have hn1 : 1 ≤ n := by
      have : 0 < 2 ^ j := Nat.two_pow_pos j
      omega
    have hsub : ((harmA n).gcd (harmL n)).primeFactors.filter (fun p =>
        p ^ 2 ∣ (harmA n).gcd (harmL n))
        ⊆ (Finset.Icc 1 (j / 2)).biUnion (fun q =>
            (Pq q).filter (fun p => p ^ 2 ≤ n ∧ p ^ 2 ∣ harmA n)) := by
      intro p hp_mem
      simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp_mem
      rcases hp_mem with ⟨⟨hp, _, _⟩, hp2g⟩
      have hp2A : p ^ 2 ∣ harmA n := dvd_trans hp2g (Nat.gcd_dvd_left _ _)
      have hp2L : p ^ 2 ∣ harmL n := dvd_trans hp2g (Nat.gcd_dvd_right _ _)
      have hp2n : p ^ 2 ≤ n := (c2_prime_pow_dvd_harmL_iff hp (by norm_num : 1 ≤ 2)).mp hp2L
      have hodd : 3 ≤ p := by
        have h2le : 2 ≤ p := hp.two_le
        by_contra hlt
        have hp2 : p = 2 := by omega
        subst hp2
        exact c2_not_two_dvd_harmA hn1 (dvd_trans (by norm_num : 2 ∣ 2 ^ 2) hp2A)
      set q := Nat.log 2 p
      have hq_lo : 1 ≤ q := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 1 ≤ p)
      have hp_lo : 2 ^ q ≤ p := Nat.pow_log_le_self 2 (by omega)
      have hp_lt : p < 2 ^ (q + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
      have hq_hi : q ≤ j / 2 := by
        have hpow_lt : 2 ^ (2 * q) < 2 ^ (j + 1) := by
          calc 2 ^ (2 * q) = (2 ^ q) ^ 2 := by rw [mul_comm, pow_mul]
            _ ≤ p ^ 2 := Nat.pow_le_pow_left hp_lo 2
            _ ≤ n := hp2n
            _ < 2 ^ (j + 1) := hn.2
        have hlt_exp : 2 * q < j + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
        omega
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ico, Pq]
      exact ⟨q, ⟨hq_lo, hq_hi⟩, ⟨⟨hp_lo, hp_lt⟩, hp, hodd⟩, hp2n, hp2A⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hswap : ∑ n ∈ U, ∑ q ∈ Finset.Icc 1 (j / 2),
        ((Pq q).filter (fun p => p ^ 2 ≤ n ∧ p ^ 2 ∣ harmA n)).card
      = ∑ q ∈ Finset.Icc 1 (j / 2), ∑ p ∈ Pq q,
          (U.filter (fun n => p ^ 2 ≤ n ∧ p ^ 2 ∣ harmA n)).card := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  set q0 := (j + 1) / 3 + 1
  have hsplit : Finset.Icc 1 (j / 2) = Finset.Ico 1 q0 ∪ Finset.Icc q0 (j / 2) := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Ico 1 q0) (Finset.Icc q0 (j / 2)) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2
    omega
  have hrange1 : ∑ q ∈ Finset.Ico 1 q0, ∑ p ∈ Pq q,
        (U.filter (fun n => p ^ 2 ≤ n ∧ p ^ 2 ∣ harmA n)).card
      ≤ 2048 * 2 ^ (j + 2 * (j / 9)) := by
    calc ∑ q ∈ Finset.Ico 1 q0, ∑ p ∈ Pq q,
            (U.filter (fun n => p ^ 2 ≤ n ∧ p ^ 2 ∣ harmA n)).card
        ≤ ∑ q ∈ Finset.Ico 1 q0, (128 * 2 ^ j * 2 ^ (2 * q / 3)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          simp only [Finset.mem_Ico] at hq
          exact c35_stageE_range1_shell_le hq.1 (by omega)
      _ = 128 * 2 ^ j * ∑ q ∈ Finset.Ico 1 q0, 2 ^ (2 * q / 3) := (Finset.mul_sum _ _ _).symm
      _ ≤ 128 * 2 ^ j * ∑ q ∈ Finset.range q0, 2 ^ (2 * q / 3) := by
          refine Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset ?_)
          intro q hq
          simp only [Finset.mem_Ico, Finset.mem_range] at hq ⊢
          exact hq.2
      _ ≤ 128 * 2 ^ j * (4 * 2 ^ (2 * q0 / 3)) :=
          Nat.mul_le_mul_left _ (c35_sum_two_pow_two_thirds_le q0)
      _ ≤ 128 * 2 ^ j * (4 * 2 ^ (2 * (j / 9) + 2)) := by
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2048 * 2 ^ (j + 2 * (j / 9)) := by
          rw [pow_add, pow_add]
          ring
  have hrange2 : ∑ q ∈ Finset.Icc q0 (j / 2), ∑ p ∈ Pq q,
        (U.filter (fun n => p ^ 2 ≤ n ∧ p ^ 2 ∣ harmA n)).card
      ≤ 1280 * 2 ^ (j + 2 * (j / 9)) := by
    set e : ℕ → ℕ := fun q => 2 * j - (3 * q - 2 * q / 3)
    set E0 := e q0
    have hsum_range_pow : ∀ m : ℕ, ∑ t ∈ Finset.range m, 2 ^ t ≤ 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ']
        omega
    have he_inj : Set.InjOn e (Finset.Icc q0 (j / 2) : Set ℕ) := by
      intro q1 hq1 q2 hq2 heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hq1 hq2
      dsimp only [e] at heq
      omega
    have he_sub : (Finset.Icc q0 (j / 2)).image e ⊆ Finset.range (E0 + 1) := by
      intro t ht
      simp only [Finset.mem_image, Finset.mem_Icc] at ht
      rcases ht with ⟨q, hq, rfl⟩
      simp only [Finset.mem_range, E0, e]
      omega
    have hE0_le : E0 ≤ j + 2 * (j / 9) := by
      dsimp only [E0, e, q0]
      omega
    calc ∑ q ∈ Finset.Icc q0 (j / 2), ∑ p ∈ Pq q,
            (U.filter (fun n => p ^ 2 ≤ n ∧ p ^ 2 ∣ harmA n)).card
        ≤ ∑ q ∈ Finset.Icc q0 (j / 2), (640 * 2 ^ (e q)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          simp only [Finset.mem_Icc] at hq
          exact c35_stageE_range2_shell_le hq.1 (by omega)
      _ = 640 * ∑ q ∈ Finset.Icc q0 (j / 2), 2 ^ (e q) := (Finset.mul_sum _ _ _).symm
      _ = 640 * ∑ t ∈ (Finset.Icc q0 (j / 2)).image e, 2 ^ t := by
          rw [Finset.sum_image (fun x hx y hy h => he_inj hx hy h)]
      _ ≤ 640 * ∑ t ∈ Finset.range (E0 + 1), 2 ^ t :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset he_sub)
      _ ≤ 640 * 2 ^ (E0 + 1) := Nat.mul_le_mul_left _ (hsum_range_pow (E0 + 1))
      _ ≤ 640 * 2 ^ (j + 2 * (j / 9) + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 1280 * 2 ^ (j + 2 * (j / 9)) := by
          rw [pow_succ']
          ring
  calc ∑ n ∈ U,
        (((harmA n).gcd (harmL n)).primeFactors.filter (fun p =>
          p ^ 2 ∣ (harmA n).gcd (harmL n))).card
      ≤ ∑ n ∈ U, ∑ q ∈ Finset.Icc 1 (j / 2),
          ((Pq q).filter (fun p => p ^ 2 ≤ n ∧ p ^ 2 ∣ harmA n)).card :=
        Finset.sum_le_sum hper_n
    _ = ∑ q ∈ Finset.Icc 1 (j / 2), ∑ p ∈ Pq q,
          (U.filter (fun n => p ^ 2 ≤ n ∧ p ^ 2 ∣ harmA n)).card := hswap
    _ = (∑ q ∈ Finset.Ico 1 q0, ∑ p ∈ Pq q,
          (U.filter (fun n => p ^ 2 ≤ n ∧ p ^ 2 ∣ harmA n)).card) +
        (∑ q ∈ Finset.Icc q0 (j / 2), ∑ p ∈ Pq q,
          (U.filter (fun n => p ^ 2 ≤ n ∧ p ^ 2 ∣ harmA n)).card) := by
        rw [hsplit, Finset.sum_union hdisj]
    _ ≤ 2048 * 2 ^ (j + 2 * (j / 9)) + 1280 * 2 ^ (j + 2 * (j / 9)) :=
        Nat.add_le_add hrange1 hrange2
    _ ≤ 8192 * 2 ^ (j + 2 * (j / 9)) := by omega

private lemma c36_wolstenholme_downward_shift {p Q R m N : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p)
    (hQ : 3 * p ^ 2 + 1 ≤ Q)
    (hR : 2 * max N (p ^ 3) ≤ R)
    (hlo : Q * p ^ m ≤ (Q + 1) * R)
    (hhi : Q * R < (Q + 1) * p ^ m) :
    let n := (Q * R) / (Q + 1)
    N ≤ n ∧
      p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x) := by
  intro n
  have hQ1 : 0 < Q + 1 := Nat.succ_pos Q
  have hn_ge_max : max N (p ^ 3) ≤ n := by
    rw [Nat.le_div_iff_mul_le hQ1]
    have hQle : Q + 1 ≤ 2 * Q := by omega
    calc
      max N (p ^ 3) * (Q + 1) ≤ max N (p ^ 3) * (2 * Q) := Nat.mul_le_mul_left _ hQle
      _ = Q * (2 * max N (p ^ 3)) := by ring
      _ ≤ Q * R := Nat.mul_le_mul_left Q hR
  have hN_le : N ≤ n := le_trans (le_max_left _ _) hn_ge_max
  have hp3_le : p ^ 3 ≤ n := le_trans (le_max_right _ _) hn_ge_max
  have hn_lt : n < p ^ m := by
    rw [Nat.div_lt_iff_lt_mul hQ1]
    simpa [mul_comm] using hhi
  have hm_gt3 : 3 < m := by
    by_contra hm_le
    have hle : m ≤ 3 := by omega
    have hpow : p ^ m ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos hle
    omega
  set e : ℕ := m - 1 with he_def
  have he2 : 2 ≤ e := by omega
  have he_add : e + 1 = m := by omega
  have he_sub : e - 1 = m - 2 := by omega
  have hpm_eq : p ^ m = p ^ (m - 2) * p ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  have halg : (Q + 1) ^ 2 * (p ^ 2 - 1) ≤ Q ^ 2 * p ^ 2 := by
    have hp2_ge : 1 ≤ p ^ 2 := by nlinarith
    zify [hp2_ge]
    nlinarith
  have hlo_n : p ^ (e + 1) - p ^ (e - 1) ≤ n := by
    rw [he_add, he_sub, Nat.le_div_iff_mul_le hQ1]
    apply Nat.le_of_mul_le_mul_right _ hQ1
    have hsub : p ^ m - p ^ (m - 2) = p ^ (m - 2) * (p ^ 2 - 1) := by
      rw [hpm_eq, Nat.mul_sub_left_distrib, mul_one]
    have h1 : (p ^ m - p ^ (m - 2)) * (Q + 1) * (Q + 1) =
        p ^ (m - 2) * ((Q + 1) ^ 2 * (p ^ 2 - 1)) := by
      rw [hsub]; ring
    have h2 : p ^ (m - 2) * ((Q + 1) ^ 2 * (p ^ 2 - 1)) ≤ p ^ (m - 2) * (Q ^ 2 * p ^ 2) :=
      Nat.mul_le_mul_left _ halg
    have h3 : p ^ (m - 2) * (Q ^ 2 * p ^ 2) = Q * (Q * p ^ m) := by
      rw [hpm_eq]; ring
    have h4 : Q * (Q * p ^ m) ≤ Q * ((Q + 1) * R) :=
      Nat.mul_le_mul_left Q hlo
    have h5 : Q * ((Q + 1) * R) = Q * R * (Q + 1) := by ring
    omega
  refine ⟨hN_le, c35_wolstenholme_interval_sq_dvd_gcd hp hp5 he2 hlo_n ?_⟩
  simpa [he_add] using hn_lt

private lemma c36_bernoulli_pow_ge (Q B : ℕ) :
    (Q + B) * Q ^ B ≤ Q * (Q + 1) ^ B := by
  induction B with
  | zero => simp
  | succ k ih =>
    have hcoef : (Q + (k + 1)) * Q ≤ (Q + k) * (Q + 1) := by nlinarith
    calc
      (Q + (k + 1)) * Q ^ (k + 1)
          = ((Q + (k + 1)) * Q) * Q ^ k := by ring
      _ ≤ ((Q + k) * (Q + 1)) * Q ^ k := Nat.mul_le_mul_right (Q ^ k) hcoef
      _ = (Q + k) * Q ^ k * (Q + 1) := by ring
      _ ≤ Q * (Q + 1) ^ k * (Q + 1) := Nat.mul_le_mul_right (Q + 1) ih
      _ = Q * (Q + 1) ^ (k + 1) := by ring

private lemma c37_exists_simultaneous_pow_approx (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime ∧ 5 ≤ p)
    (Q K : ℕ) (hQ : 1 ≤ Q) (_hK : 1 ≤ K) :
    ∃ R : ℕ, 2 ^ K ≤ R ∧ ∀ p ∈ F, ∃ m : ℕ,
      Q * p ^ m ≤ (Q + 1) * R ∧ Q * R < (Q + 1) * p ^ m := by
  classical
  let P : ℕ := max 5 (F.sup id)
  let B : ℕ := Q * P
  have hP5 : 5 ≤ P := le_max_left 5 _
  have hB_pos : 1 ≤ B := by
    have : 1 * 5 ≤ Q * P := Nat.mul_le_mul hQ hP5
    omega
  have hpow_bound : ∀ p ∈ F, p * Q ^ B ≤ (Q + 1) ^ B := by
    intro p hp
    have hpP : p ≤ P := le_trans (Finset.le_sup (f := id) hp) (le_max_right 5 _)
    have hbern := c36_bernoulli_pow_ge Q B
    have hmul : Q * ((1 + P) * Q ^ B) ≤ Q * (Q + 1) ^ B := by
      have hQB : Q + B = Q * (1 + P) := by dsimp [B]; ring
      simpa [hQB, mul_assoc] using hbern
    have h1P : (1 + P) * Q ^ B ≤ (Q + 1) ^ B := Nat.le_of_mul_le_mul_left hmul (by omega)
    exact le_trans (Nat.mul_le_mul_right (Q ^ B) (by omega : p ≤ 1 + P)) h1P
  have hne : ∀ (p : F) (t : ℕ),
      ((Finset.range B).filter (fun b =>
        Q ^ (b + 1) * 2 ^ (t * K) < (Q + 1) ^ (b + 1) * p.1 ^ Nat.log p.1 (2 ^ (t * K)))).Nonempty := by
    intro p t
    refine ⟨B - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    have hB1 : B - 1 + 1 = B := by omega
    rw [hB1]
    have hp_gt1 : 1 < p.1 := (hF p.1 p.2).1.one_lt
    have hlt_pow : 2 ^ (t * K) < p.1 ^ (Nat.log p.1 (2 ^ (t * K)) + 1) :=
      Nat.lt_pow_succ_log_self hp_gt1 _
    have h1 : Q ^ B * 2 ^ (t * K) < Q ^ B * (p.1 * p.1 ^ Nat.log p.1 (2 ^ (t * K))) := by
      apply Nat.mul_lt_mul_of_pos_left
      · simpa [pow_succ, mul_comm] using hlt_pow
      · positivity
    have h2 : Q ^ B * (p.1 * p.1 ^ Nat.log p.1 (2 ^ (t * K))) ≤
        (Q + 1) ^ B * p.1 ^ Nat.log p.1 (2 ^ (t * K)) := by
      calc Q ^ B * (p.1 * p.1 ^ Nat.log p.1 (2 ^ (t * K)))
          = (p.1 * Q ^ B) * p.1 ^ Nat.log p.1 (2 ^ (t * K)) := by ring
        _ ≤ (Q + 1) ^ B * p.1 ^ Nat.log p.1 (2 ^ (t * K)) :=
            Nat.mul_le_mul_right _ (hpow_bound p.1 p.2)
    exact lt_of_lt_of_le h1 h2
  let bucket : F → ℕ → ℕ := fun p t =>
    ((Finset.range B).filter (fun b =>
      Q ^ (b + 1) * 2 ^ (t * K) < (Q + 1) ^ (b + 1) * p.1 ^ Nat.log p.1 (2 ^ (t * K)))).min' (hne p t)
  have hbucket_lt : ∀ (p : F) (t : ℕ), bucket p t < B := fun p t =>
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ (hne p t))).1
  have hbucket_hi : ∀ (p : F) (t : ℕ),
      Q ^ (bucket p t + 1) * 2 ^ (t * K) <
        (Q + 1) ^ (bucket p t + 1) * p.1 ^ Nat.log p.1 (2 ^ (t * K)) := fun p t =>
    (Finset.mem_filter.mp (Finset.min'_mem _ (hne p t))).2
  have hbucket_lo : ∀ (p : F) (t : ℕ),
      (Q + 1) ^ bucket p t * p.1 ^ Nat.log p.1 (2 ^ (t * K)) ≤
        Q ^ bucket p t * 2 ^ (t * K) := by
    intro p t
    rcases Nat.eq_zero_or_pos (bucket p t) with hb0 | hbpos
    · rw [hb0, pow_zero, pow_zero, one_mul, one_mul]
      exact Nat.pow_log_le_self p.1 (by positivity)
    · set b' := bucket p t - 1
      have hb' : b' + 1 = bucket p t := by omega
      have hnotmem : b' ∉ (Finset.range B).filter (fun b =>
          Q ^ (b + 1) * 2 ^ (t * K) < (Q + 1) ^ (b + 1) * p.1 ^ Nat.log p.1 (2 ^ (t * K))) := by
        intro hmem
        have hle := Finset.min'_le _ b' hmem
        change bucket p t ≤ b' at hle
        omega
      rw [Finset.mem_filter] at hnotmem
      have hb'_lt : b' < B := lt_of_lt_of_le (by omega) (le_of_lt (hbucket_lt p t))
      have hnotlt : ¬ (Q ^ (b' + 1) * 2 ^ (t * K) <
          (Q + 1) ^ (b' + 1) * p.1 ^ Nat.log p.1 (2 ^ (t * K))) := fun hlt =>
        hnotmem ⟨Finset.mem_range.mpr hb'_lt, hlt⟩
      rw [← hb']
      exact Nat.le_of_not_lt hnotlt
  let f : Fin (B ^ F.card + 1) → (F → Fin B) := fun t p => ⟨bucket p t.1, hbucket_lt p t.1⟩
  have hcard : Fintype.card (F → Fin B) < Fintype.card (Fin (B ^ F.card + 1)) := by
    simp
  obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hpair : ∃ t1 t2 : ℕ, t1 < t2 ∧ ∀ p : F, bucket p t1 = bucket p t2 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
    · refine ⟨u.1, v.1, hlt, fun p => ?_⟩
      have := congrArg (fun g => (g p).1) heq
      exact this
    · refine ⟨v.1, u.1, hgt, fun p => ?_⟩
      have := congrArg (fun g => (g p).1) heq.symm
      exact this
  obtain ⟨t1, t2, ht12, hbeq⟩ := hpair
  refine ⟨2 ^ ((t2 - t1) * K), ?_, ?_⟩
  · exact Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left K (by omega))
  · intro p hp
    set a1 := Nat.log p (2 ^ (t1 * K))
    set a2 := Nat.log p (2 ^ (t2 * K))
    set b := bucket ⟨p, hp⟩ t1
    have hb2 : bucket ⟨p, hp⟩ t2 = b := (hbeq ⟨p, hp⟩).symm
    have hmul : 2 ^ (t1 * K) * 2 ^ ((t2 - t1) * K) = 2 ^ (t2 * K) := by
      rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le (le_of_lt ht12)]
    have ha12 : a1 ≤ a2 :=
      Nat.log_mono_right (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right K (le_of_lt ht12)))
    have hlo1 : (Q + 1) ^ b * p ^ a1 ≤ Q ^ b * 2 ^ (t1 * K) := hbucket_lo ⟨p, hp⟩ t1
    have hhi1 : Q ^ (b + 1) * 2 ^ (t1 * K) < (Q + 1) ^ (b + 1) * p ^ a1 := hbucket_hi ⟨p, hp⟩ t1
    have hlo2 : (Q + 1) ^ b * p ^ a2 ≤ Q ^ b * (2 ^ (t1 * K) * 2 ^ ((t2 - t1) * K)) := by
      rw [hmul]
      simpa [hb2, a2] using hbucket_lo ⟨p, hp⟩ t2
    have hhi2 : Q ^ (b + 1) * (2 ^ (t1 * K) * 2 ^ ((t2 - t1) * K)) < (Q + 1) ^ (b + 1) * p ^ a2 := by
      rw [hmul]
      simpa [hb2, a2] using hbucket_hi ⟨p, hp⟩ t2
    have hp1 : 1 ≤ p := le_trans (by omega) (hF p hp).2
    have hX1 : 1 ≤ 2 ^ (t1 * K) := Nat.one_le_pow _ _ (by omega)
    have hrat := c17_bucket_ratio_of_same_bucket hQ hp1 hX1 ha12 hlo1 hhi1 hlo2 hhi2
    exact ⟨a2 - a1, le_of_lt hrat.2, hrat.1⟩

private theorem c37_infinitely_many_sq_primes_ge_five_dvd_gcd (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Prime ∧ 5 ≤ p) (N : ℕ) :
    ∃ n ≥ N, ∀ p ∈ F, p ^ 2 ∣
      (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm (fun x => x)) := by
  let P : ℕ := max 5 (F.sup id)
  let Q : ℕ := 3 * P ^ 2 + 1
  let K : ℕ := Nat.log 2 (2 * max N (P ^ 3)) + 1
  have hQ : 1 ≤ Q := by omega
  have hK : 1 ≤ K := by omega
  obtain ⟨R, hRK, hR⟩ := c37_exists_simultaneous_pow_approx F hF Q K hQ hK
  have h2K : 2 * max N (P ^ 3) < 2 ^ K := Nat.lt_pow_succ_log_self (by omega) _
  have hR_ge : 2 * max N (P ^ 3) ≤ R := le_trans (le_of_lt h2K) hRK
  refine ⟨(Q * R) / (Q + 1), ?_, ?_⟩
  · have hmul : N * (Q + 1) ≤ Q * R := by
      have h1 : 2 * N ≤ R := le_trans (Nat.mul_le_mul_left 2 (le_max_left N (P ^ 3))) hR_ge
      nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul
  · intro p hp
    obtain ⟨m, hlo, hhi⟩ := hR p hp
    have hpP : p ≤ P := le_trans (Finset.le_sup (f := id) hp) (le_max_right 5 _)
    have hQp : 3 * p ^ 2 + 1 ≤ Q := by
      have : p ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hpP 2
      dsimp [Q]
      omega
    have hRp : 2 * max N (p ^ 3) ≤ R := by
      have h3 : p ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left hpP 3
      have hm : max N (p ^ 3) ≤ max N (P ^ 3) := max_le_max_left N h3
      exact le_trans (Nat.mul_le_mul_left 2 hm) hR_ge
    exact (c36_wolstenholme_downward_shift (hF p hp).1 (hF p hp).2 hQp hRp hlo hhi).2

private lemma c37_sum_two_pow_seven_thirds_le (m : ℕ) :
    ∑ q ∈ Finset.range m, 2 ^ (7 * q / 3) ≤ 2 ^ (7 * m / 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∑ q ∈ Finset.range m, 2 ^ (7 * q / 3) + 2 ^ (7 * m / 3) ≤
        2 ^ (7 * m / 3) + 2 ^ (7 * m / 3) := Nat.add_le_add_right ih _
    have h2 : 2 ^ (7 * m / 3) + 2 ^ (7 * m / 3) = 2 ^ (7 * m / 3 + 1) := by
      rw [pow_succ, mul_two]
    have h3 : 2 ^ (7 * m / 3 + 1) ≤ 2 ^ (7 * (m + 1) / 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma c37_stageF_dyadic_symmDiff_le_bad_pairs {j : ℕ} (_hj : 2 ≤ j) :
    ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      (symmDiff
        (((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter
          (fun p => p ^ 2 ∣
            (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
              ((Finset.Icc 1 n).lcm fun x => x)))
        (((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 (n + 1)).lcm fun x => x)).primeFactors.filter
          (fun p => p ^ 2 ∣
            (∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
              ((Finset.Icc 1 (n + 1)).lcm fun x => x)))).card ≤
    2 * ∑ q ∈ Finset.Icc 1 (j / 2),
      ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p),
        ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
          p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 m, ((Finset.Icc 1 m).lcm fun x => x) / i) ∧
          p ^ 2 ≤ m ∧
          (m % p ^ (Nat.log p m - 1) = 0 ∨
           m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))).card := by
  classical
  let A : ℕ → ℕ := fun n => ∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i
  let L : ℕ → ℕ := fun n => (Finset.Icc 1 n).lcm fun x => x
  let G : ℕ → ℕ := fun n => (A n).gcd (L n)
  let S2 : ℕ → Finset ℕ := fun n => (G n).primeFactors.filter (fun p => p ^ 2 ∣ G n)
  let Pset : Finset ℕ :=
    (Finset.Icc 1 (j / 2)).biUnion (fun q =>
      (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p))
  let Bad : ℕ → Finset ℕ := fun p =>
    (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
      p ^ 2 ∣ A m ∧ p ^ 2 ≤ m ∧
      (m % p ^ (Nat.log p m - 1) = 0 ∨
       m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))
  have hG_pos : ∀ n, 1 ≤ n → G n ≠ 0 := by
    intro n hn
    have hLpos : 0 < L n := by
      exact Nat.pos_of_ne_zero (by
        intro h0
        have hmem : ∀ x ∈ Finset.Icc 1 n, x ≠ 0 := fun x hx => by
          have := (Finset.mem_Icc.mp hx).1; omega
        have := Finset.lcm_eq_zero_iff.mp h0
        rcases this with ⟨x, hx, hx0⟩
        exact hmem x hx hx0)
    have hApos : 0 < A n := by
      have h1mem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
      have hle : L n / 1 ≤ A n :=
        Finset.single_le_sum (f := fun i => L n / i) (fun _ _ => Nat.zero_le _) h1mem
      rw [Nat.div_one] at hle
      exact lt_of_lt_of_le hLpos hle
    exact Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hApos)
  have hmem_S2_iff : ∀ n p, 1 ≤ n → (p ∈ S2 n ↔ p.Prime ∧ p ^ 2 ∣ G n) := by
    intro n p hn
    constructor
    · intro h
      have hf := Finset.mem_filter.mp h
      exact ⟨(Nat.mem_primeFactors.mp hf.1).1, hf.2⟩
    · rintro ⟨hp, hdvd⟩
      refine Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, ?_, hG_pos n hn⟩, hdvd⟩
      exact dvd_trans (dvd_pow_self p (by omega : 2 ≠ 0)) hdvd
  have hS2_props : ∀ n p, 1 ≤ n → p ∈ S2 n → p.Prime ∧ 3 ≤ p ∧ p ^ 2 ∣ A n ∧ p ^ 2 ≤ n := by
    intro n p hn hmem
    have ⟨hp, hdvd⟩ := (hmem_S2_iff n p hn).mp hmem
    have hA : p ^ 2 ∣ A n := dvd_trans hdvd (Nat.gcd_dvd_left _ _)
    have hL : p ^ 2 ∣ L n := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
    have hp_le : p ^ 2 ≤ n := (c2_prime_pow_dvd_harmL_iff hp (by omega : 1 ≤ 2)).mp hL
    have hp3 : 3 ≤ p := by
      have hp2 : 2 ≤ p := hp.two_le
      by_contra hlt
      have hp_eq2 : p = 2 := by omega
      subst hp_eq2
      exact c2_not_two_dvd_harmA hn (dvd_trans (by decide : 2 ∣ 2 ^ 2) hA)
    exact ⟨hp, hp3, hA, hp_le⟩
  have hPset_mem : ∀ p m, p.Prime → 3 ≤ p → p ^ 2 ≤ m → m < 2 ^ (j + 1) → p ∈ Pset := by
    intro p m hp hp3 hp2 hm_lt
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 p, ?_, ?_⟩
    · refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · exact Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 1 ≤ p)
      · have hq : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
        have h2q : 2 ^ (2 * Nat.log 2 p) < 2 ^ (j + 1) := by
          calc 2 ^ (2 * Nat.log 2 p) = (2 ^ Nat.log 2 p) ^ 2 := by rw [mul_comm, pow_mul]
            _ ≤ p ^ 2 := Nat.pow_le_pow_left hq 2
            _ ≤ m := hp2
            _ < 2 ^ (j + 1) := hm_lt
        have hlt : 2 * Nat.log 2 p < j + 1 :=
          (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2q
        omega
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega),
        Nat.lt_pow_succ_log_self (by omega) p⟩, hp, hp3⟩
  have hsymm_step : ∀ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ∀ p ∈ symmDiff (S2 n) (S2 (n + 1)),
      p.Prime ∧ 3 ≤ p ∧ p ^ (Nat.log p (n + 1) - 1) ∣ n + 1 ∧ n + 1 < 2 ^ (j + 1) := by
    intro n hn p hp_sym
    have hn_lo : 2 ^ j ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_hi : n < 2 ^ (j + 1) := (Finset.mem_Ico.mp hn).2
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow j 2 (by omega)) hn_lo
    have hcases := Finset.mem_symmDiff.mp hp_sym
    have hp_info : p.Prime ∧ 3 ≤ p ∧ p ^ 2 ≤ n + 1 := by
      rcases hcases with ⟨h1, _⟩ | ⟨h2, _⟩
      · have ⟨hp, hp3, _, hle⟩ := hS2_props n p hn1 h1
        exact ⟨hp, hp3, le_trans hle (Nat.le_succ n)⟩
      · have ⟨hp, hp3, _, hle⟩ := hS2_props (n + 1) p (by omega) h2
        exact ⟨hp, hp3, hle⟩
    rcases hp_info with ⟨hp, hp3, hp2_le⟩
    have hdiff : (p ^ 2 ∣ G n) ↔ ¬ (p ^ 2 ∣ G (n + 1)) := by
      rw [← (show (p ∈ S2 n) ↔ (p ^ 2 ∣ G n) from
              ⟨fun h => ((hmem_S2_iff n p hn1).mp h).2, fun h => (hmem_S2_iff n p hn1).mpr ⟨hp, h⟩⟩),
          ← (show (p ∈ S2 (n + 1)) ↔ (p ^ 2 ∣ G (n + 1)) from
              ⟨fun h => ((hmem_S2_iff (n + 1) p (by omega)).mp h).2,
               fun h => (hmem_S2_iff (n + 1) p (by omega)).mpr ⟨hp, h⟩⟩)]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · exact ⟨fun h => absurd h h2, fun h => absurd h1 h⟩
    have hdvd_pow : p ^ (Nat.log p (n + 1) - 1) ∣ n + 1 :=
      c34_mem_symmDiff_sq_support_imp_pow_dvd hp hn1 hdiff
    have hlog2 : 2 ≤ Nat.log p (n + 1) := Nat.le_log_of_pow_le hp.one_lt hp2_le
    have hne_top : n + 1 ≠ 2 ^ (j + 1) := by
      intro heq
      have hp_dvd : p ∣ 2 ^ (j + 1) := by
        rw [← heq]
        exact dvd_trans (dvd_pow_self p (by omega : Nat.log p (n + 1) - 1 ≠ 0)) hdvd_pow
      have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hp_dvd
      have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by omega) hp_dvd2
      omega
    exact ⟨hp, hp3, hdvd_pow, by omega⟩
  have hdisj_Pset : Set.PairwiseDisjoint (Finset.Icc 1 (j / 2) : Set ℕ)
      (fun q => (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p)) := by
    intro q1 _ q2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (q1 + 1) ≤ 2 ^ q2 := Nat.pow_le_pow_right (by omega) hlt
      omega
    · have : 2 ^ (q2 + 1) ≤ 2 ^ q1 := Nat.pow_le_pow_right (by omega) hgt
      omega
  have hRHS_eq : ∑ p ∈ Pset, (Bad p).card =
      ∑ q ∈ Finset.Icc 1 (j / 2),
        ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p),
          (Bad p).card := by
    rw [Finset.sum_biUnion hdisj_Pset]
  have hsum_left : ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (S2 n \ S2 (n + 1)).card ≤
      ∑ p ∈ Pset, (Bad p).card := by
    have hsub : ∀ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        S2 n \ S2 (n + 1) ⊆ Pset.filter (fun p => n ∈ Bad p) := by
      intro n hn p hp_sdiff
      have hp_sym : p ∈ symmDiff (S2 n) (S2 (n + 1)) :=
        Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hp_sdiff))
      have ⟨hp, hp3, hdvd_pow, _⟩ := hsymm_step n hn p hp_sym
      have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow j 2 (by omega)) (Finset.mem_Ico.mp hn).1
      have ⟨_, _, hA, hp2⟩ := hS2_props n p hn1 (Finset.mem_sdiff.mp hp_sdiff).1
      have hp_P : p ∈ Pset := hPset_mem p n hp hp3 hp2 (Finset.mem_Ico.mp hn).2
      have hlog_le : Nat.log p n ≤ Nat.log p (n + 1) := Nat.log_mono_right (Nat.le_succ n)
      have hdvd_n1 : p ^ (Nat.log p n - 1) ∣ n + 1 :=
        dvd_trans (pow_dvd_pow p (Nat.sub_le_sub_right hlog_le 1)) hdvd_pow
      have hlog_ge2 : 2 ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hp2
      set D := p ^ (Nat.log p n - 1)
      have hD_ge2 : 2 ≤ D := by
        have h1 : p ^ 1 ≤ D := Nat.pow_le_pow_right (by omega) (by omega)
        simp only [pow_one] at h1
        omega
      have hmod : n % D = D - 1 := by
        rcases hdvd_n1 with ⟨k, hk⟩
        have hk1 : 1 ≤ k := by
          rcases k with _ | k
          · omega
          · omega
        have hn_eq : n = (D - 1) + D * (k - 1) := by
          have : D * k = D * (k - 1) + D := by
            conv_lhs => rw [← Nat.sub_add_cancel hk1, mul_add, mul_one]
          omega
        rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      exact Finset.mem_filter.mpr ⟨hp_P, Finset.mem_filter.mpr ⟨hn, hA, hp2, Or.inr hmod⟩⟩
    calc ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (S2 n \ S2 (n + 1)).card
        ≤ ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (Pset.filter (fun p => n ∈ Bad p)).card :=
          Finset.sum_le_sum (fun n hn => Finset.card_le_card (hsub n hn))
      _ = ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ∑ p ∈ Pset, if n ∈ Bad p then 1 else 0 := by
          simp only [Finset.card_filter]
      _ = ∑ p ∈ Pset, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), if n ∈ Bad p then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ p ∈ Pset, ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => n ∈ Bad p)).card := by
          simp only [Finset.card_filter]
      _ ≤ ∑ p ∈ Pset, (Bad p).card := by
          refine Finset.sum_le_sum (fun p _ => Finset.card_le_card ?_)
          intro m hm
          exact (Finset.mem_filter.mp hm).2
  have hsum_right : ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (S2 (n + 1) \ S2 n).card ≤
      ∑ p ∈ Pset, (Bad p).card := by
    have hsub : ∀ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        S2 (n + 1) \ S2 n ⊆ Pset.filter (fun p => n + 1 ∈ Bad p) := by
      intro n hn p hp_sdiff
      have hp_sym : p ∈ symmDiff (S2 n) (S2 (n + 1)) :=
        Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hp_sdiff))
      have ⟨hp, hp3, hdvd_pow, hn1_lt⟩ := hsymm_step n hn p hp_sym
      have hn1_mem : n + 1 ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)) :=
        Finset.mem_Ico.mpr ⟨le_trans (Finset.mem_Ico.mp hn).1 (Nat.le_succ n), hn1_lt⟩
      have ⟨_, _, hA, hp2⟩ := hS2_props (n + 1) p (by omega) (Finset.mem_sdiff.mp hp_sdiff).1
      have hp_P : p ∈ Pset := hPset_mem p (n + 1) hp hp3 hp2 hn1_lt
      have hmod : (n + 1) % p ^ (Nat.log p (n + 1) - 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd_pow
      exact Finset.mem_filter.mpr ⟨hp_P, Finset.mem_filter.mpr ⟨hn1_mem, hA, hp2, Or.inl hmod⟩⟩
    calc ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (S2 (n + 1) \ S2 n).card
        ≤ ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (Pset.filter (fun p => n + 1 ∈ Bad p)).card :=
          Finset.sum_le_sum (fun n hn => Finset.card_le_card (hsub n hn))
      _ = ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ∑ p ∈ Pset, if n + 1 ∈ Bad p then 1 else 0 := by
          simp only [Finset.card_filter]
      _ = ∑ p ∈ Pset, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), if n + 1 ∈ Bad p then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ p ∈ Pset, ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => n + 1 ∈ Bad p)).card := by
          simp only [Finset.card_filter]
      _ ≤ ∑ p ∈ Pset, (Bad p).card := by
          refine Finset.sum_le_sum (fun p _ => ?_)
          refine Finset.card_le_card_of_injOn (fun n => n + 1) ?_ ?_
          · intro n hn
            exact (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
          · intro a _ b _ hab
            exact Nat.succ.inj hab
  have hcard_symm : ∀ n, (symmDiff (S2 n) (S2 (n + 1))).card =
      (S2 n \ S2 (n + 1)).card + (S2 (n + 1) \ S2 n).card := by
    intro n
    rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  calc ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (symmDiff (S2 n) (S2 (n + 1))).card
      = ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), ((S2 n \ S2 (n + 1)).card + (S2 (n + 1) \ S2 n).card) := by
        refine Finset.sum_congr rfl (fun n _ => hcard_symm n)
    _ = (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (S2 n \ S2 (n + 1)).card) +
        (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (S2 (n + 1) \ S2 n).card) :=
        Finset.sum_add_distrib
    _ ≤ ∑ p ∈ Pset, (Bad p).card + ∑ p ∈ Pset, (Bad p).card :=
        Nat.add_le_add hsum_left hsum_right
    _ = 2 * ∑ p ∈ Pset, (Bad p).card := by ring
    _ = 2 * ∑ q ∈ Finset.Icc 1 (j / 2),
          ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p),
            (Bad p).card := by rw [hRHS_eq]

private lemma c38_stageF_log_eq_two_and_quot_lt {j q p m : ℕ}
    (hq_lo : (j + 1) / 3 + 1 ≤ q) (hp_lo : 2 ^ q ≤ p)
    (hm_lo : p ^ 2 ≤ m) (hm_hi : m < 2 ^ (j + 1)) :
    Nat.log p m = 2 ∧ m / p ^ 2 < 2 ^ (j + 1 - 2 * q) ∧ 2 ^ (j + 1 - 2 * q) ≤ p := by
  have hq1 : 1 ≤ q := by omega
  have hp2 : 2 ≤ p := le_trans (by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hq1
    simpa using this) hp_lo
  have h3q : j + 1 ≤ 3 * q := by omega
  have hm_lt_p3 : m < p ^ 3 := by
    have h1 : 2 ^ (j + 1) ≤ 2 ^ (3 * q) := Nat.pow_le_pow_right (by omega) h3q
    have h2 : 2 ^ (3 * q) = (2 ^ q) ^ 3 := by rw [Nat.mul_comm, Nat.pow_mul]
    have h3 : (2 ^ q) ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hp_lo 3
    omega
  have hm_pos : m ≠ 0 := by
    have : 0 < p ^ 2 := by positivity
    omega
  have hlog : Nat.log p m = 2 := by
    rw [Nat.log_eq_iff (Or.inr ⟨by omega, hm_pos⟩)]
    exact ⟨hm_lo, hm_lt_p3⟩
  have h2q : 2 * q ≤ j := by
    have hpow : 2 ^ (2 * q) < 2 ^ (j + 1) := by
      have h1 : 2 ^ (2 * q) = (2 ^ q) ^ 2 := by rw [Nat.mul_comm, Nat.pow_mul]
      have h2 : (2 ^ q) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_lo 2
      omega
    have hlt : 2 * q < j + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow
    omega
  have hquot : m / p ^ 2 < 2 ^ (j + 1 - 2 * q) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < p ^ 2)]
    have h1 : 2 ^ (j + 1) = 2 ^ (j + 1 - 2 * q) * 2 ^ (2 * q) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have h2 : 2 ^ (2 * q) ≤ p ^ 2 := by
      rw [Nat.mul_comm, Nat.pow_mul]
      exact Nat.pow_le_pow_left hp_lo 2
    calc
      m < 2 ^ (j + 1) := hm_hi
      _ = 2 ^ (j + 1 - 2 * q) * 2 ^ (2 * q) := h1
      _ ≤ 2 ^ (j + 1 - 2 * q) * p ^ 2 := Nat.mul_le_mul_left _ h2
  have hL_le : 2 ^ (j + 1 - 2 * q) ≤ p := by
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : j + 1 - 2 * q ≤ q)) hp_lo
  exact ⟨hlog, hquot, hL_le⟩

private lemma c38_stageF_eq_reconstruct {p e m : ℕ} (he : 1 ≤ e)
    (hmod : m % p ^ (e - 1) = 0 ∨ m % p ^ (e - 1) = p ^ (e - 1) - 1) :
    m = p ^ e * (m / p ^ e) + p ^ (e - 1) * ((m % p ^ e) / p ^ (e - 1)) +
      (if decide (m % p ^ (e - 1) = 0) then 0 else p ^ (e - 1) - 1) := by
  have hdvd : p ^ (e - 1) ∣ p ^ e := Nat.pow_dvd_pow p (by omega)
  have hmod_eq : (m % p ^ e) % p ^ (e - 1) = m % p ^ (e - 1) :=
    Nat.mod_mod_of_dvd m hdvd
  have hrem : m % p ^ (e - 1) =
      if decide (m % p ^ (e - 1) = 0) then 0 else p ^ (e - 1) - 1 := by
    by_cases hz : m % p ^ (e - 1) = 0
    · simp only [hz, decide_true, ↓reduceIte]
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases hmod with h0 | h1
      · exact absurd h0 hz
      · exact h1
  have hdiv1 := Nat.div_add_mod m (p ^ e)
  have hdiv2 := Nat.div_add_mod (m % p ^ e) (p ^ (e - 1))
  omega

private lemma c38_stageF_log_mem_Icc {j p m : ℕ} (hp3 : 3 ≤ p)
    (hm_lo : 2 ^ j ≤ m) (hm_hi : m < 2 ^ (j + 1)) :
    Nat.log p m ∈ Finset.Icc (Nat.log p (2 ^ j)) (Nat.log p (2 ^ j) + 1) := by
  rw [Finset.mem_Icc]
  refine ⟨Nat.log_mono_right hm_lo, ?_⟩
  have hlt1 : 2 ^ j < p ^ (Nat.log p (2 ^ j) + 1) :=
    Nat.lt_pow_succ_log_self (by omega : 1 < p) (2 ^ j)
  have hm_lt : m < p ^ (Nat.log p (2 ^ j) + 2) := by
    have h1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : p ^ (Nat.log p (2 ^ j) + 2) = p * p ^ (Nat.log p (2 ^ j) + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h3 : 2 * 2 ^ j ≤ p * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
    have h4 : p * 2 ^ j < p * p ^ (Nat.log p (2 ^ j) + 1) :=
      Nat.mul_lt_mul_of_pos_left hlt1 (by omega)
    omega
  have hm_ne : m ≠ 0 := by
    have : 0 < 2 ^ j := by positivity
    omega
  have hlog_lt : Nat.log p m < Nat.log p (2 ^ j) + 2 :=
    Nat.log_lt_of_lt_pow hm_ne hm_lt
  omega

private lemma c38_le_eight_mul_two_pow_div_three {c M : ℕ} (h : c ^ 3 ≤ 64 * 2 ^ M) :
    c ≤ 8 * 2 ^ (M / 3) := by
  have hpow : c ^ 3 ≤ (8 * 2 ^ (M / 3)) ^ 3 := by
    have hM : M ≤ 3 * (M / 3) + 2 := by omega
    have h2M : 2 ^ M ≤ 2 ^ (3 * (M / 3) + 2) := Nat.pow_le_pow_right (by omega) hM
    have hmul : 2 ^ (3 * (M / 3) + 2) = 4 * (2 ^ (M / 3)) ^ 3 := by
      rw [Nat.pow_add, Nat.mul_comm 3 (M / 3), Nat.pow_mul]
      ring
    have hrhs : (8 * 2 ^ (M / 3)) ^ 3 = 512 * (2 ^ (M / 3)) ^ 3 := by ring
    omega
  by_contra hlt
  push Not at hlt
  have hlt3 : (8 * 2 ^ (M / 3)) ^ 3 < c ^ 3 := Nat.pow_lt_pow_left hlt (by omega)
  omega

private lemma c38_card_primes_dyadic_le (q : ℕ) :
    ((Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p)).card ≤ 2 ^ q := by
  calc
    ((Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p)).card
        ≤ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).card := Finset.card_filter_le _ _
    _ = 2 ^ (q + 1) - 2 ^ q := Nat.card_Ico _ _
    _ = 2 ^ q := by rw [Nat.pow_succ]; omega

private lemma c38_zmod_harm_eq_zero_of_dvd {p d : ℕ} (hp : p.Prime) (hdp : d < p)
    (hdvd : p ∣ ∑ i ∈ Finset.Icc 1 d, ((Finset.Icc 1 d).lcm fun x => x) / i) :
    (∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  set L := (Finset.Icc 1 d).lcm (fun x => x)
  have hL_ndvd : ¬ p ∣ L := by
    have hprod_dvd : L ∣ ∏ x ∈ Finset.Icc 1 d, x := by
      apply Finset.lcm_dvd
      intro x hx
      exact Finset.dvd_prod_of_mem _ hx
    intro hdiv
    have hp_prod : p ∣ ∏ x ∈ Finset.Icc 1 d, x := dvd_trans hdiv hprod_dvd
    rcases (hp.prime.dvd_finsetProd_iff _).mp hp_prod with ⟨x, hx, hpx⟩
    rw [Finset.mem_Icc] at hx
    have : p ≤ x := Nat.le_of_dvd (by omega) hpx
    omega
  have hL_ne : (L : ZMod p) ≠ 0 := by
    intro h0
    exact hL_ndvd ((ZMod.natCast_eq_zero_iff L p).mp h0)
  have hsum_cast :
      ((∑ i ∈ Finset.Icc 1 d, L / i : ℕ) : ZMod p) =
        (L : ZMod p) * ∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹ := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    have hk_dvd : k ∣ L := Finset.dvd_lcm hk
    have hk_mul : k * (L / k) = L := Nat.mul_div_cancel' hk_dvd
    have hk_ne : (k : ZMod p) ≠ 0 := by
      intro h0
      have hpk : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
      have : p ≤ k := Nat.le_of_dvd (by omega) hpk
      omega
    have hcast : (k : ZMod p) * ((L / k : ℕ) : ZMod p) = (L : ZMod p) := by
      rw [← Nat.cast_mul, hk_mul]
    calc
      ((L / k : ℕ) : ZMod p) = (k : ZMod p)⁻¹ * ((k : ZMod p) * ((L / k : ℕ) : ZMod p)) := by
        rw [inv_mul_cancel_left₀ hk_ne]
      _ = (k : ZMod p)⁻¹ * (L : ZMod p) := by rw [hcast]
      _ = (L : ZMod p) * (k : ZMod p)⁻¹ := mul_comm _ _
  have hzero : ((∑ i ∈ Finset.Icc 1 d, L / i : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  rw [hsum_cast] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hL_ne

private lemma c38_stageF_range2a_shell_le {j q : ℕ} (hq_lo : (j + 1) / 3 + 1 ≤ q) (hq2 : 2 * q ≤ j) :
    ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p),
      ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
        p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 m, ((Finset.Icc 1 m).lcm fun x => x) / i) ∧
        p ^ 2 ≤ m ∧
        (m % p ^ (Nat.log p m - 1) = 0 ∨ m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))).card
      ≤ 256 * 2 ^ ((2 * j + q + 2) / 3) := by
  set Pq := (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p)
  set L := 2 ^ (j + 1 - 2 * q)
  have hper_p : ∀ p ∈ Pq,
      ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
        p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 m, ((Finset.Icc 1 m).lcm fun x => x) / i) ∧
        p ^ 2 ≤ m ∧
        (m % p ^ (Nat.log p m - 1) = 0 ∨ m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))).card
      ≤ 256 * 2 ^ (2 * (j + 1 - 2 * q) / 3 + 2 * q / 3) := by
    intro p hp_mem
    have hp_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1
    have hp_pr := (Finset.mem_filter.mp hp_mem).2.1
    have hp3 := (Finset.mem_filter.mp hp_mem).2.2
    have hL_le_p : L ≤ p :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega : j + 1 - 2 * q ≤ q)) hp_Ico.1
    set S := (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
      p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 m, ((Finset.Icc 1 m).lcm fun x => x) / i) ∧
      p ^ 2 ≤ m ∧
      (m % p ^ (Nat.log p m - 1) = 0 ∨ m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))
    set Z0 := (Finset.range L).filter (fun d : ℕ => (∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) = 0)
    set cval : ℕ → ZMod p := fun d =>
      -(((∑ i ∈ Finset.Icc 1 d, ((Finset.Icc 1 d).lcm fun x => x) / i) / p : ℕ) : ZMod p) *
        ((((Finset.Icc 1 d).lcm fun x => x : ℕ) : ZMod p))⁻¹
    set Z1 : ℕ → Finset ℕ := fun d =>
      (Finset.range p).filter (fun d1 : ℕ => (∑ k ∈ Finset.Icc 1 d1, (k : ZMod p)⁻¹) = cval d)
    set T := (Z0.sigma Z1) ×ˢ (Finset.univ : Finset Bool)
    let f : ℕ → (Σ _ : ℕ, ℕ) × Bool := fun m =>
      (⟨m / p ^ 2, (m % p ^ 2) / p⟩, decide (m % p = 0))
    have hcard_le : S.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn f
      · intro m hm
        have hm_f := Finset.mem_filter.mp hm
        have hm_Ico := Finset.mem_Ico.mp hm_f.1
        have hm_dvd := hm_f.2.1
        have hm_p2 := hm_f.2.2.1
        have hlog_info := c38_stageF_log_eq_two_and_quot_lt hq_lo hp_Ico.1 hm_p2 hm_Ico.2
        have hlog2 : Nat.log p m = 2 := hlog_info.1
        have hquot_lt : m / p ^ 2 < L := hlog_info.2.1
        have hde_lt_p : m / p ^ 2 < p := lt_of_lt_of_le hquot_lt hL_le_p
        have hd1_lt : (m % p ^ 2) / p < p := by
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
          have hp2_eq : p ^ 2 = p * p := by ring
          rw [← hp2_eq]
          exact Nat.mod_lt m (by positivity)
        have hstage := c31_stageE_two_digit_implies_dvd_and_shifted_level hp_pr hp3 hm_p2 hm_dvd
        simp only [hlog2, Nat.reduceSub, Nat.pow_one] at hstage
        have hde_mem : m / p ^ 2 ∈ Z0 := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨hquot_lt, c38_zmod_harm_eq_zero_of_dvd hp_pr hde_lt_p hstage.1⟩
        have hd1_mem : (m % p ^ 2) / p ∈ Z1 (m / p ^ 2) := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨hd1_lt, hstage.2⟩
        simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_sigma, Finset.mem_univ, and_true, f]
        exact ⟨hde_mem, hd1_mem⟩
      · intro m1 hm1 m2 hm2 hf
        have hm1_f := Finset.mem_filter.mp hm1
        have hm2_f := Finset.mem_filter.mp hm2
        have hm1_Ico := Finset.mem_Ico.mp hm1_f.1
        have hm2_Ico := Finset.mem_Ico.mp hm2_f.1
        have hlog1 : Nat.log p m1 = 2 :=
          (c38_stageF_log_eq_two_and_quot_lt hq_lo hp_Ico.1 hm1_f.2.2.1 hm1_Ico.2).1
        have hlog2 : Nat.log p m2 = 2 :=
          (c38_stageF_log_eq_two_and_quot_lt hq_lo hp_Ico.1 hm2_f.2.2.1 hm2_Ico.2).1
        have hmod1 : m1 % p ^ (2 - 1) = 0 ∨ m1 % p ^ (2 - 1) = p ^ (2 - 1) - 1 := by
          simpa [hlog1] using hm1_f.2.2.2
        have hmod2 : m2 % p ^ (2 - 1) = 0 ∨ m2 % p ^ (2 - 1) = p ^ (2 - 1) - 1 := by
          simpa [hlog2] using hm2_f.2.2.2
        have hpair_eq : (⟨m1 / p ^ 2, (m1 % p ^ 2) / p⟩ : Σ _ : ℕ, ℕ) =
            ⟨m2 / p ^ 2, (m2 % p ^ 2) / p⟩ := congrArg Prod.fst hf
        have hde_eq : m1 / p ^ 2 = m2 / p ^ 2 := congrArg Sigma.fst hpair_eq
        have hd1_eq : (m1 % p ^ 2) / p = (m2 % p ^ 2) / p := congrArg Sigma.snd hpair_eq
        have hb_eq : decide (m1 % p = 0) = decide (m2 % p = 0) := congrArg Prod.snd hf
        have hrec1 := c38_stageF_eq_reconstruct (p := p) (e := 2) (by omega) hmod1
        have hrec2 := c38_stageF_eq_reconstruct (p := p) (e := 2) (by omega) hmod2
        simp only [Nat.reduceSub, Nat.pow_one] at hrec1 hrec2
        rw [hrec1, hrec2, hde_eq, hd1_eq, hb_eq]
    have hZ0_cube : Z0.card ^ 3 ≤ 64 * 2 ^ (2 * (j + 1 - 2 * q)) := by
      have h1 : Z0.card ^ 3 ≤ 64 * L ^ 2 :=
        c32_card_shifted_harm_level_set_range_le hp_pr (Nat.one_le_two_pow) hL_le_p 0
      have hL2 : L ^ 2 = 2 ^ (2 * (j + 1 - 2 * q)) := by
        simp only [L]
        rw [← Nat.pow_mul, Nat.mul_comm]
      rw [hL2] at h1
      exact h1
    have hZ0_le : Z0.card ≤ 8 * 2 ^ (2 * (j + 1 - 2 * q) / 3) :=
      c38_le_eight_mul_two_pow_div_three hZ0_cube
    have hZ1_le : ∀ d, (Z1 d).card ≤ 16 * 2 ^ (2 * q / 3) := fun d =>
      c32_card_shifted_harm_level_set_dyadic_le hp_pr hp_Ico.2 (cval d)
    have hsig_le : (Z0.sigma Z1).card ≤ (8 * 2 ^ (2 * (j + 1 - 2 * q) / 3)) * (16 * 2 ^ (2 * q / 3)) := by
      rw [Finset.card_sigma]
      calc
        ∑ d ∈ Z0, (Z1 d).card ≤ ∑ _d ∈ Z0, (16 * 2 ^ (2 * q / 3)) :=
          Finset.sum_le_sum (fun d _ => hZ1_le d)
        _ = Z0.card * (16 * 2 ^ (2 * q / 3)) := by simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ (8 * 2 ^ (2 * (j + 1 - 2 * q) / 3)) * (16 * 2 ^ (2 * q / 3)) :=
          Nat.mul_le_mul_right _ hZ0_le
    have hT_le : T.card ≤ 256 * 2 ^ (2 * (j + 1 - 2 * q) / 3 + 2 * q / 3) := by
      simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_bool]
      rw [Nat.pow_add]
      have hmul : (Z0.sigma Z1).card * 2 ≤
          ((8 * 2 ^ (2 * (j + 1 - 2 * q) / 3)) * (16 * 2 ^ (2 * q / 3))) * 2 :=
        Nat.mul_le_mul_right 2 hsig_le
      nlinarith
    exact le_trans hcard_le hT_le
  calc
    ∑ p ∈ Pq, ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
        p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 m, ((Finset.Icc 1 m).lcm fun x => x) / i) ∧
        p ^ 2 ≤ m ∧
        (m % p ^ (Nat.log p m - 1) = 0 ∨ m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))).card
      ≤ ∑ _p ∈ Pq, (256 * 2 ^ (2 * (j + 1 - 2 * q) / 3 + 2 * q / 3)) := Finset.sum_le_sum hper_p
    _ = Pq.card * (256 * 2 ^ (2 * (j + 1 - 2 * q) / 3 + 2 * q / 3)) := by
      simp only [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ q * (256 * 2 ^ (2 * (j + 1 - 2 * q) / 3 + 2 * q / 3)) :=
      Nat.mul_le_mul_right _ (c38_card_primes_dyadic_le q)
    _ = 256 * 2 ^ (q + (2 * (j + 1 - 2 * q) / 3 + 2 * q / 3)) := by
      rw [Nat.pow_add]
      ring
    _ ≤ 256 * 2 ^ ((2 * j + q + 2) / 3) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

private lemma c38_stageF_range2b_shell_le {j q : ℕ} (hq_lo : (j + 1) / 3 + 1 ≤ q) (_hq2 : 2 * q ≤ j) :
    ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p),
      ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
        p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 m, ((Finset.Icc 1 m).lcm fun x => x) / i) ∧
        p ^ 2 ≤ m ∧
        (m % p ^ (Nat.log p m - 1) = 0 ∨ m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))).card
      ≤ 160 * 2 ^ (2 * (j + 1 - 2 * q) + 2 * q / 3) := by
  set Pq := (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p)
  set L := 2 ^ (j + 1 - 2 * q)
  set harmA : ℕ → ℕ := fun d => ∑ i ∈ Finset.Icc 1 d, ((Finset.Icc 1 d).lcm fun x => x) / i
  have hfiber_le : ∀ p ∈ Pq, ∀ d ∈ Finset.Ico 1 L,
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
          p ^ 2 ∣ harmA m ∧ p ^ 2 ≤ m ∧
          (m % p ^ (Nat.log p m - 1) = 0 ∨ m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))).filter
        (fun m => m / p ^ 2 = d)).card
      ≤ if p ∈ (harmA d).primeFactors then 32 * 2 ^ (2 * q / 3) else 0 := by
    intro p hp_mem d hd_mem
    have hp_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1
    have hp_pr := (Finset.mem_filter.mp hp_mem).2.1
    have hp3 := (Finset.mem_filter.mp hp_mem).2.2
    have hd_Ico := Finset.mem_Ico.mp hd_mem
    set F := ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
      p ^ 2 ∣ harmA m ∧ p ^ 2 ≤ m ∧
      (m % p ^ (Nat.log p m - 1) = 0 ∨ m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))).filter
      (fun m => m / p ^ 2 = d)
    by_cases hp_fac : p ∈ (harmA d).primeFactors
    · simp only [hp_fac, ↓reduceIte]
      set cval : ZMod p :=
        -(((harmA d) / p : ℕ) : ZMod p) *
          ((((Finset.Icc 1 d).lcm fun x => x : ℕ) : ZMod p))⁻¹
      set Z1 := (Finset.range p).filter (fun d1 : ℕ => (∑ k ∈ Finset.Icc 1 d1, (k : ZMod p)⁻¹) = cval)
      set T := Z1 ×ˢ (Finset.univ : Finset Bool)
      let f : ℕ → ℕ × Bool := fun m => ((m % p ^ 2) / p, decide (m % p = 0))
      have hcard_le : F.card ≤ T.card := by
        apply Finset.card_le_card_of_injOn f
        · intro m hm
          have hm1 := Finset.mem_filter.mp hm
          have hm_div : m / p ^ 2 = d := hm1.2
          have hm2 := Finset.mem_filter.mp hm1.1
          have hm_Ico := Finset.mem_Ico.mp hm2.1
          have hm_dvd := hm2.2.1
          have hm_p2 := hm2.2.2.1
          have hlog2 : Nat.log p m = 2 :=
            (c38_stageF_log_eq_two_and_quot_lt hq_lo hp_Ico.1 hm_p2 hm_Ico.2).1
          have hd1_lt : (m % p ^ 2) / p < p := by
            rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
            have hp2_eq : p ^ 2 = p * p := by ring
            rw [← hp2_eq]
            exact Nat.mod_lt m (by positivity)
          have hstage := c31_stageE_two_digit_implies_dvd_and_shifted_level hp_pr hp3 hm_p2 hm_dvd
          simp only [hlog2, Nat.reduceSub, Nat.pow_one, hm_div] at hstage
          simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_univ, and_true, f, Z1,
            Finset.mem_filter, Finset.mem_range]
          exact ⟨hd1_lt, hstage.2⟩
        · intro m1 hm1 m2 hm2 hf
          have h1 := Finset.mem_filter.mp hm1
          have h2 := Finset.mem_filter.mp hm2
          have hm1_f := Finset.mem_filter.mp h1.1
          have hm2_f := Finset.mem_filter.mp h2.1
          have hlog1 : Nat.log p m1 = 2 :=
            (c38_stageF_log_eq_two_and_quot_lt hq_lo hp_Ico.1 hm1_f.2.2.1 (Finset.mem_Ico.mp hm1_f.1).2).1
          have hlog2 : Nat.log p m2 = 2 :=
            (c38_stageF_log_eq_two_and_quot_lt hq_lo hp_Ico.1 hm2_f.2.2.1 (Finset.mem_Ico.mp hm2_f.1).2).1
          have hmod1 : m1 % p ^ (2 - 1) = 0 ∨ m1 % p ^ (2 - 1) = p ^ (2 - 1) - 1 := by
            simpa [hlog1] using hm1_f.2.2.2
          have hmod2 : m2 % p ^ (2 - 1) = 0 ∨ m2 % p ^ (2 - 1) = p ^ (2 - 1) - 1 := by
            simpa [hlog2] using hm2_f.2.2.2
          have hd1_eq : (m1 % p ^ 2) / p = (m2 % p ^ 2) / p := congrArg Prod.fst hf
          have hb_eq : decide (m1 % p = 0) = decide (m2 % p = 0) := congrArg Prod.snd hf
          have hrec1 := c38_stageF_eq_reconstruct (p := p) (e := 2) (by omega) hmod1
          have hrec2 := c38_stageF_eq_reconstruct (p := p) (e := 2) (by omega) hmod2
          simp only [Nat.reduceSub, Nat.pow_one] at hrec1 hrec2
          rw [hrec1, hrec2, h1.2, h2.2, hd1_eq, hb_eq]
      have hZ1_le : Z1.card ≤ 16 * 2 ^ (2 * q / 3) :=
        c32_card_shifted_harm_level_set_dyadic_le hp_pr hp_Ico.2 cval
      calc
        F.card ≤ T.card := hcard_le
        _ = Z1.card * 2 := by simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_bool]
        _ ≤ (16 * 2 ^ (2 * q / 3)) * 2 := Nat.mul_le_mul_right 2 hZ1_le
        _ = 32 * 2 ^ (2 * q / 3) := by ring
    · simp only [hp_fac, ↓reduceIte]
      have hF_empty : F = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        have hm1 := Finset.mem_filter.mp hm
        have hm2 := Finset.mem_filter.mp hm1.1
        have hm_Ico := Finset.mem_Ico.mp hm2.1
        have hlog2 : Nat.log p m = 2 :=
          (c38_stageF_log_eq_two_and_quot_lt hq_lo hp_Ico.1 hm2.2.2.1 hm_Ico.2).1
        have hstage := c31_stageE_two_digit_implies_dvd_and_shifted_level hp_pr hp3 hm2.2.2.1 hm2.2.1
        simp only [hlog2, hm1.2] at hstage
        have hA_pos : 0 < harmA d := by
          have h1_mem : 1 ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨le_rfl, hd_Ico.1⟩
          have hL_pos : 0 < (Finset.Icc 1 d).lcm (fun x => x) := by
            apply Nat.pos_of_ne_zero
            intro h0
            have hmem0 : ∃ x ∈ Finset.Icc 1 d, x = 0 := Finset.lcm_eq_zero_iff.mp h0
            rcases hmem0 with ⟨x, hx, hx0⟩
            rw [Finset.mem_Icc] at hx
            omega
          have hterm : ((Finset.Icc 1 d).lcm fun x => x) / 1 ≤ harmA d :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1_mem
          omega
        exact hp_fac (Nat.mem_primeFactors.mpr ⟨hp_pr, hstage.1, by omega⟩)
      simp only [hF_empty, Finset.card_empty, le_refl]
  have hpart : ∀ p ∈ Pq,
      ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
        p ^ 2 ∣ harmA m ∧ p ^ 2 ≤ m ∧
        (m % p ^ (Nat.log p m - 1) = 0 ∨ m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))).card
      = ∑ d ∈ Finset.Ico 1 L,
          (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
              p ^ 2 ∣ harmA m ∧ p ^ 2 ≤ m ∧
              (m % p ^ (Nat.log p m - 1) = 0 ∨ m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))).filter
            (fun m => m / p ^ 2 = d)).card := by
    intro p hp_mem
    have hp_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp_mem).1
    have hp_pr := (Finset.mem_filter.mp hp_mem).2.1
    apply Finset.card_eq_sum_card_fiberwise
    intro m hm
    have hm_f := Finset.mem_filter.mp hm
    have hm_Ico := Finset.mem_Ico.mp hm_f.1
    have hquot_lt := (c38_stageF_log_eq_two_and_quot_lt hq_lo hp_Ico.1 hm_f.2.2.1 hm_Ico.2).2.1
    have hquot_ge : 1 ≤ m / p ^ 2 := by
      rw [Nat.le_div_iff_mul_le (by have := hp_pr.two_le; positivity)]
      simpa using hm_f.2.2.1
    exact Finset.mem_Ico.mpr ⟨hquot_ge, hquot_lt⟩
  calc
    ∑ p ∈ Pq, ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
        p ^ 2 ∣ harmA m ∧ p ^ 2 ≤ m ∧
        (m % p ^ (Nat.log p m - 1) = 0 ∨ m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))).card
      = ∑ p ∈ Pq, ∑ d ∈ Finset.Ico 1 L,
          (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
              p ^ 2 ∣ harmA m ∧ p ^ 2 ≤ m ∧
              (m % p ^ (Nat.log p m - 1) = 0 ∨ m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))).filter
            (fun m => m / p ^ 2 = d)).card := Finset.sum_congr rfl hpart
    _ ≤ ∑ p ∈ Pq, ∑ d ∈ Finset.Ico 1 L,
          (if p ∈ (harmA d).primeFactors then 32 * 2 ^ (2 * q / 3) else 0) :=
        Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun d hd => hfiber_le p hp d hd))
    _ = ∑ d ∈ Finset.Ico 1 L, ∑ p ∈ Pq,
          (if p ∈ (harmA d).primeFactors then 32 * 2 ^ (2 * q / 3) else 0) := Finset.sum_comm
    _ ≤ ∑ _d ∈ Finset.Ico 1 L, ((5 * L) * (32 * 2 ^ (2 * q / 3))) := by
        apply Finset.sum_le_sum
        intro d hd
        have hd_lt : d < L := (Finset.mem_Ico.mp hd).2
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        apply Nat.mul_le_mul_right
        have hsub : Pq.filter (fun p => p ∈ (harmA d).primeFactors) ⊆ (harmA d).primeFactors := by
          intro p hp
          exact (Finset.mem_filter.mp hp).2
        calc
          (Pq.filter (fun p => p ∈ (harmA d).primeFactors)).card
              ≤ (harmA d).primeFactors.card := Finset.card_le_card hsub
          _ ≤ 5 * d := c31_card_primeFactors_harmA_le d
          _ ≤ 5 * L := Nat.mul_le_mul_left 5 (le_of_lt hd_lt)
    _ = (Finset.Ico 1 L).card * ((5 * L) * (32 * 2 ^ (2 * q / 3))) := by
        simp only [Finset.sum_const, smul_eq_mul]
    _ ≤ L * ((5 * L) * (32 * 2 ^ (2 * q / 3))) := by
        apply Nat.mul_le_mul_right
        rw [Nat.card_Ico]
        exact Nat.sub_le L 1
    _ = 160 * 2 ^ (2 * (j + 1 - 2 * q) + 2 * q / 3) := by
        simp only [L]
        rw [Nat.pow_add, Nat.mul_comm 2 (j + 1 - 2 * q), Nat.pow_mul]
        ring

private lemma c38_stageF_range1_shell_le {j q : ℕ} (_hq1 : 1 ≤ q) (_hq2 : 2 * q ≤ j) :
    ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p),
      ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
        p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 m, ((Finset.Icc 1 m).lcm fun x => x) / i) ∧
        p ^ 2 ≤ m ∧
        (m % p ^ (Nat.log p m - 1) = 0 ∨ m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))).card
      ≤ 1024 * 2 ^ (7 * q / 3) := by
  set Pq := (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p)
  have hper_p : ∀ p ∈ Pq,
      ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
        p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 m, ((Finset.Icc 1 m).lcm fun x => x) / i) ∧
        p ^ 2 ≤ m ∧
        (m % p ^ (Nat.log p m - 1) = 0 ∨ m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))).card
      ≤ 1024 * 2 ^ (2 * (2 * q / 3)) := by
    intro p hp_mem
    have hp_Ico := (Finset.mem_filter.mp hp_mem).1
    have hp_pr := (Finset.mem_filter.mp hp_mem).2.1
    have hp3 := (Finset.mem_filter.mp hp_mem).2.2
    have hp_lt : p < 2 ^ (q + 1) := (Finset.mem_Ico.mp hp_Ico).2
    set S := (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
      p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 m, ((Finset.Icc 1 m).lcm fun x => x) / i) ∧
      p ^ 2 ≤ m ∧
      (m % p ^ (Nat.log p m - 1) = 0 ∨ m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))
    set E := Finset.Icc (Nat.log p (2 ^ j)) (Nat.log p (2 ^ j) + 1)
    set Z0 := (Finset.range p).filter (fun d : ℕ => (∑ k ∈ Finset.Icc 1 d, (k : ZMod p)⁻¹) = 0)
    set cval : ℕ → ZMod p := fun d =>
      -(((∑ i ∈ Finset.Icc 1 d, ((Finset.Icc 1 d).lcm fun x => x) / i) / p : ℕ) : ZMod p) *
        ((((Finset.Icc 1 d).lcm fun x => x : ℕ) : ZMod p))⁻¹
    set Z1 : ℕ → Finset ℕ := fun d =>
      (Finset.range p).filter (fun d1 : ℕ => (∑ k ∈ Finset.Icc 1 d1, (k : ZMod p)⁻¹) = cval d)
    set T := E ×ˢ (Z0.sigma Z1) ×ˢ (Finset.univ : Finset Bool)
    let f : ℕ → ℕ × (Σ _ : ℕ, ℕ) × Bool := fun m =>
      (Nat.log p m,
       ⟨m / p ^ Nat.log p m, (m % p ^ Nat.log p m) / p ^ (Nat.log p m - 1)⟩,
       decide (m % p ^ (Nat.log p m - 1) = 0))
    have hcard_le : S.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn f
      · intro m hm
        have hm_f := Finset.mem_filter.mp hm
        have hm_Ico := Finset.mem_Ico.mp hm_f.1
        have hm_dvd := hm_f.2.1
        have hm_p2 := hm_f.2.2.1
        have hE : Nat.log p m ∈ E := c38_stageF_log_mem_Icc hp3 hm_Ico.1 hm_Ico.2
        have he2 : 2 ≤ Nat.log p m := Nat.le_log_of_pow_le (by omega : 1 < p) hm_p2
        have hm_lt_pow : m < p ^ (Nat.log p m + 1) :=
          Nat.lt_pow_succ_log_self (by omega : 1 < p) m
        have hde_lt : m / p ^ Nat.log p m < p := by
          rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < p ^ Nat.log p m)]
          simpa [Nat.pow_succ, Nat.mul_comm] using hm_lt_pow
        have hd1_lt : (m % p ^ Nat.log p m) / p ^ (Nat.log p m - 1) < p := by
          rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < p ^ (Nat.log p m - 1))]
          have hpe : p ^ Nat.log p m = p * p ^ (Nat.log p m - 1) := by
            have : Nat.log p m = (Nat.log p m - 1) + 1 := by omega
            conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
          rw [← hpe]
          exact Nat.mod_lt m (by positivity)
        have hstage := c31_stageE_two_digit_implies_dvd_and_shifted_level hp_pr hp3 hm_p2 hm_dvd
        have hde_mem : m / p ^ Nat.log p m ∈ Z0 := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨hde_lt, c38_zmod_harm_eq_zero_of_dvd hp_pr hde_lt hstage.1⟩
        have hd1_mem : (m % p ^ Nat.log p m) / p ^ (Nat.log p m - 1) ∈ Z1 (m / p ^ Nat.log p m) := by
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨hd1_lt, hstage.2⟩
        simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_sigma, Finset.mem_univ, and_true, f]
        exact ⟨hE, hde_mem, hd1_mem⟩
      · intro m1 hm1 m2 hm2 hf
        have hm1_f := Finset.mem_filter.mp hm1
        have hm2_f := Finset.mem_filter.mp hm2
        have he1 : 1 ≤ Nat.log p m1 := le_trans (by omega : 1 ≤ 2)
          (Nat.le_log_of_pow_le (by omega : 1 < p) hm1_f.2.2.1)
        have he2 : 1 ≤ Nat.log p m2 := le_trans (by omega : 1 ≤ 2)
          (Nat.le_log_of_pow_le (by omega : 1 < p) hm2_f.2.2.1)
        have hlog_eq : Nat.log p m1 = Nat.log p m2 := congrArg Prod.fst hf
        have hpair_eq : (⟨m1 / p ^ Nat.log p m1, (m1 % p ^ Nat.log p m1) / p ^ (Nat.log p m1 - 1)⟩ : Σ _ : ℕ, ℕ) =
            ⟨m2 / p ^ Nat.log p m2, (m2 % p ^ Nat.log p m2) / p ^ (Nat.log p m2 - 1)⟩ :=
          congrArg (fun x => x.2.1) hf
        have hde_eq : m1 / p ^ Nat.log p m1 = m2 / p ^ Nat.log p m2 := congrArg Sigma.fst hpair_eq
        have hd1_eq : (m1 % p ^ Nat.log p m1) / p ^ (Nat.log p m1 - 1) =
            (m2 % p ^ Nat.log p m2) / p ^ (Nat.log p m2 - 1) := congrArg Sigma.snd hpair_eq
        have hb_eq : decide (m1 % p ^ (Nat.log p m1 - 1) = 0) =
            decide (m2 % p ^ (Nat.log p m2 - 1) = 0) := congrArg (fun x => x.2.2) hf
        have hrec1 := c38_stageF_eq_reconstruct he1 hm1_f.2.2.2
        have hrec2 := c38_stageF_eq_reconstruct he2 hm2_f.2.2.2
        rw [hrec1, hrec2, hde_eq, hd1_eq, hb_eq, hlog_eq]
    have hZ0_le : Z0.card ≤ 16 * 2 ^ (2 * q / 3) :=
      c32_card_shifted_harm_level_set_dyadic_le hp_pr hp_lt 0
    have hZ1_le : ∀ d, (Z1 d).card ≤ 16 * 2 ^ (2 * q / 3) := fun d =>
      c32_card_shifted_harm_level_set_dyadic_le hp_pr hp_lt (cval d)
    have hsig_le : (Z0.sigma Z1).card ≤ (16 * 2 ^ (2 * q / 3)) * (16 * 2 ^ (2 * q / 3)) := by
      rw [Finset.card_sigma]
      calc
        ∑ d ∈ Z0, (Z1 d).card ≤ ∑ _d ∈ Z0, (16 * 2 ^ (2 * q / 3)) :=
          Finset.sum_le_sum (fun d _ => hZ1_le d)
        _ = Z0.card * (16 * 2 ^ (2 * q / 3)) := by simp only [Finset.sum_const, smul_eq_mul]
        _ ≤ (16 * 2 ^ (2 * q / 3)) * (16 * 2 ^ (2 * q / 3)) := Nat.mul_le_mul_right _ hZ0_le
    have hE_card : E.card = 2 := by
      simp only [E, Nat.card_Icc]
      omega
    have hT_le : T.card ≤ 1024 * 2 ^ (2 * (2 * q / 3)) := by
      simp only [T, Finset.card_product, hE_card, Finset.card_univ, Fintype.card_bool]
      have hmul : (Z0.sigma Z1).card * 2 ≤
          ((16 * 2 ^ (2 * q / 3)) * (16 * 2 ^ (2 * q / 3))) * 2 :=
        Nat.mul_le_mul_right 2 hsig_le
      have hpow : 2 ^ (2 * (2 * q / 3)) = 2 ^ (2 * q / 3) * 2 ^ (2 * q / 3) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      rw [hpow]
      nlinarith
    exact le_trans hcard_le hT_le
  calc
    ∑ p ∈ Pq, ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
        p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 m, ((Finset.Icc 1 m).lcm fun x => x) / i) ∧
        p ^ 2 ≤ m ∧
        (m % p ^ (Nat.log p m - 1) = 0 ∨ m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))).card
      ≤ ∑ _p ∈ Pq, (1024 * 2 ^ (2 * (2 * q / 3))) := Finset.sum_le_sum hper_p
    _ = Pq.card * (1024 * 2 ^ (2 * (2 * q / 3))) := by simp only [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ q * (1024 * 2 ^ (2 * (2 * q / 3))) :=
      Nat.mul_le_mul_right _ (c38_card_primes_dyadic_le q)
    _ = 1024 * 2 ^ (q + 2 * (2 * q / 3)) := by
      rw [Nat.pow_add]
      ring
    _ ≤ 1024 * 2 ^ (7 * q / 3) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

private lemma c39_sum_two_pow_div_three_le (A m : ℕ) :
    ∑ q ∈ Finset.range m, 2 ^ ((A + q) / 3) ≤ 6 * 2 ^ ((A + m) / 3) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 3
    · have hle : ∑ q ∈ Finset.range m, 2 ^ ((A + q) / 3) ≤
          ∑ _q ∈ Finset.range m, 2 ^ ((A + m) / 3) := by
        refine Finset.sum_le_sum ?_
        intro q hq
        rw [Finset.mem_range] at hq
        exact Nat.pow_le_pow_right (by omega) (by omega)
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
      have hmul : m * 2 ^ ((A + m) / 3) ≤ 6 * 2 ^ ((A + m) / 3) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      rw [Finset.sum_range_add]
      have hih := ih k (by omega)
      have htail : ∑ q ∈ Finset.range 3, 2 ^ ((A + (k + q)) / 3) ≤
          3 * 2 ^ ((A + (k + 3)) / 3) := by
        have h1 : ∑ q ∈ Finset.range 3, 2 ^ ((A + (k + q)) / 3) ≤
            ∑ _q ∈ Finset.range 3, 2 ^ ((A + (k + 3)) / 3) := by
          refine Finset.sum_le_sum ?_
          intro q hq
          rw [Finset.mem_range] at hq
          exact Nat.pow_le_pow_right (by omega) (by omega)
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
        exact h1
      have hpow : 2 ^ ((A + (k + 3)) / 3) = 2 * 2 ^ ((A + k) / 3) := by
        rw [show (A + (k + 3)) / 3 = (A + k) / 3 + 1 by omega, pow_succ']
      omega

private lemma c39_sum_two_pow_sub_le (m E : ℕ) (hm : m ≤ E) :
    ∑ k ∈ Finset.range (m + 1), 2 ^ (E - k) ≤ 2 * 2 ^ E := by
  induction m generalizing E with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.sub_zero]
    omega
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hE1 : m ≤ E - 1 := by omega
    have hih := ih (E - 1) hE1
    have heq : ∑ k ∈ Finset.range (m + 1), 2 ^ (E - (k + 1)) =
        ∑ k ∈ Finset.range (m + 1), 2 ^ (E - 1 - k) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      congr 1
      omega
    rw [heq]
    have hpow : 2 * 2 ^ (E - 1) = 2 ^ E := by
      conv_rhs => rw [show E = (E - 1) + 1 by omega, pow_succ']
    simp only [Nat.sub_zero]
    omega

private lemma c39_sum_two_pow_twenty_six_thirty_thirds_le (m : ℕ) :
    ∑ j ∈ Finset.range m, 2 ^ (26 * j / 33) ≤ 4 * 2 ^ (26 * m / 33) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 2
    · have hle : ∑ j ∈ Finset.range m, 2 ^ (26 * j / 33) ≤
          ∑ _j ∈ Finset.range m, 2 ^ (26 * m / 33) := by
        refine Finset.sum_le_sum ?_
        intro j hj
        rw [Finset.mem_range] at hj
        exact Nat.pow_le_pow_right (by omega) (by omega)
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
      have hmul : m * 2 ^ (26 * m / 33) ≤ 4 * 2 ^ (26 * m / 33) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      rw [Finset.sum_range_add]
      have hih := ih k (by omega)
      have htail : ∑ j ∈ Finset.range 2, 2 ^ (26 * (k + j) / 33) ≤
          2 * 2 ^ (26 * (k + 2) / 33) := by
        have h1 : ∑ j ∈ Finset.range 2, 2 ^ (26 * (k + j) / 33) ≤
            ∑ _j ∈ Finset.range 2, 2 ^ (26 * (k + 2) / 33) := by
          refine Finset.sum_le_sum ?_
          intro j hj
          rw [Finset.mem_range] at hj
          exact Nat.pow_le_pow_right (by omega) (by omega)
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
        exact h1
      have hpow : 2 * 2 ^ (26 * k / 33) ≤ 2 ^ (26 * (k + 2) / 33) := by
        calc 2 * 2 ^ (26 * k / 33) = 2 ^ (26 * k / 33 + 1) := by rw [pow_succ']
          _ ≤ 2 ^ (26 * (k + 2) / 33) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

private lemma c39_card_sq_support_le (n : ℕ) :
    (((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter
        (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 n).lcm fun x => x))).card ≤ n := by
  have hsub : (((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter
        (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 n).lcm fun x => x))) ⊆ Finset.Icc 1 n := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq] at hp
    have hprime : p.Prime := hp.1.1
    have hdvdL : p ^ 1 ∣ (Finset.Icc 1 n).lcm (fun x => x) := by
      rw [pow_one]
      exact dvd_trans hp.1.2.1 (Nat.gcd_dvd_right _ _)
    have hple : p ^ 1 ≤ n := (c2_prime_pow_dvd_harmL_iff hprime (by omega)).mp hdvdL
    rw [pow_one] at hple
    rw [Finset.mem_Icc]
    exact ⟨hprime.one_le, hple⟩
  calc _ ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
    _ = n := by simp only [Nat.card_Icc, Nat.add_sub_cancel]

private theorem c39_dyadic_sq_variation_twenty_six_thirty_thirds_le {j : ℕ} (hj : 66 ≤ j) :
    ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      (symmDiff
        (((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter
            (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
              ((Finset.Icc 1 n).lcm fun x => x)))
        (((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 (n + 1)).lcm fun x => x)).primeFactors.filter
            (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
              ((Finset.Icc 1 (n + 1)).lcm fun x => x)))).card
      ≤ 65536 * 2 ^ (26 * j / 33) := by
  have hbase := c37_stageF_dyadic_symmDiff_le_bad_pairs (j := j) (by omega)
  let f : ℕ → ℕ := fun q =>
    ∑ p ∈ (Finset.Ico (2 ^ q) (2 ^ (q + 1))).filter (fun p => p.Prime ∧ 3 ≤ p),
      ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m =>
        p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 m, ((Finset.Icc 1 m).lcm fun x => x) / i) ∧
        p ^ 2 ≤ m ∧
        (m % p ^ (Nat.log p m - 1) = 0 ∨
          m % p ^ (Nat.log p m - 1) = p ^ (Nat.log p m - 1) - 1))).card
  let q0 : ℕ := (j + 1) / 3 + 1
  let q1 : ℕ := 4 * j / 11
  let U : ℕ := j / 2
  have hord1 : 1 ≤ q0 := by omega
  have hord2 : q0 ≤ q1 := by omega
  have hord3 : q1 ≤ U + 1 := by omega
  have hsplit : ∑ q ∈ Finset.Icc 1 U, f q =
      (∑ q ∈ Finset.Ico 1 q0, f q) +
      (∑ q ∈ Finset.Ico q0 q1, f q) +
      (∑ q ∈ Finset.Ico q1 (U + 1), f q) := by
    rw [show Finset.Icc 1 U = Finset.Ico 1 (U + 1) from rfl]
    rw [Finset.sum_Ico_consecutive f hord1 hord2]
    rw [Finset.sum_Ico_consecutive f (le_trans hord1 hord2) hord3]
  have hr1 : ∑ q ∈ Finset.Ico 1 q0, f q ≤ 8192 * 2 ^ (26 * j / 33) := by
    have h1 : ∑ q ∈ Finset.Ico 1 q0, f q ≤
        ∑ q ∈ Finset.Ico 1 q0, (1024 * 2 ^ (7 * q / 3)) := by
      refine Finset.sum_le_sum ?_
      intro q hq
      rw [Finset.mem_Ico] at hq
      exact c38_stageF_range1_shell_le (by omega) (by omega)
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ q ∈ Finset.Ico 1 q0, 2 ^ (7 * q / 3) ≤
        ∑ q ∈ Finset.range q0, 2 ^ (7 * q / 3) := by
      refine Finset.sum_le_sum_of_subset ?_
      intro q hq
      rw [Finset.mem_Ico] at hq
      rw [Finset.mem_range]
      exact hq.2
    have h3 := c37_sum_two_pow_seven_thirds_le q0
    have h4 : 2 ^ (7 * q0 / 3) ≤ 8 * 2 ^ (26 * j / 33) := by
      calc 2 ^ (7 * q0 / 3) ≤ 2 ^ (26 * j / 33 + 3) :=
            Nat.pow_le_pow_right (by omega) (by omega)
        _ = 8 * 2 ^ (26 * j / 33) := by rw [pow_add]; ring
    calc ∑ q ∈ Finset.Ico 1 q0, f q
        ≤ 1024 * ∑ q ∈ Finset.Ico 1 q0, 2 ^ (7 * q / 3) := h1
      _ ≤ 1024 * ∑ q ∈ Finset.range q0, 2 ^ (7 * q / 3) := Nat.mul_le_mul_left 1024 h2
      _ ≤ 1024 * 2 ^ (7 * q0 / 3) := Nat.mul_le_mul_left 1024 h3
      _ ≤ 1024 * (8 * 2 ^ (26 * j / 33)) := Nat.mul_le_mul_left 1024 h4
      _ = 8192 * 2 ^ (26 * j / 33) := by ring
  have hr2a : ∑ q ∈ Finset.Ico q0 q1, f q ≤ 3072 * 2 ^ (26 * j / 33) := by
    have h1 : ∑ q ∈ Finset.Ico q0 q1, f q ≤
        ∑ q ∈ Finset.Ico q0 q1, (256 * 2 ^ (((2 * j + 2) + q) / 3)) := by
      refine Finset.sum_le_sum ?_
      intro q hq
      rw [Finset.mem_Ico] at hq
      have hsh := c38_stageF_range2a_shell_le (j := j) (q := q) (by omega) (by omega)
      have heq : (2 * j + q + 2) / 3 = ((2 * j + 2) + q) / 3 := by omega
      rw [heq] at hsh
      exact hsh
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ q ∈ Finset.Ico q0 q1, 2 ^ (((2 * j + 2) + q) / 3) ≤
        ∑ q ∈ Finset.range q1, 2 ^ (((2 * j + 2) + q) / 3) := by
      refine Finset.sum_le_sum_of_subset ?_
      intro q hq
      rw [Finset.mem_Ico] at hq
      rw [Finset.mem_range]
      exact hq.2
    have h3 := c39_sum_two_pow_div_three_le (2 * j + 2) q1
    have h4 : 2 ^ (((2 * j + 2) + q1) / 3) ≤ 2 * 2 ^ (26 * j / 33) := by
      calc 2 ^ (((2 * j + 2) + q1) / 3) ≤ 2 ^ (26 * j / 33 + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
        _ = 2 * 2 ^ (26 * j / 33) := by rw [pow_add]; ring
    calc ∑ q ∈ Finset.Ico q0 q1, f q
        ≤ 256 * ∑ q ∈ Finset.Ico q0 q1, 2 ^ (((2 * j + 2) + q) / 3) := h1
      _ ≤ 256 * ∑ q ∈ Finset.range q1, 2 ^ (((2 * j + 2) + q) / 3) := Nat.mul_le_mul_left 256 h2
      _ ≤ 256 * (6 * 2 ^ (((2 * j + 2) + q1) / 3)) := Nat.mul_le_mul_left 256 h3
      _ ≤ 256 * (6 * (2 * 2 ^ (26 * j / 33))) :=
          Nat.mul_le_mul_left 256 (Nat.mul_le_mul_left 6 h4)
      _ = 3072 * 2 ^ (26 * j / 33) := by ring
  have hr2b : ∑ q ∈ Finset.Ico q1 (U + 1), f q ≤ 20480 * 2 ^ (26 * j / 33) := by
    let E : ℕ := 2 * (j + 1 - 2 * q1) + 2 * q1 / 3
    have h1 : ∑ q ∈ Finset.Ico q1 (U + 1), f q ≤
        ∑ q ∈ Finset.Ico q1 (U + 1), (160 * 2 ^ (2 * (j + 1 - 2 * q) + 2 * q / 3)) := by
      refine Finset.sum_le_sum ?_
      intro q hq
      rw [Finset.mem_Ico] at hq
      exact c38_stageF_range2b_shell_le (j := j) (q := q) (by omega) (by omega)
    rw [← Finset.mul_sum] at h1
    have hreindex : ∑ q ∈ Finset.Ico q1 (U + 1), 2 ^ (2 * (j + 1 - 2 * q) + 2 * q / 3) =
        ∑ k ∈ Finset.range (U - q1 + 1),
          2 ^ (2 * (j + 1 - 2 * (q1 + k)) + 2 * (q1 + k) / 3) := by
      rw [show U + 1 = q1 + (U - q1 + 1) by omega]
      rw [Finset.sum_Ico_eq_sum_range]
      have heq : q1 + (U - q1 + 1) - q1 = U - q1 + 1 := by omega
      rw [heq]
    have h2 : ∑ k ∈ Finset.range (U - q1 + 1),
        2 ^ (2 * (j + 1 - 2 * (q1 + k)) + 2 * (q1 + k) / 3) ≤
        ∑ k ∈ Finset.range (U - q1 + 1), 2 ^ (E - k) := by
      refine Finset.sum_le_sum ?_
      intro k hk
      rw [Finset.mem_range] at hk
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : ∑ k ∈ Finset.range (U - q1 + 1), 2 ^ (E - k) ≤ 2 * 2 ^ E :=
      c39_sum_two_pow_sub_le (U - q1) E (by omega)
    have h4 : 2 ^ E ≤ 64 * 2 ^ (26 * j / 33) := by
      calc 2 ^ E ≤ 2 ^ (26 * j / 33 + 6) :=
            Nat.pow_le_pow_right (by omega) (by omega)
        _ = 64 * 2 ^ (26 * j / 33) := by rw [pow_add]; ring
    calc ∑ q ∈ Finset.Ico q1 (U + 1), f q
        ≤ 160 * ∑ q ∈ Finset.Ico q1 (U + 1), 2 ^ (2 * (j + 1 - 2 * q) + 2 * q / 3) := h1
      _ = 160 * ∑ k ∈ Finset.range (U - q1 + 1),
            2 ^ (2 * (j + 1 - 2 * (q1 + k)) + 2 * (q1 + k) / 3) := by rw [hreindex]
      _ ≤ 160 * ∑ k ∈ Finset.range (U - q1 + 1), 2 ^ (E - k) := Nat.mul_le_mul_left 160 h2
      _ ≤ 160 * (2 * 2 ^ E) := Nat.mul_le_mul_left 160 h3
      _ ≤ 160 * (2 * (64 * 2 ^ (26 * j / 33))) :=
          Nat.mul_le_mul_left 160 (Nat.mul_le_mul_left 2 h4)
      _ = 20480 * 2 ^ (26 * j / 33) := by ring
  change _ ≤ _
  have htot : ∑ q ∈ Finset.Icc 1 U, f q ≤ 31744 * 2 ^ (26 * j / 33) := by
    rw [hsplit]
    omega
  calc _ ≤ 2 * ∑ q ∈ Finset.Icc 1 U, f q := hbase
    _ ≤ 2 * (31744 * 2 ^ (26 * j / 33)) := Nat.mul_le_mul_left 2 htot
    _ ≤ 65536 * 2 ^ (26 * j / 33) := by omega

private theorem c39_sq_support_total_variation_le (X : ℕ) :
    (∑ n ∈ Finset.Ico 1 X,
      (symmDiff
        (((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter
            (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
              ((Finset.Icc 1 n).lcm fun x => x)))
        (((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 (n + 1)).lcm fun x => x)).primeFactors.filter
            (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
              ((Finset.Icc 1 (n + 1)).lcm fun x => x)))).card) ^ 33
      ≤ (2 ^ 82) ^ 33 * X ^ 26 := by
  let S2 : ℕ → Finset ℕ := fun n =>
    ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter
        (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 n).lcm fun x => x))
  let d : ℕ → ℕ := fun n => (symmDiff (S2 n) (S2 (n + 1))).card
  change (∑ n ∈ Finset.Ico 1 X, d n) ^ 33 ≤ (2 ^ 82) ^ 33 * X ^ 26
  have hd_le : ∀ n, d n ≤ 2 * n + 1 := by
    intro n
    have hsub : symmDiff (S2 n) (S2 (n + 1)) ⊆ S2 n ∪ S2 (n + 1) := by
      intro p hp
      rw [Finset.mem_symmDiff] at hp
      rw [Finset.mem_union]
      rcases hp with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    have hc1 : (S2 n).card ≤ n := c39_card_sq_support_le n
    have hc2 : (S2 (n + 1)).card ≤ n + 1 := c39_card_sq_support_le (n + 1)
    have hu : (S2 n ∪ S2 (n + 1)).card ≤ (S2 n).card + (S2 (n + 1)).card :=
      Finset.card_union_le _ _
    have hle : d n ≤ (S2 n ∪ S2 (n + 1)).card := Finset.card_le_card hsub
    omega
  have htriv : ∀ B : ℕ, ∑ n ∈ Finset.Ico 1 B, d n ≤ 2 * B ^ 2 := by
    intro B
    have h1 : ∑ n ∈ Finset.Ico 1 B, d n ≤ ∑ _n ∈ Finset.Ico 1 B, (2 * B) := by
      refine Finset.sum_le_sum ?_
      intro n hn
      rw [Finset.mem_Ico] at hn
      have hdn := hd_le n
      omega
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at h1
    have h2 : (B - 1) * (2 * B) ≤ B * (2 * B) := Nat.mul_le_mul_right _ (by omega)
    calc ∑ n ∈ Finset.Ico 1 B, d n ≤ (B - 1) * (2 * B) := h1
      _ ≤ B * (2 * B) := h2
      _ = 2 * B ^ 2 := by ring
  by_cases hX : X < 2 ^ 66
  · have hsum : ∑ n ∈ Finset.Ico 1 X, d n ≤ 2 * X ^ 2 := htriv X
    have hC : 2 ^ 33 * (2 ^ 66) ^ 40 ≤ (2 ^ 82) ^ 33 := by
      have h66 : (2 : ℕ) ^ 66 = (2 ^ 2) ^ 33 := by rw [← pow_mul]
      have h80 : ((2 : ℕ) ^ 2) ^ 40 = 2 ^ 80 := by rw [← pow_mul]
      have h81 : 2 * (2 : ℕ) ^ 80 ≤ 2 ^ 82 := by
        calc 2 * (2 : ℕ) ^ 80 = 2 ^ 1 * 2 ^ 80 := by simp
          _ = 2 ^ 81 := by rw [← pow_add]
          _ ≤ 2 ^ 82 := Nat.pow_le_pow_right (by omega) (by omega)
      calc 2 ^ 33 * (2 ^ 66) ^ 40
          = 2 ^ 33 * ((2 ^ 2) ^ 33) ^ 40 := by rw [h66]
        _ = 2 ^ 33 * ((2 ^ 2) ^ 40) ^ 33 := by rw [pow_right_comm]
        _ = 2 ^ 33 * (2 ^ 80) ^ 33 := by rw [h80]
        _ = (2 * 2 ^ 80) ^ 33 := by rw [← mul_pow]
        _ ≤ (2 ^ 82) ^ 33 := Nat.pow_le_pow_left h81 33
    calc (∑ n ∈ Finset.Ico 1 X, d n) ^ 33
        ≤ (2 * X ^ 2) ^ 33 := Nat.pow_le_pow_left hsum 33
      _ = 2 ^ 33 * X ^ 40 * X ^ 26 := by ring
      _ ≤ 2 ^ 33 * (2 ^ 66) ^ 40 * X ^ 26 := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
          exact Nat.pow_le_pow_left (by omega) 40
      _ ≤ (2 ^ 82) ^ 33 * X ^ 26 := Nat.mul_le_mul_right _ hC
  · push Not at hX
    let J : ℕ := Nat.log 2 X
    have hJ66 : 66 ≤ J := by
      have h := Nat.log_mono_right (b := 2) hX
      rw [Nat.log_pow (by omega)] at h
      exact h
    have hX_pos : 0 < X := by
      have hpos : 0 < 2 ^ 66 := by positivity
      omega
    have h2J_le : 2 ^ J ≤ X := Nat.pow_log_le_self 2 (by omega)
    have hsplit : ∑ n ∈ Finset.Ico 1 X, d n =
        (∑ n ∈ Finset.Ico 1 (2 ^ 66), d n) + ∑ n ∈ Finset.Ico (2 ^ 66) X, d n := by
      rw [Finset.sum_Ico_consecutive d (Nat.one_le_pow 66 2 (by omega)) hX]
    have hhead : ∑ n ∈ Finset.Ico 1 (2 ^ 66), d n ≤ 2 ^ 81 * 2 ^ (26 * J / 33) := by
      have h1 : ∑ n ∈ Finset.Ico 1 (2 ^ 66), d n ≤ 2 * (2 ^ 66) ^ 2 := htriv (2 ^ 66)
      have h2 : 2 * (2 ^ 66) ^ 2 = 2 ^ 81 * 2 ^ 52 := by ring
      have h3 : 2 ^ 52 ≤ 2 ^ (26 * J / 33) := Nat.pow_le_pow_right (by omega) (by omega)
      calc ∑ n ∈ Finset.Ico 1 (2 ^ 66), d n ≤ 2 * (2 ^ 66) ^ 2 := h1
        _ = 2 ^ 81 * 2 ^ 52 := h2
        _ ≤ 2 ^ 81 * 2 ^ (26 * J / 33) := Nat.mul_le_mul_left _ h3
    have htail : ∑ n ∈ Finset.Ico (2 ^ 66) X, d n ≤ 2 ^ 19 * 2 ^ (26 * J / 33) := by
      have hsub : Finset.Ico (2 ^ 66) X ⊆
          (Finset.Ico 66 (J + 1)).biUnion (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        rw [Finset.mem_biUnion]
        refine ⟨Nat.log 2 n, ?_, ?_⟩
        · rw [Finset.mem_Ico]
          refine ⟨?_, ?_⟩
          · have h := Nat.log_mono_right (b := 2) hn.1
            rw [Nat.log_pow (by omega)] at h
            exact h
          · have h := Nat.log_mono_right (b := 2) (le_of_lt hn.2)
            omega
        · rw [Finset.mem_Ico]
          have hn_pos : 0 < n := by
            have hpos : 0 < 2 ^ 66 := by positivity
            omega
          exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by omega) n⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico 66 (J + 1)) : Set ℕ)
          (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro x hxa hxb
        rw [Finset.mem_Ico] at hxa hxb
        rcases lt_or_gt_of_ne hab with h | h
        · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      have h1 : ∑ n ∈ Finset.Ico (2 ^ 66) X, d n ≤
          ∑ j ∈ Finset.Ico 66 (J + 1), ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), d n := by
        rw [← Finset.sum_biUnion hdisj]
        exact Finset.sum_le_sum_of_subset hsub
      have h2 : ∑ j ∈ Finset.Ico 66 (J + 1), ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), d n ≤
          ∑ j ∈ Finset.Ico 66 (J + 1), (65536 * 2 ^ (26 * j / 33)) := by
        refine Finset.sum_le_sum ?_
        intro j hj
        rw [Finset.mem_Ico] at hj
        exact c39_dyadic_sq_variation_twenty_six_thirty_thirds_le hj.1
      rw [← Finset.mul_sum] at h2
      have h3 : ∑ j ∈ Finset.Ico 66 (J + 1), 2 ^ (26 * j / 33) ≤
          ∑ j ∈ Finset.range (J + 1), 2 ^ (26 * j / 33) := by
        refine Finset.sum_le_sum_of_subset ?_
        intro j hj
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_range]
        exact hj.2
      have h4 := c39_sum_two_pow_twenty_six_thirty_thirds_le (J + 1)
      have h5 : 2 ^ (26 * (J + 1) / 33) ≤ 2 * 2 ^ (26 * J / 33) := by
        calc 2 ^ (26 * (J + 1) / 33) ≤ 2 ^ (26 * J / 33 + 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
          _ = 2 * 2 ^ (26 * J / 33) := by rw [pow_succ']
      calc ∑ n ∈ Finset.Ico (2 ^ 66) X, d n
          ≤ 65536 * ∑ j ∈ Finset.Ico 66 (J + 1), 2 ^ (26 * j / 33) := le_trans h1 h2
        _ ≤ 65536 * ∑ j ∈ Finset.range (J + 1), 2 ^ (26 * j / 33) := Nat.mul_le_mul_left 65536 h3
        _ ≤ 65536 * (4 * 2 ^ (26 * (J + 1) / 33)) := Nat.mul_le_mul_left 65536 h4
        _ ≤ 65536 * (4 * (2 * 2 ^ (26 * J / 33))) :=
            Nat.mul_le_mul_left 65536 (Nat.mul_le_mul_left 4 h5)
        _ = 2 ^ 19 * 2 ^ (26 * J / 33) := by ring
    have hlin : ∑ n ∈ Finset.Ico 1 X, d n ≤ 2 ^ 82 * 2 ^ (26 * J / 33) := by
      have h19 : 2 ^ 19 ≤ 2 ^ 81 := Nat.pow_le_pow_right (by omega) (by omega)
      calc ∑ n ∈ Finset.Ico 1 X, d n
          = (∑ n ∈ Finset.Ico 1 (2 ^ 66), d n) + ∑ n ∈ Finset.Ico (2 ^ 66) X, d n := hsplit
        _ ≤ 2 ^ 81 * 2 ^ (26 * J / 33) + 2 ^ 19 * 2 ^ (26 * J / 33) := Nat.add_le_add hhead htail
        _ ≤ 2 ^ 81 * 2 ^ (26 * J / 33) + 2 ^ 81 * 2 ^ (26 * J / 33) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ h19) _
        _ = 2 ^ 82 * 2 ^ (26 * J / 33) := by ring
    calc (∑ n ∈ Finset.Ico 1 X, d n) ^ 33
        ≤ (2 ^ 82 * 2 ^ (26 * J / 33)) ^ 33 := Nat.pow_le_pow_left hlin 33
      _ = (2 ^ 82) ^ 33 * (2 ^ (26 * J / 33)) ^ 33 := mul_pow _ _ 33
      _ = (2 ^ 82) ^ 33 * 2 ^ (26 * J / 33 * 33) := by
          congr 1
          rw [← pow_mul]
      _ ≤ (2 ^ 82) ^ 33 * 2 ^ (26 * J) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ = (2 ^ 82) ^ 33 * (2 ^ J) ^ 26 := by
          congr 1
          rw [mul_comm 26 J, pow_mul]
      _ ≤ (2 ^ 82) ^ 33 * X ^ 26 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2J_le 26)

private lemma c40_exists_zero_block_with_small_sum {j m : ℕ} (hm_lo : 1 ≤ m) (hm_hi : m ≤ j)
    (V W : ℕ → ℕ) (C : ℕ)
    (hV : ∑ x ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), V x < 2 ^ (m - 1))
    (hW : ∑ x ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), W x < 2 ^ (m - 1) * (C * 2 ^ (j - m))) :
    ∃ b < 2 ^ m,
      (∀ x ∈ Finset.Ico (2 ^ j + b * 2 ^ (j - m)) (2 ^ j + (b + 1) * 2 ^ (j - m)), V x = 0) ∧
      ∑ x ∈ Finset.Ico (2 ^ j + b * 2 ^ (j - m)) (2 ^ j + (b + 1) * 2 ^ (j - m)), W x <
        C * 2 ^ (j - m) := by
  set l := j - m with hl_def
  have hml : m + l = j := by omega
  have hblocks : ∀ (f : ℕ → ℕ) (k : ℕ),
      ∑ b ∈ Finset.range k,
        ∑ x ∈ Finset.Ico (2 ^ j + b * 2 ^ l) (2 ^ j + (b + 1) * 2 ^ l), f x =
      ∑ x ∈ Finset.Ico (2 ^ j) (2 ^ j + k * 2 ^ l), f x := by
    intro f k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      exact Finset.sum_Ico_consecutive f (Nat.le_add_right _ _)
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ k)) _)
  have h2j : 2 ^ j + 2 ^ m * 2 ^ l = 2 ^ (j + 1) := by
    rw [← pow_add, hml, pow_succ, mul_two]
  let P : ℕ → Prop := fun b =>
    ∑ x ∈ Finset.Ico (2 ^ j + b * 2 ^ l) (2 ^ j + (b + 1) * 2 ^ l), V x = 0
  let good := (Finset.range (2 ^ m)).filter P
  let bad := (Finset.range (2 ^ m)).filter (fun b => ¬ P b)
  have hcard_split : good.card + bad.card = 2 ^ m := by
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_filter]
      intro b _ h1 h2
      exact h2 h1
    have hunion : good ∪ bad = Finset.range (2 ^ m) := by
      ext b
      simp only [good, bad, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hbad_lt : bad.card < 2 ^ (m - 1) := by
    have hle : bad.card ≤ ∑ x ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), V x := by
      calc bad.card
          = ∑ _b ∈ bad, 1 := by simp
        _ ≤ ∑ b ∈ bad, ∑ x ∈ Finset.Ico (2 ^ j + b * 2 ^ l) (2 ^ j + (b + 1) * 2 ^ l), V x := by
            apply Finset.sum_le_sum
            intro b hb
            have hne : ∑ x ∈ Finset.Ico (2 ^ j + b * 2 ^ l) (2 ^ j + (b + 1) * 2 ^ l), V x ≠ 0 :=
              (Finset.mem_filter.mp hb).2
            omega
        _ ≤ ∑ b ∈ Finset.range (2 ^ m),
              ∑ x ∈ Finset.Ico (2 ^ j + b * 2 ^ l) (2 ^ j + (b + 1) * 2 ^ l), V x :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ∑ x ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), V x := by
            rw [hblocks V (2 ^ m), h2j]
    exact lt_of_le_of_lt hle hV
  have hgood_ge : 2 ^ (m - 1) ≤ good.card := by
    have h2m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
      have hsub : m = (m - 1) + 1 := by omega
      nth_rw 1 [hsub]
      rw [pow_succ, mul_two]
    omega
  have hsum_good_lt :
      ∑ b ∈ good, ∑ x ∈ Finset.Ico (2 ^ j + b * 2 ^ l) (2 ^ j + (b + 1) * 2 ^ l), W x <
      good.card * (C * 2 ^ l) := by
    have hsum_le :
        ∑ b ∈ good, ∑ x ∈ Finset.Ico (2 ^ j + b * 2 ^ l) (2 ^ j + (b + 1) * 2 ^ l), W x ≤
        ∑ x ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), W x := by
      calc ∑ b ∈ good,
              ∑ x ∈ Finset.Ico (2 ^ j + b * 2 ^ l) (2 ^ j + (b + 1) * 2 ^ l), W x
          ≤ ∑ b ∈ Finset.range (2 ^ m),
              ∑ x ∈ Finset.Ico (2 ^ j + b * 2 ^ l) (2 ^ j + (b + 1) * 2 ^ l), W x :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = ∑ x ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), W x := by
            rw [hblocks W (2 ^ m), h2j]
    exact lt_of_le_of_lt hsum_le (lt_of_lt_of_le hW (Nat.mul_le_mul_right _ hgood_ge))
  have hex : ∃ b ∈ good,
      ∑ x ∈ Finset.Ico (2 ^ j + b * 2 ^ l) (2 ^ j + (b + 1) * 2 ^ l), W x < C * 2 ^ l := by
    by_contra hall
    have hge : good.card * (C * 2 ^ l) ≤
        ∑ b ∈ good, ∑ x ∈ Finset.Ico (2 ^ j + b * 2 ^ l) (2 ^ j + (b + 1) * 2 ^ l), W x := by
      calc good.card * (C * 2 ^ l)
          = ∑ _b ∈ good, (C * 2 ^ l) := by simp
        _ ≤ ∑ b ∈ good, ∑ x ∈ Finset.Ico (2 ^ j + b * 2 ^ l) (2 ^ j + (b + 1) * 2 ^ l), W x := by
            apply Finset.sum_le_sum
            intro b hb
            by_contra hlt
            exact hall ⟨b, hb, Nat.lt_of_not_ge hlt⟩
    omega
  rcases hex with ⟨b, hb_good, hb_sum⟩
  have hb_lt : b < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hb_good).1
  have hb_zero : ∑ x ∈ Finset.Ico (2 ^ j + b * 2 ^ l) (2 ^ j + (b + 1) * 2 ^ l), V x = 0 :=
    (Finset.mem_filter.mp hb_good).2
  refine ⟨b, hb_lt, ?_, hb_sum⟩
  intro x hx
  exact (Finset.sum_eq_zero_iff.mp hb_zero) x hx

private theorem c41_infinitely_many_frozen_sq_support_plateaus (N : ℕ) :
    ∃ n ≥ N, ∃ H : ℕ, 1 ≤ H ∧ n ^ 7 ≤ (2 ^ 19 * H) ^ 33 ∧
      ∀ k ≤ H,
        (((∑ i ∈ Finset.Icc 1 (n + k), ((Finset.Icc 1 (n + k)).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 (n + k)).lcm fun x => x)).primeFactors.filter
          (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 (n + k), ((Finset.Icc 1 (n + k)).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 (n + k)).lcm fun x => x))) =
        (((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter
          (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 n).lcm fun x => x))) ∧
        ((((∑ i ∈ Finset.Icc 1 (n + k), ((Finset.Icc 1 (n + k)).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 (n + k)).lcm fun x => x)).primeFactors.filter
          (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 (n + k), ((Finset.Icc 1 (n + k)).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 (n + k)).lcm fun x => x))).card) ^ 9 ≤ 32768 ^ 9 * (n + k) ^ 2 := by
  let S2 : ℕ → Finset ℕ := fun n =>
    (((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter
      (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)))
  let j : ℕ := max N 99
  have hj99 : 99 ≤ j := le_max_right N 99
  have hjN : N ≤ j := le_max_left N 99
  let m : ℕ := 26 * j / 33 + 18
  have hm_lo : 1 ≤ m := by omega
  have hm_hi : m ≤ j := by omega
  let V : ℕ → ℕ := fun x => (symmDiff (S2 x) (S2 (x + 1))).card
  let W : ℕ → ℕ := fun x => (S2 x).card
  let C : ℕ := 32768 * 2 ^ (2 * (j / 9))
  have hV : ∑ x ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), V x < 2 ^ (m - 1) := by
    have hvar := c39_dyadic_sq_variation_twenty_six_thirty_thirds_le (j := j) (by omega)
    have hpow : 2 ^ (m - 1) = 131072 * 2 ^ (26 * j / 33) := by
      have hm1 : m - 1 = 17 + 26 * j / 33 := by omega
      rw [hm1, pow_add]
      norm_num
    have hpos : 0 < 2 ^ (26 * j / 33) := by positivity
    calc ∑ x ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), V x
        ≤ 65536 * 2 ^ (26 * j / 33) := hvar
      _ < 131072 * 2 ^ (26 * j / 33) := by omega
      _ = 2 ^ (m - 1) := hpow.symm
  have hW : ∑ x ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), W x < 2 ^ (m - 1) * (C * 2 ^ (j - m)) := by
    have hsum := c35_dyadic_sum_omega_sq_gcd_two_ninths_le (j := j) (by omega)
    have hpow1 : 2 ^ (m - 1) * (C * 2 ^ (j - m)) = C * 2 ^ (j - 1) := by
      have hmul : 2 ^ (m - 1) * 2 ^ (j - m) = 2 ^ (j - 1) := by
        rw [← pow_add]
        congr 1
        omega
      calc 2 ^ (m - 1) * (C * 2 ^ (j - m))
          = C * (2 ^ (m - 1) * 2 ^ (j - m)) := by ring
        _ = C * 2 ^ (j - 1) := by rw [hmul]
    have hpow2 : 2 ^ (j + 2 * (j / 9)) = 2 * 2 ^ (2 * (j / 9)) * 2 ^ (j - 1) := by
      have hexp : j + 2 * (j / 9) = 1 + 2 * (j / 9) + (j - 1) := by omega
      rw [hexp, pow_add, pow_add, pow_one]
    have hpos : 0 < 2 ^ (2 * (j / 9)) * 2 ^ (j - 1) := by positivity
    calc ∑ x ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), W x
        ≤ 8192 * 2 ^ (j + 2 * (j / 9)) := hsum
      _ = 16384 * (2 ^ (2 * (j / 9)) * 2 ^ (j - 1)) := by rw [hpow2]; ring
      _ < 32768 * (2 ^ (2 * (j / 9)) * 2 ^ (j - 1)) := by omega
      _ = C * 2 ^ (j - 1) := by dsimp only [C]; ring
      _ = 2 ^ (m - 1) * (C * 2 ^ (j - m)) := hpow1.symm
  obtain ⟨b, hb_lt, hbV, hbW⟩ := c40_exists_zero_block_with_small_sum hm_lo hm_hi V W C hV hW
  let H : ℕ := 2 ^ (j - m)
  let n : ℕ := 2 ^ j + b * H
  have hH_pos : 1 ≤ H := Nat.one_le_pow _ _ (by norm_num)
  have hn_ge_pow : 2 ^ j ≤ n := Nat.le_add_right _ _
  have hn_ge_N : N ≤ n := le_trans hjN (le_trans (le_of_lt Nat.lt_two_pow_self) hn_ge_pow)
  have hn_lt : n < 2 ^ (j + 1) := by
    have hb1 : b + 1 ≤ 2 ^ m := hb_lt
    have hmul : (b + 1) * H ≤ 2 ^ j := by
      calc (b + 1) * H ≤ 2 ^ m * 2 ^ (j - m) := Nat.mul_le_mul_right H hb1
        _ = 2 ^ (m + (j - m)) := (pow_add 2 m (j - m)).symm
        _ = 2 ^ j := by congr 1; omega
    have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; omega
    dsimp only [n]
    have : b * H < (b + 1) * H := by
      have : (b + 1) * H = b * H + H := by ring
      omega
    omega
  have hlen : n ^ 7 ≤ (2 ^ 19 * H) ^ 33 := by
    have hexp : 7 * (j + 1) ≤ 33 * (19 + (j - m)) := by omega
    calc n ^ 7 ≤ (2 ^ (j + 1)) ^ 7 := Nat.pow_le_pow_left (le_of_lt hn_lt) 7
      _ = 2 ^ ((j + 1) * 7) := (pow_mul 2 (j + 1) 7).symm
      _ = 2 ^ (7 * (j + 1)) := by rw [Nat.mul_comm]
      _ ≤ 2 ^ (33 * (19 + (j - m))) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = 2 ^ ((19 + (j - m)) * 33) := by rw [Nat.mul_comm]
      _ = (2 ^ (19 + (j - m))) ^ 33 := pow_mul 2 (19 + (j - m)) 33
      _ = (2 ^ 19 * H) ^ 33 := by dsimp only [H]; rw [pow_add]
  have hstep : ∀ k < H, S2 (n + k) = S2 (n + k + 1) := by
    intro k hk
    have hmem : n + k ∈ Finset.Ico (2 ^ j + b * H) (2 ^ j + (b + 1) * H) := by
      rw [Finset.mem_Ico]
      have hadd : 2 ^ j + (b + 1) * H = n + H := by dsimp only [n]; ring
      omega
    have hzero : (symmDiff (S2 (n + k)) (S2 (n + k + 1))).card = 0 := hbV (n + k) hmem
    rw [Finset.card_eq_zero] at hzero
    exact symmDiff_eq_bot.mp hzero
  have hconst : ∀ k ≤ H, S2 (n + k) = S2 n := c21_eq_of_forall_range_step_eq S2 n H hstep
  have hcard_lt : (S2 n).card < C := by
    have hsum_eq : ∑ x ∈ Finset.Ico (2 ^ j + b * H) (2 ^ j + (b + 1) * H), W x = H * (S2 n).card := by
      have hadd : 2 ^ j + (b + 1) * H = n + H := by dsimp only [n]; ring
      rw [hadd]
      have hconst_ico : ∀ x ∈ Finset.Ico n (n + H), W x = (S2 n).card := by
        intro x hx
        rw [Finset.mem_Ico] at hx
        have hxeq : x = n + (x - n) := by omega
        have hle : x - n ≤ H := by omega
        dsimp only [W]
        rw [hxeq, hconst (x - n) hle]
      rw [Finset.sum_congr rfl hconst_ico, Finset.sum_const, Nat.card_Ico]
      have hsub : n + H - n = H := by omega
      rw [hsub, smul_eq_mul]
    rw [hsum_eq] at hbW
    exact (Nat.mul_lt_mul_right (by omega : 0 < H)).mp (by simpa [Nat.mul_comm] using hbW)
  refine ⟨n, hn_ge_N, H, hH_pos, hlen, ?_⟩
  intro k hk
  have hEq : S2 (n + k) = S2 n := hconst k hk
  change S2 (n + k) = S2 n ∧ (S2 (n + k)).card ^ 9 ≤ 32768 ^ 9 * (n + k) ^ 2
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have hleC : (S2 n).card ≤ 32768 * 2 ^ (2 * (j / 9)) := le_of_lt hcard_lt
  have hexp9 : 2 * (j / 9) * 9 ≤ 2 * j := by omega
  calc (S2 n).card ^ 9
      ≤ (32768 * 2 ^ (2 * (j / 9))) ^ 9 := Nat.pow_le_pow_left hleC 9
    _ = 32768 ^ 9 * (2 ^ (2 * (j / 9))) ^ 9 := mul_pow _ _ _
    _ = 32768 ^ 9 * 2 ^ (2 * (j / 9) * 9) := by rw [← pow_mul]
    _ ≤ 32768 ^ 9 * 2 ^ (2 * j) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hexp9)
    _ = 32768 ^ 9 * 2 ^ (j * 2) := by rw [Nat.mul_comm 2 j]
    _ = 32768 ^ 9 * (2 ^ j) ^ 2 := by rw [pow_mul]
    _ ≤ 32768 ^ 9 * (n + k) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_trans hn_ge_pow (Nat.le_add_right n k)) 2)

private lemma c43_pow_dvd_left_of_pow_dvd_mul {p e r a b : ℕ} (hp : p.Prime) (_hr : 1 ≤ r)
    (hdvd : p ^ e ∣ a * b) (hnot : ¬ p ^ r ∣ b) : p ^ (e + 1 - r) ∣ a := by
  have hb0 : b ≠ 0 := by
    intro hb
    subst hb
    exact hnot (dvd_zero _)
  by_cases ha0 : a = 0
  · subst ha0
    exact dvd_zero _
  · have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
    have h1 : e ≤ (a * b).factorization p := (hp.pow_dvd_iff_le_factorization hab0).mp hdvd
    have h2 : ¬ r ≤ b.factorization p := fun h => hnot ((hp.pow_dvd_iff_le_factorization hb0).mpr h)
    have h3 : (a * b).factorization p = a.factorization p + b.factorization p := by
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply]
    have h4 : e + 1 - r ≤ a.factorization p := by omega
    exact (hp.pow_dvd_iff_le_factorization ha0).mpr h4

private lemma c43_harmA_succ_eq_mul_add_div (n : ℕ) :
    let Ln := (Finset.Icc 1 n).lcm fun x => x
    let Ln1 := (Finset.Icc 1 (n + 1)).lcm fun x => x
    let m := Ln1 / Ln
    Ln1 = m * Ln ∧
    (∑ i ∈ Finset.Icc 1 (n + 1), Ln1 / i) =
      m * (∑ i ∈ Finset.Icc 1 n, Ln / i) + Ln1 / (n + 1) := by
  dsimp only
  have hdiv : ((Finset.Icc 1 n).lcm fun x => x) ∣ ((Finset.Icc 1 (n + 1)).lcm fun x => x) := by
    apply Finset.lcm_dvd
    intro i hi
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hi).2⟩)
  have hmul : ((Finset.Icc 1 (n + 1)).lcm fun x => x) =
      (((Finset.Icc 1 (n + 1)).lcm fun x => x) / ((Finset.Icc 1 n).lcm fun x => x)) *
      ((Finset.Icc 1 n).lcm fun x => x) := (Nat.div_mul_cancel hdiv).symm
  refine ⟨hmul, ?_⟩
  rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_dvd : i ∣ (Finset.Icc 1 n).lcm fun x => x := Finset.dvd_lcm hi
  conv_lhs => rw [hmul]
  rw [Nat.mul_div_assoc _ hi_dvd]

private def c43_rpowSupport (r n : ℕ) : Finset ℕ :=
  ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
    ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter (fun p =>
      p ^ r ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x))

private lemma c43_mem_rpowSupport_iff {r n p : ℕ} (hr : 1 ≤ r) :
    p ∈ c43_rpowSupport r n ↔
      p.Prime ∧ p ^ r ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x) := by
  unfold c43_rpowSupport
  rw [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, _, _⟩, hpr⟩
    exact ⟨hp, hpr⟩
  · rintro ⟨hp, hpr⟩
    have hg0 : (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x) ≠ 0 := by
      intro h0
      have hL0 : ((Finset.Icc 1 n).lcm fun x => x) = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
      exact (c2_harmL_pos n).ne' hL0
    have hp_dvd : p ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x) :=
      dvd_trans (dvd_pow_self p (by omega)) hpr
    exact ⟨⟨hp, hp_dvd, hg0⟩, hpr⟩

private lemma c43_finset_prod_dvd_of_pairwise_coprime {s : Finset ℕ} {f : ℕ → ℕ} {N : ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ N) : (∏ a ∈ s, f a) ∣ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : f a ∣ N := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ b ∈ s, f b) ∣ N :=
      ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    have ha_cop : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    exact ha_cop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

private lemma c43_nat_prod_lt_prod_of_nonempty {s : Finset ℕ} {f g : ℕ → ℕ}
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 < f i) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_lt : f a < g a := hlt a (Finset.mem_insert_self a s)
    by_cases hne : s.Nonempty
    · have hs_lt : ∏ i ∈ s, f i < ∏ i ∈ s, g i :=
        ih hne (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hlt i (Finset.mem_insert_of_mem hi))
      have hsf : 0 < ∏ i ∈ s, f i :=
        Finset.prod_pos fun i hi => hf i (Finset.mem_insert_of_mem hi)
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha_lt hsf)
        (Nat.mul_le_mul_left (g a) (le_of_lt hs_lt))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty, Finset.prod_empty,
        mul_one, mul_one]
      exact ha_lt

private theorem c43_mem_symmDiff_rpow_support_imp_pow_dvd {n r p : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hp_mem : p ∈ symmDiff (c43_rpowSupport r n) (c43_rpowSupport r (n + 1))) :
    p.Prime ∧ r ≤ Nat.log p (n + 1) ∧ p ^ (Nat.log p (n + 1) + 1 - r) ∣ n + 1 := by
  set Ln := (Finset.Icc 1 n).lcm fun x => x
  set Ln1 := (Finset.Icc 1 (n + 1)).lcm fun x => x
  set An := ∑ i ∈ Finset.Icc 1 n, Ln / i
  set An1 := ∑ i ∈ Finset.Icc 1 (n + 1), Ln1 / i
  have hmem := Finset.mem_symmDiff.mp hp_mem
  have hp : p.Prime := by
    rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ((c43_mem_rpowSupport_iff hr).mp h1).1
    · exact ((c43_mem_rpowSupport_iff hr).mp h1).1
  have hdiff : (p ^ r ∣ An.gcd Ln) ↔ ¬ (p ^ r ∣ An1.gcd Ln1) := by
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : p ^ r ∣ An.gcd Ln := ((c43_mem_rpowSupport_iff hr).mp h1).2
      have hb : ¬ (p ^ r ∣ An1.gcd Ln1) := fun h => h2 ((c43_mem_rpowSupport_iff hr).mpr ⟨hp, h⟩)
      exact ⟨fun _ => hb, fun _ => ha⟩
    · have hb : p ^ r ∣ An1.gcd Ln1 := ((c43_mem_rpowSupport_iff hr).mp h1).2
      have ha : ¬ (p ^ r ∣ An.gcd Ln) := fun h => h2 ((c43_mem_rpowSupport_iff hr).mpr ⟨hp, h⟩)
      exact ⟨fun h => (ha h).elim, fun h => (h hb).elim⟩
  have hpr_Ln1 : p ^ r ∣ Ln1 := by
    rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact dvd_trans (dvd_trans ((c43_mem_rpowSupport_iff hr).mp h1).2 (Nat.gcd_dvd_right _ _))
        (c2_harmL_dvd_harmL_of_le (Nat.le_succ n))
    · exact dvd_trans ((c43_mem_rpowSupport_iff hr).mp h1).2 (Nat.gcd_dvd_right _ _)
  have hr_le : r ≤ Nat.log p (n + 1) :=
    Nat.le_log_of_pow_le hp.one_lt ((c2_prime_pow_dvd_harmL_iff hp hr).mp hpr_Ln1)
  refine ⟨hp, hr_le, ?_⟩
  by_cases hlog : Nat.log p n = Nat.log p (n + 1)
  · have hrec := c43_harmA_succ_eq_mul_add_div n
    dsimp only at hrec
    set m := Ln1 / Ln
    have hmul : Ln1 = m * Ln := hrec.1
    have hAn1 : An1 = m * An + Ln1 / (n + 1) := hrec.2
    have he1 : 1 ≤ Nat.log p (n + 1) := by omega
    have hp_not_m : ¬ p ∣ m := by
      intro hpm
      have hpe_n : p ^ Nat.log p (n + 1) ≤ n := by
        rw [← hlog]
        exact Nat.pow_log_le_self p (by omega)
      have hpe_Ln : p ^ Nat.log p (n + 1) ∣ Ln :=
        (c2_prime_pow_dvd_harmL_iff hp he1).mpr hpe_n
      have hpe1_Ln1 : p ^ (Nat.log p (n + 1) + 1) ∣ Ln1 := by
        rw [pow_succ', hmul]
        exact mul_dvd_mul hpm hpe_Ln
      have hle : p ^ (Nat.log p (n + 1) + 1) ≤ n + 1 :=
        (c2_prime_pow_dvd_harmL_iff hp (by omega)).mp hpe1_Ln1
      exact absurd hle (not_le.mpr (Nat.lt_pow_succ_log_self hp.one_lt (n + 1)))
    have hcop : Nat.Coprime (p ^ r) m := (hp.coprime_iff_not_dvd.mpr hp_not_m).pow_left r
    have hpr_Ln : p ^ r ∣ Ln := hcop.dvd_of_dvd_mul_left (hmul ▸ hpr_Ln1)
    have hnot_q : ¬ p ^ r ∣ Ln1 / (n + 1) := by
      intro hq
      have hiff : (p ^ r ∣ An.gcd Ln) ↔ (p ^ r ∣ An1.gcd Ln1) := by
        rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
        simp only [hpr_Ln, hpr_Ln1, and_true]
        rw [hAn1, Nat.dvd_add_left hq, hcop.dvd_mul_left]
      by_cases hA : p ^ r ∣ An.gcd Ln
      · exact (hdiff.mp hA) (hiff.mp hA)
      · exact hA (hdiff.mpr fun hB => hA (hiff.mpr hB))
    have hn1_dvd : n + 1 ∣ Ln1 :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩)
    have hpe_Ln1 : p ^ Nat.log p (n + 1) ∣ (n + 1) * (Ln1 / (n + 1)) := by
      rw [Nat.mul_div_cancel' hn1_dvd]
      exact (c2_prime_pow_dvd_harmL_iff hp he1).mpr (Nat.pow_log_le_self p (Nat.succ_ne_zero n))
    exact c43_pow_dvd_left_of_pow_dvd_mul hp hr hpe_Ln1 hnot_q
  · have hlt : Nat.log p n < Nat.log p (n + 1) :=
      lt_of_le_of_ne (Nat.log_mono_right (Nat.le_succ n)) hlog
    have h1 : n < p ^ (Nat.log p n + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
    have h2 : p ^ (Nat.log p n + 1) ≤ p ^ Nat.log p (n + 1) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have h3 : p ^ Nat.log p (n + 1) ≤ n + 1 :=
      Nat.pow_log_le_self p (Nat.succ_ne_zero n)
    have heq : n + 1 = p ^ Nat.log p (n + 1) := by omega
    have hdvd : p ^ (Nat.log p (n + 1) + 1 - r) ∣ p ^ Nat.log p (n + 1) :=
      Nat.pow_dvd_pow p (by omega)
    conv_rhs => rw [heq]
    exact hdvd

private theorem c43_card_symmDiff_rpow_support_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (symmDiff (c43_rpowSupport r n) (c43_rpowSupport r (n + 1))).card ≤ r := by
  set T := symmDiff (c43_rpowSupport r n) (c43_rpowSupport r (n + 1))
  by_cases hT : T.Nonempty
  · have hmem : ∀ p ∈ T, p.Prime ∧ r ≤ Nat.log p (n + 1) ∧
        p ^ (Nat.log p (n + 1) + 1 - r) ∣ n + 1 := fun p hp =>
      c43_mem_symmDiff_rpow_support_imp_pow_dvd hn hr hp
    set A := ∏ p ∈ T, p ^ (Nat.log p (n + 1) + 1 - r)
    set P := ∏ p ∈ T, p
    have hA_dvd : A ∣ n + 1 := by
      apply c43_finset_prod_dvd_of_pairwise_coprime
      · intro p hp q hq hpq
        exact ((Nat.coprime_primes (hmem p hp).1 (hmem q hq).1).mpr hpq).pow _ _
      · intro p hp
        exact (hmem p hp).2.2
    have hP_dvd_A : P ∣ A := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hge : 1 ≤ Nat.log p (n + 1) + 1 - r := by
        have := (hmem p hp).2.1
        omega
      exact dvd_pow_self p (by omega)
    have hA_le : A ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hA_dvd
    have hP_le : P ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) (dvd_trans hP_dvd_A hA_dvd)
    have hprod_eq : ∏ p ∈ T, p ^ (Nat.log p (n + 1) + 1) = A * P ^ r := by
      rw [show P ^ r = ∏ p ∈ T, p ^ r from (Finset.prod_pow T r (fun p => p)).symm]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [← pow_add]
      have := (hmem p hp).2.1
      congr 1
      omega
    have hprod_lt : (n + 1) ^ T.card < ∏ p ∈ T, p ^ (Nat.log p (n + 1) + 1) := by
      rw [← Finset.prod_const]
      exact c43_nat_prod_lt_prod_of_nonempty hT (fun _ _ => Nat.succ_pos n)
        (fun p hp => Nat.lt_pow_succ_log_self (hmem p hp).1.one_lt (n + 1))
    have hpow_lt : (n + 1) ^ T.card < (n + 1) ^ (r + 1) := by
      calc (n + 1) ^ T.card
          < ∏ p ∈ T, p ^ (Nat.log p (n + 1) + 1) := hprod_lt
        _ = A * P ^ r := hprod_eq
        _ ≤ (n + 1) * (n + 1) ^ r := Nat.mul_le_mul hA_le (Nat.pow_le_pow_left hP_le r)
        _ = (n + 1) ^ (r + 1) := (pow_succ' (n + 1) r).symm
    have hlt : T.card < r + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < n + 1)).mp hpow_lt
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty]
    exact Nat.zero_le r

private lemma c43_three_le_of_mem_rpowSupport {r n p : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hp_mem : p ∈ c43_rpowSupport r n) : 3 ≤ p := by
  have ⟨hp, hpr⟩ := (c43_mem_rpowSupport_iff hr).mp hp_mem
  have hp_dvd_A : p ∣ ∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i :=
    dvd_trans (dvd_trans (dvd_pow_self p (by omega)) hpr) (Nat.gcd_dvd_left _ _)
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    exact c2_not_two_dvd_harmA hn hp_dvd_A
  have := hp.two_le
  omega

private theorem c44_padicValNat_gcd_jump_rigidity {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hne : padicValNat p
      ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)) ≠
      padicValNat p
      ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (n + 1)).lcm fun x => x))) :
    p ∣ n + 1 ∧
      Nat.log p (n + 1) ≤
        min (padicValNat p
          ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 n).lcm fun x => x)))
          (padicValNat p
          ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 (n + 1)).lcm fun x => x))) +
        padicValNat p (n + 1) := by
  set g1 := (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 n).lcm fun x => x)
  set g2 := (∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 (n + 1)).lcm fun x => x)
  set v1 := padicValNat p g1
  set v2 := padicValNat p g2
  set r := min v1 v2 + 1
  have hg1 : g1 ≠ 0 := (Nat.gcd_pos_of_pos_right _ (c2_harmL_pos n)).ne'
  have hg2 : g2 ≠ 0 := (Nat.gcd_pos_of_pos_right _ (c2_harmL_pos (n + 1))).ne'
  have hr : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  have hmem1 : p ∈ c43_rpowSupport r n ↔ r ≤ v1 := by
    rw [c43_mem_rpowSupport_iff hr]
    refine ⟨fun h => ?_, fun h => ⟨hp, ?_⟩⟩
    · have hd : p ^ r ∣ g1 := h.2
      have hle := (hp.pow_dvd_iff_le_factorization hg1).mp hd
      rwa [Nat.factorization_def g1 hp] at hle
    · change p ^ r ∣ g1
      rw [hp.pow_dvd_iff_le_factorization hg1, Nat.factorization_def g1 hp]
      exact h
  have hmem2 : p ∈ c43_rpowSupport r (n + 1) ↔ r ≤ v2 := by
    rw [c43_mem_rpowSupport_iff hr]
    refine ⟨fun h => ?_, fun h => ⟨hp, ?_⟩⟩
    · have hd : p ^ r ∣ g2 := h.2
      have hle := (hp.pow_dvd_iff_le_factorization hg2).mp hd
      rwa [Nat.factorization_def g2 hp] at hle
    · change p ^ r ∣ g2
      rw [hp.pow_dvd_iff_le_factorization hg2, Nat.factorization_def g2 hp]
      exact h
  have hsymm : p ∈ symmDiff (c43_rpowSupport r n) (c43_rpowSupport r (n + 1)) := by
    rw [Finset.mem_symmDiff]
    by_cases hlt : v1 < v2
    · right
      exact ⟨hmem2.mpr (by omega), fun h => by have := hmem1.mp h; omega⟩
    · left
      exact ⟨hmem1.mpr (by omega), fun h => by have := hmem2.mp h; omega⟩
  obtain ⟨_, hlog, hdvd⟩ := c43_mem_symmDiff_rpow_support_imp_pow_dvd hn hr hsymm
  have hle_fac : Nat.log p (n + 1) + 1 - r ≤ padicValNat p (n + 1) := by
    have h1 := (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mp hdvd
    rwa [Nat.factorization_def (n + 1) hp] at h1
  have hp_dvd : p ∣ n + 1 :=
    (dvd_pow_self p (by omega : Nat.log p (n + 1) + 1 - r ≠ 0)).trans hdvd
  exact ⟨hp_dvd, by omega⟩

private lemma c44_padicValNat_gcd_eq_of_not_dvd {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hndvd : ¬ p ∣ n + 1) :
    padicValNat p
      ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (n + 1)).lcm fun x => x)) =
    padicValNat p
      ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)) := by
  by_contra hne
  exact hndvd (c44_padicValNat_gcd_jump_rigidity hn hp (Ne.symm hne)).1

private lemma c44_factorization_harmL {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime) :
    ((Finset.Icc 1 m).lcm fun x => x).factorization q = Nat.log q m := by
  set L := (Finset.Icc 1 m).lcm fun x => x
  have hL : L ≠ 0 := (c2_harmL_pos m).ne'
  have hm0 : m ≠ 0 := by omega
  apply le_antisymm
  · by_cases ha : L.factorization q = 0
    · omega
    · have hdvd : q ^ (L.factorization q) ∣ L :=
        (hq.pow_dvd_iff_le_factorization hL).mpr le_rfl
      have hle : q ^ (L.factorization q) ≤ m :=
        (c2_prime_pow_dvd_harmL_iff hq (by omega)).mp hdvd
      exact (Nat.le_log_iff_pow_le hq.one_lt hm0).mpr hle
  · by_cases hb : Nat.log q m = 0
    · omega
    · have hle : q ^ (Nat.log q m) ≤ m := Nat.pow_log_le_self q hm0
      have hdvd : q ^ (Nat.log q m) ∣ L :=
        (c2_prime_pow_dvd_harmL_iff hq (by omega)).mpr hle
      exact (hq.pow_dvd_iff_le_factorization hL).mp hdvd

private lemma c45_harmL_prime_pow_eq {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ((Finset.Icc 1 (p ^ e)).lcm fun x => x) =
      p * ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x) := by
  have hpe2 : 2 ≤ p ^ e := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hpe1 : 1 ≤ p ^ e := by omega
  have hn1 : 1 ≤ p ^ e - 1 := by omega
  have hL1_ne : ((Finset.Icc 1 (p ^ e)).lcm fun x => x) ≠ 0 :=
    (c2_harmL_pos (p ^ e)).ne'
  have hL0_ne : ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x) ≠ 0 :=
    (c2_harmL_pos (p ^ e - 1)).ne'
  apply Nat.eq_of_factorization_eq hL1_ne (mul_ne_zero hp.ne_zero hL0_ne)
  intro q
  by_cases hq : q.Prime
  · rw [Nat.factorization_mul hp.ne_zero hL0_ne, Finsupp.add_apply, hp.factorization]
    rw [c44_factorization_harmL hpe1 hq, c44_factorization_harmL hn1 hq]
    by_cases hqp : q = p
    · subst hqp
      simp only [Finsupp.single_eq_same]
      have hlog1 : Nat.log q (q ^ e) = e := Nat.log_pow hq.one_lt e
      have hlog0 : Nat.log q (q ^ e - 1) = e - 1 := by
        apply le_antisymm
        · have hlt : Nat.log q (q ^ e - 1) < e :=
            Nat.log_lt_of_lt_pow (by omega) (by omega)
          omega
        · apply Nat.le_log_of_pow_le hq.one_lt
          have hlt : q ^ (e - 1) < q ^ e := Nat.pow_lt_pow_right hq.one_lt (by omega)
          omega
      omega
    · have hsingle : (Finsupp.single p 1) q = 0 := by
        rw [Finsupp.single_apply]
        split_ifs
        · omega
        · rfl
      rw [hsingle, zero_add]
      apply le_antisymm
      · apply Nat.le_log_of_pow_le hq.one_lt
        have hle : q ^ Nat.log q (p ^ e) ≤ p ^ e := Nat.pow_log_le_self q (by omega)
        have hne : q ^ Nat.log q (p ^ e) ≠ p ^ e := by
          intro heq
          have hpdvd : p ∣ q ^ Nat.log q (p ^ e) := by
            rw [heq]
            exact dvd_pow_self p (by omega)
          have hpq : p ∣ q := hp.dvd_of_dvd_pow hpdvd
          exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq).symm
        omega
      · exact Nat.log_mono_right (Nat.sub_le _ _)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq, Nat.factorization_eq_zero_of_not_prime _ hq]

private theorem c45_gcd_prime_pow_strip {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ((∑ i ∈ Finset.Icc 1 (p ^ e), ((Finset.Icc 1 (p ^ e)).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 (p ^ e)).lcm fun x => x)) *
    p ^ (padicValNat p
      ((∑ i ∈ Finset.Icc 1 (p ^ e - 1), ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x))) =
    (∑ i ∈ Finset.Icc 1 (p ^ e - 1), ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x) := by
  have hpe2 : 2 ≤ p ^ e := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  set n := p ^ e - 1 with hn_def
  have hn1 : 1 ≤ n := by omega
  have hnsucc : n + 1 = p ^ e := by omega
  have hg1_ne :
      ((∑ i ∈ Finset.Icc 1 (p ^ e), ((Finset.Icc 1 (p ^ e)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (p ^ e)).lcm fun x => x)) ≠ 0 :=
    (Nat.gcd_pos_of_pos_right _ (c2_harmL_pos (p ^ e))).ne'
  have hg0_ne :
      ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)) ≠ 0 :=
    (Nat.gcd_pos_of_pos_right _ (c2_harmL_pos n)).ne'
  have hpow_ne :
      p ^ (padicValNat p
        ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 n).lcm fun x => x))) ≠ 0 :=
    pow_ne_zero _ hp.ne_zero
  apply Nat.eq_of_factorization_eq (mul_ne_zero hg1_ne hpow_ne) hg0_ne
  intro q
  by_cases hq : q.Prime
  · rw [Nat.factorization_mul hg1_ne hpow_ne, Finsupp.add_apply, Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul, hp.factorization]
    by_cases hqp : q = p
    · subst hqp
      simp only [Finsupp.single_eq_same, mul_one]
      have hnot_p_A1 :
          ¬ q ∣ ∑ i ∈ Finset.Icc 1 (q ^ e), ((Finset.Icc 1 (q ^ e)).lcm fun x => x) / i := by
        have hstep :
            ∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i =
              (((Finset.Icc 1 (n + 1)).lcm fun x => x) / ((Finset.Icc 1 n).lcm fun x => x)) *
                (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i) +
              ((Finset.Icc 1 (n + 1)).lcm fun x => x) / (n + 1) :=
          (c43_harmA_succ_eq_mul_add_div n).2
        rw [hnsucc] at hstep
        have hL_eq : ((Finset.Icc 1 (q ^ e)).lcm fun x => x) =
            q * ((Finset.Icc 1 n).lcm fun x => x) := by
          simpa only [hn_def] using c45_harmL_prime_pow_eq hq he
        have hquot :
            ((Finset.Icc 1 (q ^ e)).lcm fun x => x) / ((Finset.Icc 1 n).lcm fun x => x) = q := by
          rw [hL_eq, Nat.mul_div_cancel _ (c2_harmL_pos n)]
        rw [hquot] at hstep
        intro hdvdA
        rw [hstep] at hdvdA
        have hdvd_term :
            q ∣ ((Finset.Icc 1 (q ^ e)).lcm fun x => x) / q ^ e :=
          (Nat.dvd_add_right (dvd_mul_right q _)).mp hdvdA
        have hpe_dvd_L : q ^ e ∣ ((Finset.Icc 1 (q ^ e)).lcm fun x => x) :=
          (c2_prime_pow_dvd_harmL_iff hq he).mpr le_rfl
        have hpe1_dvd_L : q ^ (e + 1) ∣ ((Finset.Icc 1 (q ^ e)).lcm fun x => x) := by
          rcases hdvd_term with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hmul := Nat.mul_div_cancel' hpe_dvd_L
          rw [hk] at hmul
          rw [← hmul, pow_succ]
          ring
        have hle : q ^ (e + 1) ≤ q ^ e :=
          (c2_prime_pow_dvd_harmL_iff hq (by omega)).mp hpe1_dvd_L
        have hlt : q ^ e < q ^ (e + 1) := Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self e)
        omega
      have hnot_p_g1 :
          ¬ q ∣ ((∑ i ∈ Finset.Icc 1 (q ^ e), ((Finset.Icc 1 (q ^ e)).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 (q ^ e)).lcm fun x => x)) :=
        fun h => hnot_p_A1 (dvd_trans h (Nat.gcd_dvd_left _ _))
      have hfac0 :
          (((∑ i ∈ Finset.Icc 1 (q ^ e), ((Finset.Icc 1 (q ^ e)).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 (q ^ e)).lcm fun x => x)).factorization q) = 0 := by
        rw [Nat.factorization_def _ hq]
        by_contra hne
        exact hnot_p_g1 (dvd_trans (dvd_pow_self q hne) pow_padicValNat_dvd)
      rw [hfac0, zero_add]
      exact (Nat.factorization_def _ hq).symm
    · have hsingle : (Finsupp.single p 1) q = 0 := by
        rw [Finsupp.single_apply]
        split_ifs
        · omega
        · rfl
      rw [hsingle, mul_zero, add_zero]
      rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq]
      have hq_ndvd : ¬ q ∣ n + 1 := by
        rw [hnsucc]
        intro hdvd
        have hqp_dvd : q ∣ p := hq.dvd_of_dvd_pow hdvd
        exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp_dvd)
      have hpad := c44_padicValNat_gcd_eq_of_not_dvd hn1 hq hq_ndvd
      rwa [hnsucc] at hpad
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq, Nat.factorization_eq_zero_of_not_prime _ hq]

private lemma c45_coprime_iff_rpowSupport_one_eq_empty (n : ℕ) :
    Nat.Coprime
      (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i)
      ((Finset.Icc 1 n).lcm fun x => x) ↔
    c43_rpowSupport 1 n = ∅ := by
  constructor
  · intro hcop
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp_mem
    have ⟨hp, hdvd⟩ := (c43_mem_rpowSupport_iff (r := 1) (n := n) (p := p) le_rfl).mp hp_mem
    rw [pow_one, hcop.gcd_eq_one] at hdvd
    exact hp.not_dvd_one hdvd
  · intro hempty
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hp_mem : p ∈ c43_rpowSupport 1 n :=
      (c43_mem_rpowSupport_iff (r := 1) (n := n) (p := p) le_rfl).mpr
        ⟨hp, by simpa only [pow_one] using hpdvd⟩
    rw [hempty] at hp_mem
    exact Finset.notMem_empty p hp_mem

private theorem c45_coprime_boundary_dominant_prime_pow {n : ℕ} (hn : 1 ≤ n)
    (hcross : ¬ (Nat.Coprime
        (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i)
        ((Finset.Icc 1 n).lcm fun x => x) ↔
      Nat.Coprime
        (∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i)
        ((Finset.Icc 1 (n + 1)).lcm fun x => x))) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ n + 1 ∧ p ^ (Nat.log p (n + 1)) ∣ n + 1 := by
  rw [c45_coprime_iff_rpowSupport_one_eq_empty n,
      c45_coprime_iff_rpowSupport_one_eq_empty (n + 1)] at hcross
  have hne : c43_rpowSupport 1 n ≠ c43_rpowSupport 1 (n + 1) := by
    intro heq
    exact hcross (by rw [heq])
  have hsd_ne : symmDiff (c43_rpowSupport 1 n) (c43_rpowSupport 1 (n + 1)) ≠ ∅ := by
    intro hbot
    exact hne (symmDiff_eq_bot.mp hbot)
  obtain ⟨p, hp_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hsd_ne
  have ⟨hp, hlog, hdvd⟩ := c43_mem_symmDiff_rpow_support_imp_pow_dvd hn le_rfl hp_mem
  have hp3 : 3 ≤ p := by
    rcases Finset.mem_symmDiff.mp hp_mem with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact c43_three_le_of_mem_rpowSupport hn le_rfl h1
    · exact c43_three_le_of_mem_rpowSupport (by omega) le_rfl h2
  have hdvd' : p ^ (Nat.log p (n + 1)) ∣ n + 1 := by
    simpa only [Nat.add_sub_cancel] using hdvd
  have hp_dvd : p ∣ n + 1 := dvd_trans (dvd_pow_self p (by omega)) hdvd'
  exact ⟨p, hp, hp3, hp_dvd, hdvd'⟩

private lemma c45_padicValNat_gcd_le_log {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    padicValNat p
      ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)) ≤ Nat.log p n := by
  have hL_ne : ((Finset.Icc 1 n).lcm fun x => x) ≠ 0 := (c2_harmL_pos n).ne'
  have hg_ne :
      ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)) ≠ 0 :=
    (Nat.gcd_pos_of_pos_right _ (c2_harmL_pos n)).ne'
  have hdvd := Nat.gcd_dvd_right
    (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i)
    ((Finset.Icc 1 n).lcm fun x => x)
  have hle := (Nat.factorization_le_iff_dvd hg_ne hL_ne).mpr hdvd p
  rw [Nat.factorization_def _ hp, c44_factorization_harmL hn hp] at hle
  exact hle

private theorem c45_padicValNat_gcd_step_lipschitz {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    max
      (padicValNat p ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)))
      (padicValNat p ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (n + 1)).lcm fun x => x))) ≤
    min
      (padicValNat p ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)))
      (padicValNat p ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (n + 1)).lcm fun x => x))) +
    padicValNat p (n + 1) := by
  by_cases heq :
      padicValNat p ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)) =
      padicValNat p ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (n + 1)).lcm fun x => x))
  · rw [heq, max_self, min_self]
    omega
  · have hjump := (c44_padicValNat_gcd_jump_rigidity hn hp heq).2
    have h0 :
        padicValNat p ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 n).lcm fun x => x)) ≤ Nat.log p (n + 1) :=
      le_trans (c45_padicValNat_gcd_le_log hn hp) (Nat.log_mono_right (Nat.le_succ n))
    have h1 :
        padicValNat p ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 (n + 1)).lcm fun x => x)) ≤ Nat.log p (n + 1) :=
      c45_padicValNat_gcd_le_log (by omega) hp
    have hmax : max
        (padicValNat p ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 n).lcm fun x => x)))
        (padicValNat p ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 (n + 1)).lcm fun x => x))) ≤ Nat.log p (n + 1) :=
      max_le h0 h1
    exact le_trans hmax hjump

private lemma c45_prod_Ioc_ne_zero {a b : ℕ} (hab : a ≤ b) :
    (∏ m ∈ Finset.Ioc a b, m) ≠ 0 := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Ioc_self, Finset.prod_empty]
    omega
  | succ k _ ih =>
    have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Ioc a k := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hIoc, Finset.prod_insert hnotmem]
    exact mul_ne_zero (Nat.succ_ne_zero k) ih

private theorem c45_lcm_gcd_succ_dvd {n : ℕ} (hn : 1 ≤ n) :
    Nat.lcm
      ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x))
      ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (n + 1)).lcm fun x => x)) ∣
    (n + 1) * Nat.gcd
      ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x))
      ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (n + 1)).lcm fun x => x)) := by
  set g0 := ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
    ((Finset.Icc 1 n).lcm fun x => x))
  set g1 := ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
    ((Finset.Icc 1 (n + 1)).lcm fun x => x))
  have hg0_ne : g0 ≠ 0 := (Nat.gcd_pos_of_pos_right _ (c2_harmL_pos n)).ne'
  have hg1_ne : g1 ≠ 0 := (Nat.gcd_pos_of_pos_right _ (c2_harmL_pos (n + 1))).ne'
  have hlcm_ne : Nat.lcm g0 g1 ≠ 0 := Nat.lcm_ne_zero hg0_ne hg1_ne
  have hgcd_ne : Nat.gcd g0 g1 ≠ 0 := Nat.gcd_ne_zero_left hg0_ne
  have hrhs_ne : (n + 1) * Nat.gcd g0 g1 ≠ 0 := mul_ne_zero (Nat.succ_ne_zero n) hgcd_ne
  rw [← Nat.factorization_le_iff_dvd hlcm_ne hrhs_ne]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_lcm hg0_ne hg1_ne, Finsupp.sup_apply,
        Nat.factorization_mul (Nat.succ_ne_zero n) hgcd_ne, Finsupp.add_apply,
        Nat.factorization_gcd hg0_ne hg1_ne, Finsupp.inf_apply,
        Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp,
        add_comm (padicValNat p (n + 1))]
    exact c45_padicValNat_gcd_step_lipschitz hn hp
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem c45_gcd_succ_dvd_mul {n : ℕ} (hn : 1 ≤ n) :
    ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 (n + 1)).lcm fun x => x)) ∣
    (n + 1) * ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 n).lcm fun x => x)) := by
  have h1 := Nat.dvd_lcm_right
    ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 n).lcm fun x => x))
    ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 (n + 1)).lcm fun x => x))
  have h2 := c45_lcm_gcd_succ_dvd hn
  have h3 := mul_dvd_mul_left (n + 1) (Nat.gcd_dvd_left
    ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 n).lcm fun x => x))
    ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 (n + 1)).lcm fun x => x)))
  exact dvd_trans (dvd_trans h1 h2) h3

private theorem c45_gcd_dvd_mul_succ {n : ℕ} (hn : 1 ≤ n) :
    ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 n).lcm fun x => x)) ∣
    (n + 1) * ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 (n + 1)).lcm fun x => x)) := by
  have h1 := Nat.dvd_lcm_left
    ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 n).lcm fun x => x))
    ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 (n + 1)).lcm fun x => x))
  have h2 := c45_lcm_gcd_succ_dvd hn
  have h3 := mul_dvd_mul_left (n + 1) (Nat.gcd_dvd_right
    ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 n).lcm fun x => x))
    ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 (n + 1)).lcm fun x => x)))
  exact dvd_trans (dvd_trans h1 h2) h3

private theorem c45_gcd_dvd_prod_Ioc_mul {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((∑ i ∈ Finset.Icc 1 b, ((Finset.Icc 1 b).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 b).lcm fun x => x)) ∣
    (∏ m ∈ Finset.Ioc a b, m) *
      ((∑ i ∈ Finset.Icc 1 a, ((Finset.Icc 1 a).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 a).lcm fun x => x)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Ioc_self, Finset.prod_empty, one_mul, dvd_refl]
  | succ k hk ih =>
    have hk1 : 1 ≤ k := le_trans ha hk
    have hstep := c45_gcd_succ_dvd_mul hk1
    have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Ioc a k := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hIoc, Finset.prod_insert hnotmem, mul_assoc]
    exact dvd_trans hstep (mul_dvd_mul_left (k + 1) ih)

private theorem c45_gcd_le_dvd_prod_Ioc_mul {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((∑ i ∈ Finset.Icc 1 a, ((Finset.Icc 1 a).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 a).lcm fun x => x)) ∣
    (∏ m ∈ Finset.Ioc a b, m) *
      ((∑ i ∈ Finset.Icc 1 b, ((Finset.Icc 1 b).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 b).lcm fun x => x)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Ioc_self, Finset.prod_empty, one_mul, dvd_refl]
  | succ k hk ih =>
    have hk1 : 1 ≤ k := le_trans ha hk
    have hstep := c45_gcd_dvd_mul_succ hk1
    have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : k + 1 ∉ Finset.Ioc a k := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hIoc, Finset.prod_insert hnotmem]
    have hmul := mul_dvd_mul_left (∏ m ∈ Finset.Ioc a k, m) hstep
    have hcomm :
        (∏ m ∈ Finset.Ioc a k, m) *
          ((k + 1) * ((∑ i ∈ Finset.Icc 1 (k + 1), ((Finset.Icc 1 (k + 1)).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 (k + 1)).lcm fun x => x))) =
        (k + 1) * (∏ m ∈ Finset.Ioc a k, m) *
          ((∑ i ∈ Finset.Icc 1 (k + 1), ((Finset.Icc 1 (k + 1)).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 (k + 1)).lcm fun x => x)) := by
      ring
    rw [hcomm] at hmul
    exact dvd_trans ih hmul

private theorem c45_lcm_gcd_Ioc_dvd {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.lcm
      ((∑ i ∈ Finset.Icc 1 a, ((Finset.Icc 1 a).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 a).lcm fun x => x))
      ((∑ i ∈ Finset.Icc 1 b, ((Finset.Icc 1 b).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 b).lcm fun x => x)) ∣
    (∏ m ∈ Finset.Ioc a b, m) * Nat.gcd
      ((∑ i ∈ Finset.Icc 1 a, ((Finset.Icc 1 a).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 a).lcm fun x => x))
      ((∑ i ∈ Finset.Icc 1 b, ((Finset.Icc 1 b).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 b).lcm fun x => x)) := by
  set ga := ((∑ i ∈ Finset.Icc 1 a, ((Finset.Icc 1 a).lcm fun x => x) / i).gcd
    ((Finset.Icc 1 a).lcm fun x => x))
  set gb := ((∑ i ∈ Finset.Icc 1 b, ((Finset.Icc 1 b).lcm fun x => x) / i).gcd
    ((Finset.Icc 1 b).lcm fun x => x))
  set P := ∏ m ∈ Finset.Ioc a b, m
  have hga_ne : ga ≠ 0 := (Nat.gcd_pos_of_pos_right _ (c2_harmL_pos a)).ne'
  have hgb_ne : gb ≠ 0 := (Nat.gcd_pos_of_pos_right _ (c2_harmL_pos b)).ne'
  have hP_ne : P ≠ 0 := c45_prod_Ioc_ne_zero hab
  have hlcm_ne : Nat.lcm ga gb ≠ 0 := Nat.lcm_ne_zero hga_ne hgb_ne
  have hgcd_ne : Nat.gcd ga gb ≠ 0 := Nat.gcd_ne_zero_left hga_ne
  have hrhs_ne : P * Nat.gcd ga gb ≠ 0 := mul_ne_zero hP_ne hgcd_ne
  have hd1 : gb ∣ P * ga := c45_gcd_dvd_prod_Ioc_mul ha hab
  have hd2 : ga ∣ P * gb := c45_gcd_le_dvd_prod_Ioc_mul ha hab
  have hf1 := (Nat.factorization_le_iff_dvd hgb_ne (mul_ne_zero hP_ne hga_ne)).mpr hd1
  have hf2 := (Nat.factorization_le_iff_dvd hga_ne (mul_ne_zero hP_ne hgb_ne)).mpr hd2
  rw [← Nat.factorization_le_iff_dvd hlcm_ne hrhs_ne]
  intro p
  rw [Nat.factorization_lcm hga_ne hgb_ne, Finsupp.sup_apply,
      Nat.factorization_mul hP_ne hgcd_ne, Finsupp.add_apply,
      Nat.factorization_gcd hga_ne hgb_ne, Finsupp.inf_apply]
  have h1 := hf1 p
  have h2 := hf2 p
  rw [Nat.factorization_mul hP_ne hga_ne, Finsupp.add_apply] at h1
  rw [Nat.factorization_mul hP_ne hgb_ne, Finsupp.add_apply] at h2
  show max (ga.factorization p) (gb.factorization p) ≤
    P.factorization p + min (ga.factorization p) (gb.factorization p)
  rcases le_total (ga.factorization p) (gb.factorization p) with hle | hle
  · rw [max_eq_right hle, min_eq_left hle]
    exact h1
  · rw [max_eq_left hle, min_eq_right hle]
    exact h2

private theorem c45_lcm_div_gcd_Ioc_dvd {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.lcm
      ((∑ i ∈ Finset.Icc 1 a, ((Finset.Icc 1 a).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 a).lcm fun x => x))
      ((∑ i ∈ Finset.Icc 1 b, ((Finset.Icc 1 b).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 b).lcm fun x => x)) /
    Nat.gcd
      ((∑ i ∈ Finset.Icc 1 a, ((Finset.Icc 1 a).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 a).lcm fun x => x))
      ((∑ i ∈ Finset.Icc 1 b, ((Finset.Icc 1 b).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 b).lcm fun x => x)) ∣
    ∏ m ∈ Finset.Ioc a b, m := by
  set ga := ((∑ i ∈ Finset.Icc 1 a, ((Finset.Icc 1 a).lcm fun x => x) / i).gcd
    ((Finset.Icc 1 a).lcm fun x => x))
  set gb := ((∑ i ∈ Finset.Icc 1 b, ((Finset.Icc 1 b).lcm fun x => x) / i).gcd
    ((Finset.Icc 1 b).lcm fun x => x))
  have hd_pos : 0 < Nat.gcd ga gb :=
    Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_right _ (c2_harmL_pos a))
  have hd_dvd : Nat.gcd ga gb ∣ Nat.lcm ga gb :=
    dvd_trans (Nat.gcd_dvd_left ga gb) (Nat.dvd_lcm_left ga gb)
  rcases c45_lcm_gcd_Ioc_dvd ha hab with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hd_pos
  calc (∏ m ∈ Finset.Ioc a b, m) * Nat.gcd ga gb = Nat.lcm ga gb * k := hk
    _ = (Nat.lcm ga gb / Nat.gcd ga gb * Nat.gcd ga gb) * k := by
          rw [Nat.div_mul_cancel hd_dvd]
    _ = (Nat.lcm ga gb / Nat.gcd ga gb * k) * Nat.gcd ga gb := by ring

private lemma c46_slice_crown_bad_set_lt_thirty_second
    (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) {M : ℕ} (hM : 180 ≤ M) :
    let K := ∏ p ∈ F, (9 * p)
    let R := Nat.log 2 (4 * K) + 1
    let CF := 40000 * K * R
    ∃ j ≥ M,
      (∀ p ∈ F, ∃ e : ℕ, 9 * p ^ e < 10 * 2 ^ j ∧ 9 * 2 ^ j < 10 * p ^ e) ∧
      ∀ B : Finset ℕ,
        (∀ n ∈ B, n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)) ∧
          ∃ p ∈ (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
            ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors,
            n / p ^ (Nat.log p n) ≤ (Nat.log 2 n) ^ 2 / (CF * (Nat.log p n) ^ 3)) →
        32 * B.card < 2 ^ j := by
  classical
  dsimp only
  set K := ∏ p ∈ F, (9 * p)
  set R := Nat.log 2 (4 * K) + 1
  set CF := 40000 * K * R
  have hKpos : 1 ≤ K := by
    apply Finset.one_le_prod
    intro p hp
    have := (hF p hp).two_le
    omega
  have hRpos : 1 ≤ R := Nat.succ_le_succ (Nat.zero_le _)
  have hCF_ge : 40000 ≤ CF := by
    have hKR : 1 ≤ K * R := Nat.mul_le_mul hKpos hRpos
    have : CF = 40000 * (K * R) := by ring
    omega
  rcases c25_positive_density_simultaneous_approx_scales F hF hM with ⟨J, hJM, G, hGsub, hGcard, hGapprox⟩
  have hJ360 : 360 ≤ J := by omega
  let D : ℕ → ℕ := fun e => J ^ 2 / (CF * e ^ 3)
  let B0 : ℕ → Finset ℕ := fun j =>
    (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n =>
      ∃ p ∈ (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors,
        n / p ^ (Nat.log p n) ≤ (Nat.log 2 n) ^ 2 / (CF * (Nat.log p n) ^ 3))
  have hpow : ∀ m : ℕ, 14 ≤ m → (6 * (m + 1)) ^ 2 ≤ 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : 14 ≤ k
      · have ih' := ih hk
        have hstep : (6 * (k + 1 + 1)) ^ 2 ≤ 2 * (6 * (k + 1)) ^ 2 := by nlinarith
        calc (6 * (k + 1 + 1)) ^ 2
            ≤ 2 * (6 * (k + 1)) ^ 2 := hstep
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih'
          _ = 2 ^ (k + 1) := by ring
      · have hk13 : k = 13 := by omega
        subst hk13
        norm_num
  have hD : ∀ e ∈ Finset.Icc 1 J, 2 * D e ≤ 2 ^ (J / 6) := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hCF_le : 40000 ≤ CF * e ^ 3 := by
      have : 1 ≤ e ^ 3 := Nat.one_le_pow 3 e (by omega)
      nlinarith
    have hDle : D e ≤ J ^ 2 / 40000 := Nat.div_le_div_left hCF_le (by norm_num)
    have h2D : 2 * D e ≤ J ^ 2 := by omega
    have hJle : J ≤ 6 * (J / 6 + 1) := by omega
    have hsq : J ^ 2 ≤ (6 * (J / 6 + 1)) ^ 2 := Nat.pow_le_pow_left hJle 2
    exact le_trans h2D (le_trans hsq (hpow (J / 6) (by omega)))
  have hB0 : ∀ j ∈ Finset.Ico (J / 2) J, ∀ n ∈ B0 j,
      n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)) ∧
      ∃ e ∈ Finset.Icc 1 J, ∃ p, p.Prime ∧
        p ∈ (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors ∧
        Nat.log p n = e ∧ n / p ^ e ≤ D e := by
    intro j hj n hn
    have hjlt : j < J := (Finset.mem_Ico.mp hj).2
    have hmem := Finset.mem_filter.mp hn
    refine ⟨hmem.1, ?_⟩
    rcases hmem.2 with ⟨p, hp_mem, hdiv⟩
    have hn_lo : 2 ^ j ≤ n := (Finset.mem_Ico.mp hmem.1).1
    have hn_hi : n < 2 ^ (j + 1) := (Finset.mem_Ico.mp hmem.1).2
    have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow j 2 (by norm_num)) hn_lo
    have hp_info := c13_mem_primeFactors_gcd_harmA_harmL hn1 hp_mem
    have hp : p.Prime := hp_info.1
    have hp_le : p ≤ n := hp_info.2.1
    have he1 : 1 ≤ Nat.log p n := Nat.log_pos hp.one_lt hp_le
    have hpow_le : 2 ^ Nat.log p n ≤ n :=
      le_trans (Nat.pow_le_pow_left hp.two_le (Nat.log p n)) (Nat.pow_log_le_self p (by omega))
    have hpow_lt : 2 ^ Nat.log p n < 2 ^ (j + 1) := lt_of_le_of_lt hpow_le hn_hi
    have he_lt : Nat.log p n < j + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
    have hlog2 : Nat.log 2 n = j := by
      have h1 : j ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn_lo
      have h2 : Nat.log 2 n < j + 1 := Nat.log_lt_of_lt_pow (by omega) hn_hi
      omega
    refine ⟨Nat.log p n, Finset.mem_Icc.mpr ⟨he1, by omega⟩, p, hp, hp_mem, rfl, ?_⟩
    rw [hlog2] at hdiv
    exact le_trans hdiv (Nat.div_le_div_right (Nat.pow_le_pow_left (le_of_lt hjlt) 2))
  have havg := c23_dyadic_multi_root_bad_set_avg_le (J := J) (E := J) (D := D) B0 (by omega) hD hB0
  have hterm : ∀ e ∈ Finset.Icc 1 J, e * D e ≤ (J ^ 2 / CF) / e ^ 2 := by
    intro e _
    change e * (J ^ 2 / (CF * e ^ 3)) ≤ (J ^ 2 / CF) / e ^ 2
    have hrewrite : CF * e ^ 3 = (CF * e ^ 2) * e := by ring
    rw [hrewrite, ← Nat.div_div_eq_div_mul]
    calc e * (J ^ 2 / (CF * e ^ 2) / e)
        ≤ J ^ 2 / (CF * e ^ 2) := Nat.mul_div_le _ _
      _ = (J ^ 2 / CF) / e ^ 2 := by rw [← Nat.div_div_eq_div_mul]
  have hsum_sq : ∀ Q L : ℕ, 1 ≤ L → ∑ e ∈ Finset.Icc 1 L, Q / e ^ 2 + Q / L ≤ 2 * Q := by
    intro Q L hL
    induction L with
    | zero => omega
    | succ k ih =>
      by_cases hk : 1 ≤ k
      · have ih' := ih hk
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hIcc, Finset.sum_insert hnotmem]
        have hstep : Q / (k + 1) ^ 2 + Q / (k + 1) ≤ Q / k := by
          have hle1 : Q / (k + 1) ^ 2 ≤ Q / (k * (k + 1)) :=
            Nat.div_le_div_left (by nlinarith) (by positivity)
          have hle2 : Q / (k * (k + 1)) + Q / (k + 1) ≤ Q / k := by
            have h1 : k * (k + 1) * (Q / (k * (k + 1))) ≤ Q := Nat.mul_div_le _ _
            have h2 : (k + 1) * (Q / (k + 1)) ≤ Q := Nat.mul_div_le _ _
            have hmul : k * (Q / (k * (k + 1)) + Q / (k + 1)) ≤ Q := by
              have h3 : k * (k + 1) * (Q / (k * (k + 1))) + k * (Q / (k + 1)) ≤
                  Q + k * (Q / (k + 1)) := Nat.add_le_add_right h1 _
              nlinarith
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)
          omega
        omega
      · have hk0 : k = 0 := by omega
        subst hk0
        simp; omega
  have hsum_D : ∑ e ∈ Finset.Icc 1 J, e * D e ≤ 2 * (J ^ 2 / CF) := by
    have h1 : ∑ e ∈ Finset.Icc 1 J, e * D e ≤ ∑ e ∈ Finset.Icc 1 J, (J ^ 2 / CF) / e ^ 2 :=
      Finset.sum_le_sum hterm
    have h2 := hsum_sq (J ^ 2 / CF) J (by omega)
    exact le_trans h1 (le_trans (Nat.le_add_right _ _) h2)
  have hG_sum_le : ∑ j ∈ G, 2 ^ (J - j) * (B0 j).card ≤
      ∑ j ∈ Finset.Ico (J / 2) J, 2 ^ (J - j) * (B0 j).card :=
    Finset.sum_le_sum_of_subset_of_nonneg hGsub (fun _ _ _ => Nat.zero_le _)
  have hex : ∃ j ∈ G, 32 * (B0 j).card < 2 ^ j := by
    by_contra hall
    push Not at hall
    have hG_lb : G.card * 2 ^ J ≤ 32 * ∑ j ∈ G, 2 ^ (J - j) * (B0 j).card := by
      calc G.card * 2 ^ J
          = ∑ _j ∈ G, 2 ^ J := by simp
        _ ≤ ∑ j ∈ G, 32 * (2 ^ (J - j) * (B0 j).card) := by
            apply Finset.sum_le_sum
            intro j hj
            have hj_lt : j < J := (Finset.mem_Ico.mp (hGsub hj)).2
            have h2J : 2 ^ J = 2 ^ (J - j) * 2 ^ j := by
              rw [← pow_add]; congr 1; omega
            have hbj := hall j hj
            rw [h2J]
            calc 2 ^ (J - j) * 2 ^ j
                ≤ 2 ^ (J - j) * (32 * (B0 j).card) := Nat.mul_le_mul_left _ hbj
              _ = 32 * (2 ^ (J - j) * (B0 j).card) := by ring
        _ = 32 * ∑ j ∈ G, 2 ^ (J - j) * (B0 j).card := by rw [Finset.mul_sum]
    have hmul_CF : CF * (J ^ 2 / CF) ≤ J ^ 2 := Nat.mul_div_le _ _
    have hlhs : 40000 * (3 * J * (J / 3)) * 2 ^ J ≤
        40000 * (8 * K * R * G.card * (J / 3)) * 2 ^ J := by
      have h1 : 3 * J * (J / 3) ≤ 8 * K * R * G.card * (J / 3) :=
        Nat.mul_le_mul_right _ hGcard
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
    have hmid : 40000 * (8 * K * R * G.card * (J / 3)) * 2 ^ J ≤
        40000 * (8 * K * R) * (32 * ((J / 3) * ∑ j ∈ G, 2 ^ (J - j) * (B0 j).card)) := by
      have h1 : G.card * 2 ^ J * (J / 3) ≤
          (32 * ∑ j ∈ G, 2 ^ (J - j) * (B0 j).card) * (J / 3) :=
        Nat.mul_le_mul_right _ hG_lb
      have h2 : 40000 * (8 * K * R) * (G.card * 2 ^ J * (J / 3)) ≤
          40000 * (8 * K * R) * ((32 * ∑ j ∈ G, 2 ^ (J - j) * (B0 j).card) * (J / 3)) :=
        Nat.mul_le_mul_left _ h1
      calc 40000 * (8 * K * R * G.card * (J / 3)) * 2 ^ J
          = 40000 * (8 * K * R) * (G.card * 2 ^ J * (J / 3)) := by ring
        _ ≤ 40000 * (8 * K * R) * ((32 * ∑ j ∈ G, 2 ^ (J - j) * (B0 j).card) * (J / 3)) := h2
        _ = 40000 * (8 * K * R) * (32 * ((J / 3) * ∑ j ∈ G, 2 ^ (J - j) * (B0 j).card)) := by ring
    have hrhs : 40000 * (8 * K * R) * (32 * ((J / 3) * ∑ j ∈ G, 2 ^ (J - j) * (B0 j).card)) ≤
        40000 * (8 * K * R) * (32 * (20 * 2 ^ J * (2 * (J ^ 2 / CF)))) := by
      have h1 : (J / 3) * ∑ j ∈ G, 2 ^ (J - j) * (B0 j).card ≤
          20 * 2 ^ J * (2 * (J ^ 2 / CF)) :=
        le_trans (Nat.mul_le_mul_left _ hG_sum_le)
          (le_trans havg (Nat.mul_le_mul_left _ hsum_D))
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    have htop' : 40000 * (8 * K * R) * (32 * (20 * 2 ^ J * (2 * (J ^ 2 / CF)))) ≤
        10240 * J ^ 2 * 2 ^ J := by
      have hrew : 40000 * (8 * K * R) * (32 * (20 * 2 ^ J * (2 * (J ^ 2 / CF)))) =
          10240 * (CF * (J ^ 2 / CF)) * 2 ^ J := by
        simp only [CF]; ring
      rw [hrew]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmul_CF)
    have hcomb : 40000 * (3 * J * (J / 3)) * 2 ^ J ≤ 10240 * J ^ 2 * 2 ^ J :=
      le_trans hlhs (le_trans hmid (le_trans hrhs htop'))
    have h2Jpos : 0 < 2 ^ J := Nat.pos_of_ne_zero (by positivity)
    have hcancel : 40000 * (3 * J * (J / 3)) ≤ 10240 * J ^ 2 :=
      Nat.le_of_mul_le_mul_right hcomb h2Jpos
    have hJ3 : J - 2 ≤ 3 * (J / 3) := by omega
    have hmulJ : J * (J - 2) ≤ J * (3 * (J / 3)) := Nat.mul_le_mul_left J hJ3
    have h3 : 3 * J * (J / 3) = J * (3 * (J / 3)) := by ring
    have hsub : J * (J - 2) + 2 * J = J ^ 2 := by
      zify [show 2 ≤ J by omega]; ring
    nlinarith
  rcases hex with ⟨j, hjG, hlt⟩
  have hjIco := hGsub hjG
  have hjM : M ≤ j := by
    have := (Finset.mem_Ico.mp hjIco).1
    omega
  refine ⟨j, hjM, hGapprox j hjG, ?_⟩
  intro B hB
  have hBsub : B ⊆ B0 j := by
    intro n hn
    exact Finset.mem_filter.mpr (hB n hn)
  have hle := Finset.card_le_card hBsub
  omega

private theorem c46_simultaneous_finite_and_crown_avoidance_plateaus
    (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) (N : ℕ) :
    let K := ∏ p ∈ F, (9 * p)
    let R := Nat.log 2 (4 * K) + 1
    let CF := 40000 * K * R
    ∃ n ≥ N, ∃ H ≥ 1, 64 * 64000 ^ 6 * H ^ 6 ≥ n ∧
      ∀ k ≤ H,
        (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + k), (Finset.Icc 1 (n + k)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + k)).lcm (fun x => x))).primeFactors =
        (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors ∧
        (∀ p ∈ F,
          p ∉ (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + k), (Finset.Icc 1 (n + k)).lcm (fun x => x) / i)
            ((Finset.Icc 1 (n + k)).lcm (fun x => x))).primeFactors) ∧
        ((Nat.gcd (∑ i ∈ Finset.Icc 1 (n + k), (Finset.Icc 1 (n + k)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + k)).lcm (fun x => x))).primeFactors.card) ^ 5 ≤
          25600 ^ 5 * (n + k) ^ 2 ∧
        ∀ p ∈ (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + k), (Finset.Icc 1 (n + k)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + k)).lcm (fun x => x))).primeFactors,
          (Nat.log 2 n) ^ 2 / (CF * (Nat.log p n) ^ 3) < n / p ^ (Nat.log p n) := by
  classical
  dsimp only
  set K := ∏ p ∈ F, (9 * p)
  set R := Nat.log 2 (4 * K) + 1
  set CF := 40000 * K * R
  let S : ℕ → Finset ℕ := fun m =>
    (Nat.gcd (∑ i ∈ Finset.Icc 1 m, (Finset.Icc 1 m).lcm (fun x => x) / i)
      ((Finset.Icc 1 m).lcm (fun x => x))).primeFactors
  let M : ℕ := max 180 (Nat.log 2 N + 10)
  have hM180 : 180 ≤ M := le_max_left _ _
  rcases c46_slice_crown_bad_set_lt_thirty_second F hF hM180 with ⟨j, hjM, happrox, hcrown⟩
  have hj180 : 180 ≤ j := le_trans hM180 hjM
  have hj30 : 30 ≤ j := by omega
  have h2j_eq : 2 ^ j = 8 * 2 ^ (j - 3) := by
    have : j = (j - 3) + 3 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have h2j2_eq : 2 ^ (j - 2) = 2 * 2 ^ (j - 3) := by
    have : j - 2 = (j - 3) + 1 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have h2j1_eq : 2 ^ (j + 1) = 16 * 2 ^ (j - 3) := by
    rw [pow_succ, h2j_eq]; ring
  let I : Finset ℕ := Finset.Ico (2 ^ j) (2 ^ (j + 1))
  let I_half : Finset ℕ := Finset.Ico (5 * 2 ^ (j - 2)) (11 * 2 ^ (j - 3))
  have hIhalf_sub : I_half ⊆ I := by
    intro x hx
    have h1 := (Finset.mem_Ico.mp hx).1
    have h2 := (Finset.mem_Ico.mp hx).2
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hIhalf_card : I_half.card = 2 ^ (j - 3) := by
    simp only [I_half, Nat.card_Ico]
    omega
  let B_crown : Finset ℕ := I_half.filter (fun n =>
    ∃ p ∈ S n, n / p ^ (Nat.log p n) ≤ (Nat.log 2 n) ^ 2 / (CF * (Nat.log p n) ^ 3))
  have hcrown_card : 4 * B_crown.card < 2 ^ (j - 3) := by
    have h32 : 32 * B_crown.card < 2 ^ j := by
      apply hcrown B_crown
      intro n hn
      have hf := Finset.mem_filter.mp hn
      exact ⟨hIhalf_sub hf.1, hf.2⟩
    omega
  let B_omega : Finset ℕ := I_half.filter (fun n => 25600 * 2 ^ (2 * (j / 5)) < (S n).card)
  have homega_card : 4 * B_omega.card ≤ 2 ^ (j - 3) := by
    have hsum_le : ∑ n ∈ B_omega, (S n).card ≤ 800 * 2 ^ (j + 2 * (j / 5)) := by
      have hsub : B_omega ⊆ I := Finset.Subset.trans (Finset.filter_subset _ _) hIhalf_sub
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
        (c15_dyadic_sum_omega_gcd_two_fifths_le hj30)
    have hlb : B_omega.card * (25600 * 2 ^ (2 * (j / 5))) ≤ ∑ n ∈ B_omega, (S n).card := by
      calc B_omega.card * (25600 * 2 ^ (2 * (j / 5)))
          = ∑ _n ∈ B_omega, 25600 * 2 ^ (2 * (j / 5)) := by simp
        _ ≤ ∑ n ∈ B_omega, (S n).card := by
            apply Finset.sum_le_sum
            intro n hn
            have := (Finset.mem_filter.mp hn).2
            omega
    have hrew : 800 * 2 ^ (j + 2 * (j / 5)) = 2 ^ j * (800 * 2 ^ (2 * (j / 5))) := by
      rw [pow_add]; ring
    have hpos : 0 < 800 * 2 ^ (2 * (j / 5)) := by positivity
    have hmul : (32 * B_omega.card) * (800 * 2 ^ (2 * (j / 5))) ≤
        2 ^ j * (800 * 2 ^ (2 * (j / 5))) := by
      have : (32 * B_omega.card) * (800 * 2 ^ (2 * (j / 5))) =
          B_omega.card * (25600 * 2 ^ (2 * (j / 5))) := by ring
      rw [this, ← hrew]
      exact le_trans hlb hsum_le
    have h32 : 32 * B_omega.card ≤ 2 ^ j := Nat.le_of_mul_le_mul_right hmul hpos
    omega
  let H : ℕ := 2 ^ (j / 6) / 32000
  have hH_ge : 1 ≤ H := by
    have h15 : 2 ^ 15 ≤ 2 ^ (j / 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h32768 : (2 : ℕ) ^ 15 = 32768 := by norm_num
    omega
  have hH_lt_half : H < 2 ^ (j - 3) := by
    have h1 : H ≤ 2 ^ (j / 6) := Nat.div_le_self _ _
    have h2 : 2 ^ (j / 6) < 2 ^ (j - 3) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hH_le_pow : H ≤ 2 ^ j := by omega
  let B_break : Finset ℕ := I_half.filter (fun n => ∃ k ∈ Finset.range H, S (n + k) ≠ S (n + k + 1))
  have hbreak_card : 4 * B_break.card ≤ 2 ^ (j - 3) := by
    have hstep_le : B_break.card ≤
        ∑ n ∈ I, ∑ k ∈ Finset.range H, (symmDiff (S (n + k)) (S (n + k + 1))).card := by
      calc B_break.card
          = ∑ _n ∈ B_break, 1 := by simp
        _ ≤ ∑ n ∈ B_break, ∑ k ∈ Finset.range H, (symmDiff (S (n + k)) (S (n + k + 1))).card := by
            apply Finset.sum_le_sum
            intro n hn
            rcases (Finset.mem_filter.mp hn).2 with ⟨k, hk, hne⟩
            have hpos : 1 ≤ (symmDiff (S (n + k)) (S (n + k + 1))).card := by
              have hne_empty : symmDiff (S (n + k)) (S (n + k + 1)) ≠ ∅ := by
                intro hemp
                exact hne (symmDiff_eq_bot.mp hemp)
              exact Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne_empty)
            have hle : (symmDiff (S (n + k)) (S (n + k + 1))).card ≤
                ∑ m ∈ Finset.range H, (symmDiff (S (n + m)) (S (n + m + 1))).card :=
              Finset.single_le_sum
                (f := fun m => (symmDiff (S (n + m)) (S (n + m + 1))).card)
                (fun _ _ => Nat.zero_le _) hk
            exact le_trans hpos hle
        _ ≤ ∑ n ∈ I, ∑ k ∈ Finset.range H, (symmDiff (S (n + k)) (S (n + k + 1))).card := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Subset.trans (Finset.filter_subset _ _) hIhalf_sub)
            intro _ _ _; exact Nat.zero_le _
    have hswap :
        ∑ n ∈ I, ∑ k ∈ Finset.range H, (symmDiff (S (n + k)) (S (n + k + 1))).card ≤
        H * ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 2)), (symmDiff (S m) (S (m + 1))).card := by
      rw [Finset.sum_comm]
      calc ∑ k ∈ Finset.range H, ∑ n ∈ I, (symmDiff (S (n + k)) (S (n + k + 1))).card
          ≤ ∑ _k ∈ Finset.range H, ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 2)),
              (symmDiff (S m) (S (m + 1))).card := by
            apply Finset.sum_le_sum
            intro k hk
            have hk_lt : k < H := Finset.mem_range.mp hk
            have hinj : ∑ n ∈ I, (symmDiff (S (n + k)) (S (n + k + 1))).card =
                ∑ m ∈ I.image (fun n => n + k), (symmDiff (S m) (S (m + 1))).card := by
              rw [Finset.sum_image]
              intro a _ b _ hab
              exact Nat.add_right_cancel hab
            rw [hinj]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro m hm
              rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
              have hn_lo : 2 ^ j ≤ n := (Finset.mem_Ico.mp hn).1
              have hn_hi : n < 2 ^ (j + 1) := (Finset.mem_Ico.mp hn).2
              have h2j2 : 2 ^ (j + 1) + 2 ^ j ≤ 2 ^ (j + 2) := by
                have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
                have : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
                omega
              exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro _ _ _; exact Nat.zero_le _
        _ = H * ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 2)), (symmDiff (S m) (S (m + 1))).card := by
            simp
    have hsplit :
        ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 2)), (symmDiff (S m) (S (m + 1))).card =
        ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (symmDiff (S m) (S (m + 1))).card +
        ∑ m ∈ Finset.Ico (2 ^ (j + 1)) (2 ^ (j + 2)), (symmDiff (S m) (S (m + 1))).card := by
      have hle1 : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle2 : 2 ^ (j + 1) ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact (Finset.sum_Ico_consecutive _ hle1 hle2).symm
    have hv1 : ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (symmDiff (S m) (S (m + 1))).card ≤
        302 * 2 ^ (j - j / 6) := c22_dyadic_variation_five_sixths_le hj30
    have hv2 : ∑ m ∈ Finset.Ico (2 ^ (j + 1)) (2 ^ (j + 2)), (symmDiff (S m) (S (m + 1))).card ≤
        604 * 2 ^ (j - j / 6) := by
      have hraw := c22_dyadic_variation_five_sixths_le (j := j + 1) (by omega)
      have hexp : j + 1 - (j + 1) / 6 ≤ (j - j / 6) + 1 := by omega
      have hpow_le : 2 ^ (j + 1 - (j + 1) / 6) ≤ 2 * 2 ^ (j - j / 6) := by
        calc 2 ^ (j + 1 - (j + 1) / 6)
            ≤ 2 ^ ((j - j / 6) + 1) := Nat.pow_le_pow_right (by norm_num) hexp
          _ = 2 * 2 ^ (j - j / 6) := by ring
      calc ∑ m ∈ Finset.Ico (2 ^ (j + 1)) (2 ^ (j + 2)), (symmDiff (S m) (S (m + 1))).card
          ≤ 302 * 2 ^ (j + 1 - (j + 1) / 6) := hraw
        _ ≤ 302 * (2 * 2 ^ (j - j / 6)) := Nat.mul_le_mul_left 302 hpow_le
        _ = 604 * 2 ^ (j - j / 6) := by ring
    have hv_tot : ∑ m ∈ Finset.Ico (2 ^ j) (2 ^ (j + 2)), (symmDiff (S m) (S (m + 1))).card ≤
        906 * 2 ^ (j - j / 6) := by omega
    have hHmul : 32000 * H ≤ 2 ^ (j / 6) := Nat.mul_div_le _ _
    have hdiv_add : j / 6 + (j - j / 6) = j := by omega
    have h32 : 32 * B_break.card ≤ 2 ^ j := by
      calc 32 * B_break.card
          ≤ 32 * (H * (906 * 2 ^ (j - j / 6))) := by
            exact Nat.mul_le_mul_left 32 (le_trans hstep_le (le_trans hswap (Nat.mul_le_mul_left H hv_tot)))
        _ = (28992 * H) * 2 ^ (j - j / 6) := by ring
        _ ≤ (32000 * H) * 2 ^ (j - j / 6) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 ^ (j / 6) * 2 ^ (j - j / 6) := Nat.mul_le_mul_right _ hHmul
        _ = 2 ^ j := by rw [← pow_add, hdiv_add]
    omega
  let B_all : Finset ℕ := B_crown ∪ (B_omega ∪ B_break)
  have hBall_lt : B_all.card < I_half.card := by
    have hu1 : B_all.card ≤ B_crown.card + (B_omega ∪ B_break).card := Finset.card_union_le _ _
    have hu2 : (B_omega ∪ B_break).card ≤ B_omega.card + B_break.card := Finset.card_union_le _ _
    omega
  have hne : (I_half \ B_all).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : I_half ⊆ B_all := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  rcases hne with ⟨n, hn_sdiff⟩
  have hn_half : n ∈ I_half := (Finset.mem_sdiff.mp hn_sdiff).1
  have hn_not_all : n ∉ B_all := (Finset.mem_sdiff.mp hn_sdiff).2
  have hn_I : n ∈ I := hIhalf_sub hn_half
  have hn_lo : 2 ^ j ≤ n := (Finset.mem_Ico.mp hn_I).1
  have hn_hi : n < 2 ^ (j + 1) := (Finset.mem_Ico.mp hn_I).2
  have hn_half_lo : 5 * 2 ^ (j - 2) ≤ n := (Finset.mem_Ico.mp hn_half).1
  have hn_half_hi : n < 11 * 2 ^ (j - 3) := (Finset.mem_Ico.mp hn_half).2
  have hn_not_crown : n ∉ B_crown := fun h => hn_not_all (Finset.mem_union_left _ h)
  have hn_not_omega : n ∉ B_omega := fun h =>
    hn_not_all (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hn_not_break : n ∉ B_break := fun h =>
    hn_not_all (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hn_ge_N : N ≤ n := by
    have hNlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hpow_le : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ j :=
      Nat.pow_le_pow_right (by norm_num) (by have := le_max_right 180 (Nat.log 2 N + 10); omega)
    omega
  have hH_bound : 64 * 64000 ^ 6 * H ^ 6 ≥ n := by
    have hrem : 2 ^ (j / 6) ≤ 64000 * H := by omega
    have hexp : j + 1 ≤ 6 + 6 * (j / 6) := by omega
    calc n ≤ 2 ^ (j + 1) := le_of_lt hn_hi
      _ ≤ 2 ^ (6 + 6 * (j / 6)) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = 64 * (2 ^ (j / 6)) ^ 6 := by
          rw [pow_add, mul_comm 6 (j / 6), pow_mul]
          have h26 : (2 : ℕ) ^ 6 = 64 := by norm_num
          rw [h26]
      _ ≤ 64 * (64000 * H) ^ 6 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hrem 6)
      _ = 64 * 64000 ^ 6 * H ^ 6 := by rw [mul_pow, ← mul_assoc]
  have hS_const : ∀ k ≤ H, S (n + k) = S n := by
    apply c21_eq_of_forall_range_step_eq S n H
    intro k hk
    by_contra hne_step
    exact hn_not_break (Finset.mem_filter.mpr ⟨hn_half, k, Finset.mem_range.mpr hk, hne_step⟩)
  have homega_n : ((S n).card) ^ 5 ≤ 25600 ^ 5 * n ^ 2 := by
    have hcard_le : (S n).card ≤ 25600 * 2 ^ (2 * (j / 5)) := by
      by_contra hgt
      push Not at hgt
      exact hn_not_omega (Finset.mem_filter.mpr ⟨hn_half, hgt⟩)
    calc ((S n).card) ^ 5
        ≤ (25600 * 2 ^ (2 * (j / 5))) ^ 5 := Nat.pow_le_pow_left hcard_le 5
      _ = 25600 ^ 5 * (2 ^ (2 * (j / 5))) ^ 5 := by rw [mul_pow]
      _ = 25600 ^ 5 * 2 ^ (2 * (j / 5) * 5) := by rw [← pow_mul]
      _ ≤ 25600 ^ 5 * 2 ^ (2 * j) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 25600 ^ 5 * (2 ^ j) ^ 2 := by rw [mul_comm 2 j, pow_mul]
      _ ≤ 25600 ^ 5 * n ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_lo 2)
  have hcrown_n : ∀ p ∈ S n,
      (Nat.log 2 n) ^ 2 / (CF * (Nat.log p n) ^ 3) < n / p ^ (Nat.log p n) := by
    intro p hp
    by_contra hle
    push Not at hle
    exact hn_not_crown (Finset.mem_filter.mpr ⟨hn_half, p, hp, hle⟩)
  refine ⟨n, hn_ge_N, H, hH_ge, hH_bound, ?_⟩
  intro k hk
  change S (n + k) = S n ∧ (∀ p ∈ F, p ∉ S (n + k)) ∧
    ((S (n + k)).card) ^ 5 ≤ 25600 ^ 5 * (n + k) ^ 2 ∧
    ∀ p ∈ S (n + k), (Nat.log 2 n) ^ 2 / (CF * (Nat.log p n) ^ 3) < n / p ^ (Nat.log p n)
  have hSk : S (n + k) = S n := hS_const k hk
  refine ⟨hSk, ?_, ?_, ?_⟩
  · intro p hpF
    rcases happrox p hpF with ⟨e, hlo, hhi⟩
    have hnk_slice : n + k ∈ Finset.Ico (5 * 2 ^ (j - 2)) (6 * 2 ^ (j - 2)) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact (c25_toy_prime_pow_slice_avoidance (by omega) (hF p hpF) hnk_slice hlo hhi).2.2
  · rw [hSk]
    exact le_trans homega_n (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_right n k) 2))
  · rw [hSk]
    exact hcrown_n

private theorem c46_gcd_prime_pow_eq_div {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ((∑ i ∈ Finset.Icc 1 (p ^ e), ((Finset.Icc 1 (p ^ e)).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 (p ^ e)).lcm fun x => x)) =
    ((∑ i ∈ Finset.Icc 1 (p ^ e - 1), ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x)) /
    p ^ (padicValNat p
      ((∑ i ∈ Finset.Icc 1 (p ^ e - 1), ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x))) :=
  Nat.eq_div_of_mul_eq_left (pow_ne_zero _ hp.ne_zero) (c45_gcd_prime_pow_strip hp he)


theorem dyadic_sum_omega_gcd_two_fifths_le {j : ℕ} (hj : 30 ≤ j) :
    ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.card
      ≤ 800 * 2 ^ (j + 2 * (j / 5)) :=
  c15_dyadic_sum_omega_gcd_two_fifths_le hj

theorem support_total_variation_five_sixths (X : ℕ) :
    (∑ n ∈ Finset.Ico 1 X,
      (symmDiff
        (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors
        (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + 1), (Finset.Icc 1 (n + 1)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + 1)).lcm (fun x => x))).primeFactors).card) ^ 6
      ≤ 906 ^ 6 * 1024 * X ^ 5 :=
  c22_support_total_variation_five_sixths X

theorem infinitely_many_rigid_low_omega_plateaus (N : ℕ) :
    ∃ n ≥ N, 1 ≤ n ∧ ∃ H ≥ 1,
      64 * 32000 ^ 6 * H ^ 6 ≥ n ∧
      ∀ k ≤ H,
        (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + k), (Finset.Icc 1 (n + k)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + k)).lcm (fun x => x))).primeFactors =
        (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors ∧
        ((Nat.gcd (∑ i ∈ Finset.Icc 1 (n + k), (Finset.Icc 1 (n + k)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + k)).lcm (fun x => x))).primeFactors.card) ^ 5
          ≤ 3200 ^ 5 * (n + k) ^ 2 := by
  rcases c22_infinitely_many_rigid_low_omega_plateaus (max N 1) with ⟨n, hn, H, hH, hbd, hprop⟩
  exact ⟨n, le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn, H, hH, hbd, hprop⟩

theorem prime_sq_dvd_harmA_iff_two_digits {p n : ℕ} (hp : p.Prime) (hodd : 3 ≤ p)
    (hn : p ^ 2 ≤ n) :
    let e := Nat.log p n
    let d_e := n / p ^ e
    let d_1 := (n % p ^ e) / p ^ (e - 1)
    p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i) ↔
    p ^ 2 ∣ ((∑ i ∈ Finset.Icc 1 d_e, (Finset.Icc 1 d_e).lcm (fun x => x) / i) *
              (Finset.Icc 1 d_1).lcm (fun x => x) +
            p * (Finset.Icc 1 d_e).lcm (fun x => x) *
              (∑ i ∈ Finset.Icc 1 d_1, (Finset.Icc 1 d_1).lcm (fun x => x) / i)) :=
  c29_prime_sq_dvd_harmA_iff_two_digits hp hodd hn

theorem dyadic_sum_omega_sq_gcd_two_ninths_le {j : ℕ} (hj : 36 ≤ j) :
    ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      (((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter (fun p =>
          p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 n).lcm fun x => x))).card
    ≤ 8192 * 2 ^ (j + 2 * (j / 9)) :=
  c35_dyadic_sum_omega_sq_gcd_two_ninths_le hj

theorem infinitely_many_sq_primes_ge_five_dvd_gcd (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Prime ∧ 5 ≤ p) (N : ℕ) :
    ∃ n ≥ N, 1 ≤ n ∧ ∀ p ∈ F, p ^ 2 ∣
      (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm (fun x => x)) := by
  rcases c37_infinitely_many_sq_primes_ge_five_dvd_gcd F hF (max N 1) with ⟨n, hn, hprop⟩
  exact ⟨n, le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn, hprop⟩

theorem sq_support_total_variation_le (X : ℕ) :
    (∑ n ∈ Finset.Ico 1 X,
      (symmDiff
        (((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter
            (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
              ((Finset.Icc 1 n).lcm fun x => x)))
        (((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 (n + 1)).lcm fun x => x)).primeFactors.filter
            (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
              ((Finset.Icc 1 (n + 1)).lcm fun x => x)))).card) ^ 33
      ≤ (2 ^ 82) ^ 33 * X ^ 26 :=
  c39_sq_support_total_variation_le X

theorem infinitely_many_frozen_sq_support_plateaus (N : ℕ) :
    ∃ n ≥ N, 1 ≤ n ∧ ∃ H : ℕ, 1 ≤ H ∧ n ^ 7 ≤ (2 ^ 19 * H) ^ 33 ∧
      ∀ k ≤ H,
        (((∑ i ∈ Finset.Icc 1 (n + k), ((Finset.Icc 1 (n + k)).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 (n + k)).lcm fun x => x)).primeFactors.filter
          (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 (n + k), ((Finset.Icc 1 (n + k)).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 (n + k)).lcm fun x => x))) =
        (((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter
          (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 n).lcm fun x => x))) ∧
        ((((∑ i ∈ Finset.Icc 1 (n + k), ((Finset.Icc 1 (n + k)).lcm fun x => x) / i).gcd
          ((Finset.Icc 1 (n + k)).lcm fun x => x)).primeFactors.filter
          (fun p => p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 (n + k), ((Finset.Icc 1 (n + k)).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 (n + k)).lcm fun x => x))).card) ^ 9 ≤ 32768 ^ 9 * (n + k) ^ 2 := by
  rcases c41_infinitely_many_frozen_sq_support_plateaus (max N 1) with ⟨n, hn, H, hH, hbd, hprop⟩
  exact ⟨n, le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn, H, hH, hbd, hprop⟩

theorem simultaneous_finite_and_crown_avoidance_plateaus
    (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) (N : ℕ) :
    let K := ∏ p ∈ F, (9 * p)
    let R := Nat.log 2 (4 * K) + 1
    let CF := 40000 * K * R
    ∃ n ≥ N, 1 ≤ n ∧ ∃ H ≥ 1, 64 * 64000 ^ 6 * H ^ 6 ≥ n ∧
      ∀ k ≤ H,
        (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + k), (Finset.Icc 1 (n + k)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + k)).lcm (fun x => x))).primeFactors =
        (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors ∧
        (∀ p ∈ F,
          p ∉ (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + k), (Finset.Icc 1 (n + k)).lcm (fun x => x) / i)
            ((Finset.Icc 1 (n + k)).lcm (fun x => x))).primeFactors) ∧
        ((Nat.gcd (∑ i ∈ Finset.Icc 1 (n + k), (Finset.Icc 1 (n + k)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + k)).lcm (fun x => x))).primeFactors.card) ^ 5 ≤
          25600 ^ 5 * (n + k) ^ 2 ∧
        ∀ p ∈ (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + k), (Finset.Icc 1 (n + k)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + k)).lcm (fun x => x))).primeFactors,
          (Nat.log 2 n) ^ 2 / (CF * (Nat.log p n) ^ 3) < n / p ^ (Nat.log p n) := by
  rcases c46_simultaneous_finite_and_crown_avoidance_plateaus F hF (max N 1) with ⟨n, hn, H, hH, hbd, hprop⟩
  exact ⟨n, le_trans (le_max_left _ _) hn, le_trans (le_max_right _ _) hn, H, hH, hbd, hprop⟩

theorem card_symmDiff_rpow_support_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (symmDiff
      (((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter (fun p =>
          p ^ r ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 n).lcm fun x => x)))
      (((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (n + 1)).lcm fun x => x)).primeFactors.filter (fun p =>
          p ^ r ∣ (∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 (n + 1)).lcm fun x => x)))).card ≤ r :=
  c43_card_symmDiff_rpow_support_le hn hr

theorem padicValNat_gcd_jump_rigidity {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hne : padicValNat p
      ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)) ≠
      padicValNat p
      ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (n + 1)).lcm fun x => x))) :
    p ∣ n + 1 ∧
      Nat.log p (n + 1) ≤
        min (padicValNat p
          ((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 n).lcm fun x => x)))
          (padicValNat p
          ((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 (n + 1)).lcm fun x => x))) +
        padicValNat p (n + 1) :=
  c44_padicValNat_gcd_jump_rigidity hn hp hne

theorem lcm_div_gcd_Ioc_dvd {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.lcm
      ((∑ i ∈ Finset.Icc 1 a, ((Finset.Icc 1 a).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 a).lcm fun x => x))
      ((∑ i ∈ Finset.Icc 1 b, ((Finset.Icc 1 b).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 b).lcm fun x => x)) /
    Nat.gcd
      ((∑ i ∈ Finset.Icc 1 a, ((Finset.Icc 1 a).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 a).lcm fun x => x))
      ((∑ i ∈ Finset.Icc 1 b, ((Finset.Icc 1 b).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 b).lcm fun x => x)) ∣
    ∏ m ∈ Finset.Ioc a b, m :=
  c45_lcm_div_gcd_Ioc_dvd ha hab

theorem gcd_prime_pow_eq_div {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ((∑ i ∈ Finset.Icc 1 (p ^ e), ((Finset.Icc 1 (p ^ e)).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 (p ^ e)).lcm fun x => x)) =
    ((∑ i ∈ Finset.Icc 1 (p ^ e - 1), ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x)) /
    p ^ (padicValNat p
      ((∑ i ∈ Finset.Icc 1 (p ^ e - 1), ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x))) :=
  c46_gcd_prime_pow_eq_div hp he

theorem coprime_boundary_dominant_prime_pow {n : ℕ} (hn : 1 ≤ n)
    (hcross : ¬ (Nat.Coprime
        (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i)
        ((Finset.Icc 1 n).lcm fun x => x) ↔
      Nat.Coprime
        (∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i)
        ((Finset.Icc 1 (n + 1)).lcm fun x => x))) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ n + 1 ∧ p ^ (Nat.log p (n + 1)) ∣ n + 1 :=
  c45_coprime_boundary_dominant_prime_pow hn hcross

end Erdos291
