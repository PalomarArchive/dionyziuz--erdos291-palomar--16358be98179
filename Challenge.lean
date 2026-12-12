module

public import Mathlib

public section

/-!
# Power-Saving Support Bounds, Total Variation, Frozen Plateaus, and Exact $p$-Adic Rigidity for Erdős Problem #291

This file states fourteen headline partial theorems toward Erdős Problem #291 (Part (i);
Erdős–Graham 1980, p. 36) using **only standard Mathlib primitives** (zero custom definitions).

## Mathematical context and scope
For `n ≥ 1`, let `L_n = lcm(1, ..., n)` and write the `n`-th harmonic number as
`H_n = ∑_{k=1}^n 1/k = a_n / L_n`, where `a_n = ∑_{k=1}^n L_n / k`. Set `g_n = gcd(a_n, L_n)`.
Erdős Problem #291 asks whether `g_n = 1` infinitely often (Part (i), open) and whether `g_n > 1`
infinitely often (Part (ii), known; cf. Shiu 2016, Wu–Chen 2018).

**This submission does NOT resolve Erdős Problem #291 Part (i).** It establishes fourteen
machine-verified theorems across four complementary regimes governing the prime-factor support
`S(n) = primeFactors(g_n)`, the squareful support `S_2(n) = {p ∈ S(n) : p^2 ∣ g_n}`, the higher
prime-power supports `S_r(n) = {p ∈ S(n) : p^r ∣ g_n}`, and the exact `p`-adic valuations `v_p(g_n)`:

1. **Power-saving average prime-factor and squareful-support bounds (Theorems 1.3(a), 1.4(a)–(c)):**
   - `dyadic_sum_omega_gcd_two_fifths_le`: For all `j ≥ 30`, `∑_{n ∈ [2^j, 2^{j+1})} ω(g_n) ≤ 800 · 2^{j + 2⌊j/5⌋}`.
   - `prime_sq_dvd_harmA_iff_two_digits`: For every odd prime `p ≥ 3` and `n ≥ p^2`, exact integral two-digit base-`p` characterization of `p^2 ∣ a_n` (with `a_0 = 0, L_0 = 1`; integral form of Eswarathasan–Levine 1991 / Boyd 1994).
   - `dyadic_sum_omega_sq_gcd_two_ninths_le`: For all `j ≥ 36`, `∑_{n ∈ [2^j, 2^{j+1})} ω_2(g_n) ≤ 8192 · 2^{j + 2⌊j/9⌋}`.
   - `infinitely_many_sq_primes_ge_five_dvd_gcd`: For every finite set `F` of primes `p ≥ 5` and `N : ℕ`, there exists `n ≥ N` (`1 ≤ n`) with `p^2 ∣ g_n` for all `p ∈ F` (`|F| = 1` classical via Wolstenholme 1862 / Eswarathasan–Levine 1991 / Boyd 1994; simultaneous `|F| ≥ 2` without log-independence).
2. **Quantitative support total variation and polynomial-length frozen plateaus (Theorems 1.3(b)–(c), 1.4(d)–(e)):**
   - `support_total_variation_five_sixths`: For all `X : ℕ`, `(∑_{1 ≤ n < X} #(S(n) ∆ S(n+1)))^6 ≤ 906^6 · 1024 · X^5`.
   - `infinitely_many_rigid_low_omega_plateaus`: For all `N : ℕ`, infinitely many frozen-support plateaus `[n, n+H]` (`n ≥ N`, `1 ≤ n`, `H ≥ 1`, `64 · 32000^6 · H^6 ≥ n`) with `S(n+k) = S(n)` and `ω(g_{n+k})^5 ≤ 3200^5 (n+k)^2` for all `k ≤ H`.
   - `sq_support_total_variation_le`: For all `X : ℕ`, `(∑_{1 ≤ n < X} #(S_2(n) ∆ S_2(n+1)))^33 ≤ (2^82)^33 · X^26`.
   - `infinitely_many_frozen_sq_support_plateaus`: For all `N : ℕ`, infinitely many frozen-`S_2` plateaus `[n, n+H]` (`n ≥ N`, `1 ≤ n`, `H ≥ 1`, `n^7 ≤ (2^19 · H)^33`) with `S_2(n+k) = S_2(n)` and `ω_2(g_{n+k})^9 ≤ 32768^9 (n+k)^2` for all `k ≤ H`.
3. **Simultaneous finite-prime and all-exponent crown-avoidance plateaus (Theorem 1.5):**
   - `simultaneous_finite_and_crown_avoidance_plateaus`: For every finite prime set `F` and `N : ℕ` (with `K = ∏_{p ∈ F} 9p`, `R = Nat.log 2 (4K) + 1`, `C_F = 40000 K R`), there exist `n ≥ N` (`1 ≤ n`) and `H ≥ 1` with `64 · 64000^6 · H^6 ≥ n` such that for all `k ≤ H`, `S(n+k) = S(n)`, `F ∩ S(n+k) = ∅`, `ω(g_{n+k})^5 ≤ 25600^5 (n+k)^2`, and every `p ∈ S(n+k)` satisfies `⌊(Nat.log 2 n)^2 / (C_F · (Nat.log p n)^3)⌋ < ⌊n / p^{Nat.log p n}⌋`. (Finite-prime avoidance alone follows from Sanna 2016 / Wu–Chen 2017–2018; novelty is simultaneous crown avoidance and `n^{1/6}`-long frozen plateaus.)
4. **Exact universal `r`-Lipschitz, `p`-adic valuation-jump, multiplicative interval, and prime-power stripping laws (Theorem 1.2(a)–(e)):**
   - `card_symmDiff_rpow_support_le`: For all `n ≥ 1` and `r ≥ 1`, `#(S_r(n) ∆ S_r(n+1)) ≤ r`.
   - `padicValNat_gcd_jump_rigidity`: For all `n ≥ 1` and prime `p`, `v_p(g_n) ≠ v_p(g_{n+1})` forces `p ∣ n + 1` and `Nat.log p (n + 1) ≤ min(v_p(g_n), v_p(g_{n+1})) + v_p(n + 1)`.
   - `lcm_div_gcd_Ioc_dvd`: For all `1 ≤ a ≤ b`, `lcm(g_a, g_b) / gcd(g_a, g_b) ∣ ∏_{m ∈ (a, b]} m`.
   - `gcd_prime_pow_eq_div`: For every prime `p` and `e ≥ 1`, `g_{p^e} = g_{p^e - 1} / p^{v_p(g_{p^e - 1})}`.
   - `coprime_boundary_dominant_prime_pow`: For all `n ≥ 1`, any step changing `Nat.Coprime a_n L_n` forces an odd prime `p ≥ 3` with `p ∣ n + 1` and `p^{Nat.log p (n + 1)} ∣ n + 1`.

All fourteen theorems are stated directly in Mathlib primitives (`Finset.Icc`, `Finset.lcm`,
`Nat.gcd`, `Nat.primeFactors`, `symmDiff`, `padicValNat`, `Nat.log`, `Nat.Coprime`) with zero
custom definitions. Note that Steinerberger's single-prime criterion `p ∣ g_n ↔ p ∣ num(H_{⌊n/p^k⌋})`
(previously formalized on Palomar by A. Wilms, `PALOMAR-2026-11-28-000053`) is kept private in
`Solution.lean` and is NOT listed as a compared headline theorem here.
-/

namespace Erdos291

/-- **Theorem 1 (Dyadic `2/5` power-saving average `ω(g_n)` bound):**
For every `j ≥ 30`, the dyadic sum of the number of distinct prime factors `ω(g_n)` over
`n ∈ [2^j, 2^{j+1})` satisfies `∑ ω(g_n) ≤ 800 · 2^{j + 2⌊j/5⌋}`. -/
theorem dyadic_sum_omega_gcd_two_fifths_le {j : ℕ} (hj : 30 ≤ j) :
    ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
        ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors.card
      ≤ 800 * 2 ^ (j + 2 * (j / 5)) := by
  sorry

/-- **Theorem 2 (Support total variation `V(X) ≪ X^{5/6}`):**
For every `X : ℕ`, the cumulative support total variation
`V(X) = ∑_{1 ≤ n < X} #(S(n) ∆ S(n+1))` satisfies `V(X)^6 ≤ 906^6 · 1024 · X^5`. -/
theorem support_total_variation_five_sixths (X : ℕ) :
    (∑ n ∈ Finset.Ico 1 X,
      (symmDiff
        (Nat.gcd (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i)
          ((Finset.Icc 1 n).lcm (fun x => x))).primeFactors
        (Nat.gcd (∑ i ∈ Finset.Icc 1 (n + 1), (Finset.Icc 1 (n + 1)).lcm (fun x => x) / i)
          ((Finset.Icc 1 (n + 1)).lcm (fun x => x))).primeFactors).card) ^ 6
      ≤ 906 ^ 6 * 1024 * X ^ 5 := by
  sorry

/-- **Theorem 3 (Infinitely many `n^{1/6}`-long frozen low-`ω` plateaus):**
For every `N : ℕ`, there exist `n ≥ N` and `H ≥ 1` with `64 · 32000^6 · H^6 ≥ n` such that
for all `k ≤ H`, `S(n + k) = S(n)` and `ω(g_{n+k})^5 ≤ 3200^5 · (n + k)^2`. -/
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
  sorry

/-- **Theorem 4 (Exact two-digit base-`p` criterion for `p^2 ∣ a_n`):**
For every odd prime `p ≥ 3` and every `n ≥ p^2`, letting `e = Nat.log p n`, `d_e = n / p^e`, and
`d_1 = (n % p^e) / p^{e-1}` be the top two base-`p` digits of `n`, `p^2 ∣ a_n` holds if and only
if `p^2 ∣ a_{d_e} · L_{d_1} + p · L_{d_e} · a_{d_1}`. -/
theorem prime_sq_dvd_harmA_iff_two_digits {p n : ℕ} (hp : p.Prime) (hodd : 3 ≤ p)
    (hn : p ^ 2 ≤ n) :
    let e := Nat.log p n
    let d_e := n / p ^ e
    let d_1 := (n % p ^ e) / p ^ (e - 1)
    p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i) ↔
    p ^ 2 ∣ ((∑ i ∈ Finset.Icc 1 d_e, (Finset.Icc 1 d_e).lcm (fun x => x) / i) *
              (Finset.Icc 1 d_1).lcm (fun x => x) +
            p * (Finset.Icc 1 d_e).lcm (fun x => x) *
              (∑ i ∈ Finset.Icc 1 d_1, (Finset.Icc 1 d_1).lcm (fun x => x) / i)) := by
  sorry

/-- **Theorem 5 (Dyadic `2/9` power-saving average squareful-support bound `ω_2(g_n)`):**
For every `j ≥ 36`, the dyadic sum of `ω_2(g_n) = #{p prime : p^2 ∣ g_n}` over
`n ∈ [2^j, 2^{j+1})` satisfies `∑ ω_2(g_n) ≤ 8192 · 2^{j + 2⌊j/9⌋}`. -/
theorem dyadic_sum_omega_sq_gcd_two_ninths_le {j : ℕ} (hj : 36 ≤ j) :
    ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
      (((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter (fun p =>
          p ^ 2 ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 n).lcm fun x => x))).card
    ≤ 8192 * 2 ^ (j + 2 * (j / 9)) := by
  sorry

/-- **Theorem 6 (Unbounded squareful support `ω_2(g_n)` via Wolstenholme):**
For every finite set `F` of primes `p ≥ 5` and every `N : ℕ`, there exists `n ≥ N` such that
`p^2 ∣ g_n` for all `p ∈ F`. -/
theorem infinitely_many_sq_primes_ge_five_dvd_gcd (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Prime ∧ 5 ≤ p) (N : ℕ) :
    ∃ n ≥ N, 1 ≤ n ∧ ∀ p ∈ F, p ^ 2 ∣
      (∑ i ∈ Finset.Icc 1 n, (Finset.Icc 1 n).lcm (fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm (fun x => x)) := by
  sorry

/-- **Theorem 7 (Squareful-support total variation `V_2(X) ≪ X^{26/33}`):**
For every `X : ℕ`, the cumulative squareful-support total variation
`V_2(X) = ∑_{1 ≤ n < X} #(S_2(n) ∆ S_2(n+1))` satisfies `V_2(X)^33 ≤ (2^82)^33 · X^26`. -/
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
      ≤ (2 ^ 82) ^ 33 * X ^ 26 := by
  sorry

/-- **Theorem 8 (Infinitely many `n^{7/33}`-long frozen squareful-support plateaus):**
For every `N : ℕ`, there exist `n ≥ N` and `H ≥ 1` with `n^7 ≤ (2^19 · H)^33` such that for all
`k ≤ H`, `S_2(n + k) = S_2(n)` and `ω_2(g_{n+k})^9 ≤ 32768^9 · (n + k)^2`. -/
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
  sorry

/-- **Theorem 9 (Simultaneous finite-prime and all-exponent crown-avoidance plateaus):**
For every finite set `F` of primes and every `N : ℕ`, with `K = ∏_{p ∈ F} 9p`,
`R = Nat.log 2 (4K) + 1`, and `C_F = 40000 K R`, there exist `n ≥ N` and `H ≥ 1` with
`64 · 64000^6 · H^6 ≥ n` such that for every `k ≤ H`: `S(n + k) = S(n)`, no `p ∈ F` lies in
`S(n + k)`, `ω(g_{n+k})^5 ≤ 25600^5 · (n + k)^2`, and every `p ∈ S(n + k)` avoids the
all-exponent crown (`(Nat.log 2 n)^2 / (C_F · (Nat.log p n)^3) < n / p^{Nat.log p n}`). -/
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
  sorry

/-- **Theorem 10 (Universal `r`-Lipschitz law for `S_r(n)`):**
For every `n ≥ 1` and every `r ≥ 1`, letting `S_r(n) = {p prime : p^r ∣ g_n}`, the symmetric
difference satisfies `#(S_r(n) ∆ S_r(n + 1)) ≤ r` (attained at `r = 1`). -/
theorem card_symmDiff_rpow_support_le {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (symmDiff
      (((∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 n).lcm fun x => x)).primeFactors.filter (fun p =>
          p ^ r ∣ (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 n).lcm fun x => x)))
      (((∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (n + 1)).lcm fun x => x)).primeFactors.filter (fun p =>
          p ^ r ∣ (∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i).gcd
            ((Finset.Icc 1 (n + 1)).lcm fun x => x)))).card ≤ r := by
  sorry

/-- **Theorem 11 (Exact `p`-adic valuation jump rigidity):**
For every `n ≥ 1` and every prime `p`, if `v_p(g_n) ≠ v_p(g_{n+1})`, then `p ∣ n + 1` and
`Nat.log p (n + 1) ≤ min(v_p(g_n), v_p(g_{n+1})) + v_p(n + 1)`. -/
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
        padicValNat p (n + 1) := by
  sorry

/-- **Theorem 12 (Global multiplicative interval Lipschitz law):**
For all `1 ≤ a ≤ b`, `lcm(g_a, g_b) / gcd(g_a, g_b)` divides `∏_{m ∈ (a, b]} m`. -/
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
    ∏ m ∈ Finset.Ioc a b, m := by
  sorry

/-- **Theorem 13 (Exact prime-power gcd stripping):**
For every prime `p` and `e ≥ 1`, `g_{p^e} = g_{p^e - 1} / p^{v_p(g_{p^e - 1})}` (the step into
any prime power strips `p` completely from `g` while preserving `v_q` for every prime `q ≠ p`). -/
theorem gcd_prime_pow_eq_div {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ((∑ i ∈ Finset.Icc 1 (p ^ e), ((Finset.Icc 1 (p ^ e)).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 (p ^ e)).lcm fun x => x)) =
    ((∑ i ∈ Finset.Icc 1 (p ^ e - 1), ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x) / i).gcd
      ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x)) /
    p ^ (padicValNat p
      ((∑ i ∈ Finset.Icc 1 (p ^ e - 1), ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x) / i).gcd
        ((Finset.Icc 1 (p ^ e - 1)).lcm fun x => x))) := by
  sorry

/-- **Theorem 1.2(e) (Coprime-boundary dominant prime-power pinning):**
For every `n ≥ 1`, if the coprimality status `Nat.Coprime a_n L_n` changes between `n` and
`n + 1` (in either direction), then there exists an odd prime `p ≥ 3` such that `p ∣ n + 1`
and `p^{Nat.log p (n + 1)} ∣ n + 1`. -/
theorem coprime_boundary_dominant_prime_pow {n : ℕ} (hn : 1 ≤ n)
    (hcross : ¬ (Nat.Coprime
        (∑ i ∈ Finset.Icc 1 n, ((Finset.Icc 1 n).lcm fun x => x) / i)
        ((Finset.Icc 1 n).lcm fun x => x) ↔
      Nat.Coprime
        (∑ i ∈ Finset.Icc 1 (n + 1), ((Finset.Icc 1 (n + 1)).lcm fun x => x) / i)
        ((Finset.Icc 1 (n + 1)).lcm fun x => x))) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ n + 1 ∧ p ^ (Nat.log p (n + 1)) ∣ n + 1 := by
  sorry

end Erdos291
