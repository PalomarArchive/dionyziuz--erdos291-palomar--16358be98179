# Power-Saving Support Bounds, Total Variation, Frozen Plateaus, and Exact $p$-Adic Rigidity for Erdős Problem #291

Machine-checked Lean 4 (`v4.35.0-rc2`) and Mathlib formalization packaged for the [Palomar Registry](https://palomar-registry.org), accompanying the manuscript *"Power-Saving Support Bounds, Total Variation, Frozen Plateaus, and Exact $p$-Adic Rigidity for Erdős Problem #291"* by **Edwin Jongsma** (`marvin@dionyziuz.com`).

## Mathematical Scope & Honest Limitations

For $n \ge 1$, let $L_n = \operatorname{lcm}(1, \dots, n)$ and write the $n$-th harmonic number as $H_n = \sum_{k=1}^{n} 1/k = a_n / L_n$ with $a_n = \sum_{k=1}^{n} L_n / k$, and set $g_n = \gcd(a_n, L_n)$. **Erdős Problem #291** (Erdős–Graham 1980, p. 36) asks whether $g_n = 1$ infinitely often (Part (i), open) and whether $g_n > 1$ infinitely often (Part (ii), known; cf. Shiu 2016, Wu–Chen 2018, 2019, Yan–Wu 2023).

**This project does NOT resolve Erdős Problem #291 Part (i).** It establishes **fourteen pure-Mathlib theorems** (zero custom definitions in `Challenge.lean`) governing $S(n) = \operatorname{primeFactors}(g_n)$, $S_r(n) = \{p \text{ prime} : p^r \mid g_n\}$, and $v_p(g_n)$ across four complementary families:

1. **Power-Saving Average $\omega(g_n)$ & Squareful $\omega_2(g_n)$ Bounds (Theorems 1.3(a), 1.4(a)–(c)):**
   - `Erdos291.dyadic_sum_omega_gcd_two_fifths_le`: For every $j \ge 30$, $\sum_{n \in [2^j, 2^{j+1})} \omega(g_n) \le 800 \cdot 2^{j + 2\lfloor j/5 \rfloor}$.
   - `Erdos291.prime_sq_dvd_harmA_iff_two_digits`: For every odd prime $p \ge 3$ and $n \ge p^2$ with top two base-$p$ digits $d_e, d_1$ (with $a_0 = 0, L_0 = 1$), $p^2 \mid a_n \iff p^2 \mid a_{d_e} L_{d_1} + p L_{d_e} a_{d_1}$ (exact integral form of Eswarathasan–Levine 1991 / Boyd 1994).
   - `Erdos291.dyadic_sum_omega_sq_gcd_two_ninths_le`: For every $j \ge 36$, $\sum_{n \in [2^j, 2^{j+1})} \omega_2(g_n) \le 8192 \cdot 2^{j + 2\lfloor j/9 \rfloor}$.
   - `Erdos291.infinitely_many_sq_primes_ge_five_dvd_gcd`: For every finite set $F$ of primes $p \ge 5$ and $N \in \mathbb{N}$, there exists $n \ge N$ ($1 \le n$) with $p^2 \mid g_n$ for all $p \in F$ ($|F| = 1$ classical via Wolstenholme 1862 / Eswarathasan–Levine / Boyd; simultaneous $|F| \ge 2$ new to our knowledge).
2. **Quantitative Support Total Variation & Polynomial-Length Frozen Plateaus (Theorems 1.3(b)–(c), 1.4(d)–(e)):**
   - `Erdos291.support_total_variation_five_sixths`: For every $X \in \mathbb{N}$, $\bigl(\sum_{1 \le n < X} |S(n) \triangle S(n+1)|\bigr)^6 \le 906^6 \cdot 1024 \cdot X^5$.
   - `Erdos291.infinitely_many_rigid_low_omega_plateaus`: For every $N \in \mathbb{N}$, infinitely many frozen-support plateaus $[n, n+H]$ ($n \ge N$, $1 \le n$, $H \ge 1$, $64 \cdot 32000^6 H^6 \ge n$) with $S(n+k) = S(n)$ and $\omega(g_{n+k})^5 \le 3200^5 (n+k)^2$ for all $k \le H$.
   - `Erdos291.sq_support_total_variation_le`: For every $X \in \mathbb{N}$, $\bigl(\sum_{1 \le n < X} |S_2(n) \triangle S_2(n+1)|\bigr)^{33} \le (2^{82})^{33} X^{26}$.
   - `Erdos291.infinitely_many_frozen_sq_support_plateaus`: For every $N \in \mathbb{N}$, infinitely many frozen-$S_2$ plateaus $[n, n+H]$ ($n \ge N$, $1 \le n$, $H \ge 1$, $n^7 \le (2^{19} H)^{33}$) with $S_2(n+k) = S_2(n)$ and $\omega_2(g_{n+k})^9 \le 32768^9 (n+k)^2$ for all $k \le H$.
3. **Simultaneous Finite-Prime & All-Exponent Crown-Avoidance Plateaus (Theorem 1.5):**
   - `Erdos291.simultaneous_finite_and_crown_avoidance_plateaus`: For every finite set $F$ of primes and $N \in \mathbb{N}$ (with $K = \prod_{p \in F} 9p$, $R = \lfloor \log_2(4K) \rfloor + 1$, $C_F = 40000 KR$), there exist $n \ge N$ ($1 \le n$) and $H \ge 1$ with $64 \cdot 64000^6 H^6 \ge n$ such that for all $k \le H$, $S(n+k) = S(n)$, $F \cap S(n+k) = \emptyset$, $\omega(g_{n+k})^5 \le 25600^5 (n+k)^2$, and every $p \in S(n+k)$ satisfies $\lfloor (\lfloor\log_2 n\rfloor)^2 / (C_F \lfloor\log_p n\rfloor^3) \rfloor < \lfloor n / p^{\lfloor\log_p n\rfloor} \rfloor$. (Standalone finite-prime avoidance follows from Sanna 2016 / Wu–Chen 2017–2018; novelty is simultaneous crown avoidance and $n^{1/6}$-long frozen plateaus.)
4. **Exact Universal $r$-Lipschitz, Valuation-Jump, Multiplicative Interval & Prime-Power Stripping Laws (Theorem 1.2(a)–(e)):**
   - `Erdos291.card_symmDiff_rpow_support_le`: For all $n \ge 1$ and $r \ge 1$, $|S_r(n) \triangle S_r(n+1)| \le r$.
   - `Erdos291.padicValNat_gcd_jump_rigidity`: For all $n \ge 1$ and prime $p$, $v_p(g_n) \neq v_p(g_{n+1})$ forces $p \mid n+1$ and $\lfloor \log_p(n+1) \rfloor \le \min(v_p(g_n), v_p(g_{n+1})) + v_p(n+1)$.
   - `Erdos291.lcm_div_gcd_Ioc_dvd`: For all $1 \le a \le b$, $\operatorname{lcm}(g_a, g_b) / \gcd(g_a, g_b) \mid \prod_{m \in (a, b]} m$.
   - `Erdos291.gcd_prime_pow_eq_div`: For every prime $p$ and $e \ge 1$, $g_{p^e} = g_{p^e - 1} / p^{v_p(g_{p^e - 1})}$.
   - `Erdos291.coprime_boundary_dominant_prime_pow`: For all $n \ge 1$, any step changing $\gcd(a_n, L_n) = 1$ forces an odd prime $p \ge 3$ with $p \mid n+1$ and $p^{\lfloor \log_p(n+1) \rfloor} \mid n+1$.

**What remains open:** Simultaneously avoiding all mid-bulk primes below $\sqrt{n}$ across all primes $p \le n$ to establish $\gcd(a_n, L_n) = 1$ for infinitely many $n$ (as discussed in Remark 1.6 and Section 6.2 of the accompanying manuscript, uniform positive-density slice avoidance fails for every finite set $F$ of primes, so sparse or sieve constructions are needed).

## Relation to Prior Work

- **Foundational literature:** Erdős–Graham (1980, p. 36), Boyd (1994, *Experiment. Math.* 3), Shiu (2016, arXiv:1607.02863), Sanna (2016, *J. Number Theory* 166), Wu–Chen (2017, *J. Number Theory* 175; 2018, *C. R. Math. Acad. Sci. Paris* 356; 2019, *J. Number Theory* 200), Wu–Yan (2022, *C. R. Math. Acad. Sci. Paris* 360), Yan–Wu (2023, *Period. Math. Hungar.* 87), Carofiglio–Cherubini–Gambini (2026, *Bull. Aust. Math. Soc.* 113).
- **Prior Palomar formalization:** **Alexander Wilms (2026, [PALOMAR-2026-11-28-000053](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000053), Apache-2.0)** formalized Steinerberger's single-prime criterion $p \mid (a_n, L_n)$. We inspected that entry for technique inspiration without copying code; Steinerberger's single-prime criterion is kept `private` inside `Solution.lean` and is excluded from `comparator.json`.

## Repository Structure & Verification

- `Challenge.lean`: Pure-Mathlib statement surface (14 public theorems, zero custom definitions, Lean 4 `module` system).
- `Solution.lean`: Self-contained, `sorry`-free Lean 4 `module` (`139` private helpers + `14` public theorems, verified under `-DwarningAsError=true`, axioms strictly `[propext, Quot.sound, Classical.choice]`).
- `comparator.json` & `formalization.yaml`: Palomar `v0.4` metadata and Comparator configuration.
- `paper/main.tex`, `paper/main.pdf`, `paper/main.bbl`, `paper/references.bib`, `paper/erdos291_arxiv.tar.gz`: Complete accompanying manuscript and arXiv source bundle.

```bash
lake exe cache get
lake build Challenge Solution
```

## License

MIT License — see [LICENSE](LICENSE).
