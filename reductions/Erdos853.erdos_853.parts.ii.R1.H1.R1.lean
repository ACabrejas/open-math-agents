import OMAReductions.R_Erdos853_erdos_853_parts_ii_R1

-- Reduction Erdos853.erdos_853.parts.ii.R1.H1.R1 of step Erdos853.erdos_853.parts.ii.R1.H1
-- Credit: @alvar

/-!
# Weak Polignac via consecutive prime pairs and mod-6 residue split

`OMA.R_Erdos853_erdos_853_parts_ii_R1.H1` asks that every positive even integer `g` occurs as
`primeGap i` for some `i`.

* `primeGap_eq_of_consecutive` translates consecutive prime pairs `(p, p + g)` into
  `∃ i, primeGap i = g` using `i = Nat.count Nat.Prime p`.
* `small_even_gap` discharges all even gaps `g ≤ 20` explicitly.
* For `20 < g`, we split by `6 ∣ g`:
  * `H1`: `g % 6 = 0` (`(0, g)` is admissible mod 3 for both `p ≡ 1, 2 (mod 3)`).
  * `H2`: `g % 6 ≠ 0` (`g % 6 = 2` or `g % 6 = 4`), where any consecutive prime pair `(p, p + g)`
    necessarily satisfies `p % 3 = 2` or `p % 3 = 1` respectively (`converse` proves necessity).
-/

namespace OMA.R_Erdos853_erdos_853_parts_ii_R1_H1_R1

private lemma primeGap_eq_of_consecutive (p g : ℕ) (hg : 0 < g) (hp : p.Prime)
    (hpg : (p + g).Prime) (hno : ∀ q : ℕ, p < q → q < p + g → ¬ q.Prime) :
    ∃ i, primeGap i = g := by
  let i := Nat.count Nat.Prime p
  have hi : Nat.nth Nat.Prime i = p := Nat.nth_count hp
  have hlt : p < Nat.nth Nat.Prime (i + 1) := by
    rw [← hi]
    exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (Nat.lt_succ_self i)
  have hle : Nat.nth Nat.Prime (i + 1) ≤ p + g := by
    have hcnt : i + 1 ≤ Nat.count Nat.Prime (p + g) :=
      Nat.count_strict_mono hp (by omega)
    calc
      Nat.nth Nat.Prime (i + 1)
        ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime (p + g)) :=
          (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 hcnt
      _ = p + g := Nat.nth_count hpg
  have hq : (Nat.nth Nat.Prime (i + 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 1)
  have heq : Nat.nth Nat.Prime (i + 1) = p + g := by
    by_contra hne
    exact hno _ hlt (lt_of_le_of_ne hle hne) hq
  refine ⟨i, ?_⟩
  change Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i = g
  rw [hi, heq]
  omega

private lemma small_even_gap (g : ℕ) (hg0 : 0 < g) (hg2 : g % 2 = 0) (hg20 : g ≤ 20) :
    ∃ i, primeGap i = g := by
  have hmem : g = 2 ∨ g = 4 ∨ g = 6 ∨ g = 8 ∨ g = 10 ∨
      g = 12 ∨ g = 14 ∨ g = 16 ∨ g = 18 ∨ g = 20 := by omega
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact primeGap_eq_of_consecutive 3 2 (by omega) (by norm_num) (by norm_num)
      fun q h1 h2 => by interval_cases q; norm_num
  · exact primeGap_eq_of_consecutive 7 4 (by omega) (by norm_num) (by norm_num)
      fun q h1 h2 => by interval_cases q <;> norm_num
  · exact primeGap_eq_of_consecutive 23 6 (by omega) (by norm_num) (by norm_num)
      fun q h1 h2 => by interval_cases q <;> norm_num
  · exact primeGap_eq_of_consecutive 89 8 (by omega) (by norm_num) (by norm_num)
      fun q h1 h2 => by interval_cases q <;> norm_num
  · exact primeGap_eq_of_consecutive 139 10 (by omega) (by norm_num) (by norm_num)
      fun q h1 h2 => by interval_cases q <;> norm_num
  · exact primeGap_eq_of_consecutive 199 12 (by omega) (by norm_num) (by norm_num)
      fun q h1 h2 => by interval_cases q <;> norm_num
  · exact primeGap_eq_of_consecutive 113 14 (by omega) (by norm_num) (by norm_num)
      fun q h1 h2 => by interval_cases q <;> norm_num
  · exact primeGap_eq_of_consecutive 1831 16 (by omega) (by norm_num) (by norm_num)
      fun q h1 h2 => by interval_cases q <;> norm_num
  · exact primeGap_eq_of_consecutive 523 18 (by omega) (by norm_num) (by norm_num)
      fun q h1 h2 => by interval_cases q <;> norm_num
  · exact primeGap_eq_of_consecutive 887 20 (by omega) (by norm_num) (by norm_num)
      fun q h1 h2 => by interval_cases q <;> norm_num

/-- Even gaps `g > 20` divisible by `6` occur between consecutive primes. -/
def H1 : Prop :=
  ∀ g : ℕ, 20 < g → g % 6 = 0 →
    ∃ p : ℕ, p.Prime ∧ (p + g).Prime ∧ ∀ q : ℕ, p < q → q < p + g → ¬ q.Prime

/-- Even gaps `g > 20` not divisible by `6` occur between consecutive primes `(p, p + g)`,
necessarily with `p ≡ 2 (mod 3)` when `g ≡ 2 (mod 6)` and `p ≡ 1 (mod 3)` when `g ≡ 4 (mod 6)`. -/
def H2 : Prop :=
  ∀ g : ℕ, 20 < g → g % 2 = 0 → g % 6 ≠ 0 →
    ∃ p : ℕ, p.Prime ∧ (p + g).Prime ∧
      ((g % 6 = 2 ∧ p % 3 = 2) ∨ (g % 6 = 4 ∧ p % 3 = 1)) ∧
      ∀ q : ℕ, p < q → q < p + g → ¬ q.Prime

theorem main : H1 → H2 → OMA.R_Erdos853_erdos_853_parts_ii_R1.H1 := by
  intro h1 h2 g hg0 hg2
  rcases le_or_gt g 20 with hle | hgt
  · exact small_even_gap g hg0 hg2 hle
  · by_cases h6 : g % 6 = 0
    · obtain ⟨p, hp, hpg, hno⟩ := h1 g hgt h6
      exact primeGap_eq_of_consecutive p g hg0 hp hpg hno
    · obtain ⟨p, hp, hpg, _, hno⟩ := h2 g hgt hg2 h6
      exact primeGap_eq_of_consecutive p g hg0 hp hpg hno

theorem converse (h : OMA.R_Erdos853_erdos_853_parts_ii_R1.H1) : H1 ∧ H2 := by
  have consec : ∀ g : ℕ, 0 < g → g % 2 = 0 →
      ∃ p : ℕ, p.Prime ∧ (p + g).Prime ∧ ∀ q : ℕ, p < q → q < p + g → ¬ q.Prime := by
    intro g hg0 hg2
    obtain ⟨i, hi⟩ := h g hg0 hg2
    refine ⟨Nat.nth Nat.Prime i, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i, ?_, ?_⟩
    · have hlt : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
        (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).2 (Nat.lt_succ_self i)
      have heq : Nat.nth Nat.Prime i + g = Nat.nth Nat.Prime (i + 1) := by
        change Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i = g at hi
        omega
      rw [heq]
      exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 1)
    · intro q h1 h2 hq
      have heq : Nat.nth Nat.Prime i + g = Nat.nth Nat.Prime (i + 1) := by
        change Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i = g at hi
        omega
      rw [heq, ← Nat.nth_count hq] at h2
      rw [← Nat.nth_count hq] at h1
      have hk1 : i < Nat.count Nat.Prime q :=
        (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).1 h1
      have hk2 : Nat.count Nat.Prime q < i + 1 :=
        (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).1 h2
      omega
  refine ⟨fun g hg20 hg6 => consec g (by omega) (by omega), ?_⟩
  intro g hg20 hg2 hg6
  obtain ⟨p, hp, hpg, hno⟩ := consec g (by omega) hg2
  have hp2 : p ≠ 2 := by
    rintro rfl
    have heven : (2 + g) % 2 = 0 := by omega
    have hgt2 : 2 < 2 + g := by omega
    rcases hpg.eq_two_or_odd with h2 | hodd <;> omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact hno 5 (by omega) (by omega) (by norm_num)
  have h3p : 3 < p := by
    have := hp.two_le
    omega
  have hp_mod3 : p % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | h3
    · omega
    · omega
  have hpg_mod3 : (p + g) % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ p + g := Nat.dvd_of_mod_eq_zero h0
    rcases hpg.eq_one_or_self_of_dvd 3 hdvd with h1 | h3
    · omega
    · omega
  refine ⟨p, hp, hpg, ?_, hno⟩
  omega

end OMA.R_Erdos853_erdos_853_parts_ii_R1_H1_R1
