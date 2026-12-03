import OMAReductions.R_oeis_a005115_R1

-- Reduction oeis-a005115.R1.H1.R1 of step oeis-a005115.R1.H1

/-!
# Parity Split and Coprimality Elimination for `oeis-a005115.R1.H1`

Reduces `OMA.R_oeis_a005115_R1.H1` (composite lengths `n ≥ 14` in the full-primorial
`W`-trick parameterization `d = k * P(n)`) in two ways:
1. Eliminates the redundant `Nat.Coprime a P(n)` hypothesis via `coprime_primorial_of_prime_gt`:
   since `i = 0` gives `a.Prime` and `n < a`, `a` is automatically coprime to every prime
   `p ≤ n`, hence to `P(n) = ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p`.
2. Splits composite `n ≥ 14` by parity into even `n ≥ 14` (`H1`) and odd composite
   `n ≥ 15` (`H2`).
-/

namespace OMA.R_oeis_a005115_R1_H1_R1

private lemma coprime_primorial_of_prime_gt {n a : ℕ} (ha : a.Prime) (hna : n < a) :
    Nat.Coprime a (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) := by
  apply Nat.Coprime.prod_right
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hmem, hprime⟩
  have hplt : p < n + 1 := Finset.mem_range.mp hmem
  exact (Nat.coprime_primes ha hprime).mpr (by omega)

/-- Residual Hypothesis 1 (even lengths `n ≥ 14`, full-primorial `W`-trick without
explicit coprimality): for every even `n ≥ 14`, there exist `a > n` and `k > 0` such that
`a + i * (k * P(n))` (`0 ≤ i < n`) is a prime arithmetic progression with last term at
most `n! + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ n → n % 2 = 0 →
    ∃ a k : ℕ, n < a ∧ 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime

/-- Residual Hypothesis 2 (odd composite lengths `n ≥ 15`, full-primorial `W`-trick
without explicit coprimality): for every odd composite `n ≥ 15`, there exist `a > n`
and `k > 0` such that `a + i * (k * P(n))` (`0 ≤ i < n`) is a prime arithmetic
progression with last term at most `n! + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 15 ≤ n → n % 2 = 1 → ¬ n.Prime →
    ∃ a k : ℕ, n < a ∧ 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a005115_R1.H1 := by
  intro h1 h2 n hn hcomp
  by_cases hpar : n % 2 = 0
  · obtain ⟨a, k, hlt, hkpos, hbound, hap⟩ := h1 n hn hpar
    have hap0 : a.Prime := by simpa using hap ⟨0, by omega⟩
    exact ⟨a, k, hlt, hkpos, coprime_primorial_of_prime_gt hap0 hlt, hbound, hap⟩
  · obtain ⟨a, k, hlt, hkpos, hbound, hap⟩ := h2 n (by omega) (by omega) hcomp
    have hap0 : a.Prime := by simpa using hap ⟨0, by omega⟩
    exact ⟨a, k, hlt, hkpos, coprime_primorial_of_prime_gt hap0 hlt, hbound, hap⟩

end OMA.R_oeis_a005115_R1_H1_R1
