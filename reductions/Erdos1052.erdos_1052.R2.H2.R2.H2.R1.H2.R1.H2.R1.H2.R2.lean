import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Grandparent-source elimination and split (`Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R2`)

For a cascade `p * r ∣ 1 + q` and `2 * (q * w) ∣ 1 + t` inside `S`, we first prove `2 * (p * r) ∣ 1 + q`
and factor `u = (1 + 2 ^ a) * u_c` where `u_c = ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s)`
depends only on the fixed odd core `c`. Since `t ∈ S` divides `u * ∏ s ∈ S, (1 + s)`:
- If `t ∣ u_c`, then `min p r < q < t ≤ u_c`, discharging the core-supplied grandparent case directly.
- Otherwise either `t ∣ 2 ^ a + 1` (binary-seed grandparent, hypothesis `H1`) or there exists
  `t' ∈ S.erase t` with `t < t'` and `2 * t ∣ 1 + t'` (chained grandparent, hypothesis `H2`).
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2
-- Credit: @ACabrejas

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2

private lemma u_eq_mul_core {a c : ℕ} (hc : Odd c) (ha : 5 ≤ a) :
    let b := 2 ^ a * c
    ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s) =
      (1 + 2 ^ a) * ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s) := by
  intro b
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2a0 : 2 ^ a ≠ 0 := pow_ne_zero a two_ne_zero
  have h2notc : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have h2notpf : 2 ∉ c.primeFactors := fun h => h2notc (Nat.dvd_of_mem_primeFactors h)
  have hpf : b.primeFactors = insert 2 c.primeFactors := by
    dsimp [b]
    rw [Nat.primeFactors_mul h2a0 hc0, Nat.primeFactors_pow 2 (by omega),
      Nat.prime_two.primeFactors, Finset.singleton_union]
  have hfb2 : b.factorization 2 = a := by
    dsimp [b]
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2notc, add_zero]
  have hfbc : ∀ s ∈ c.primeFactors, b.factorization s = c.factorization s := by
    intro s hs
    have hs2 : s ≠ 2 := fun h => h2notpf (h ▸ hs)
    dsimp [b]
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hs2, zero_add]
  rw [hpf, Finset.prod_insert h2notpf, hfb2]
  congr 1
  exact Finset.prod_congr rfl fun s hs => by rw [hfbc s hs]

private lemma two_mul_dvd_of_odd_primes {q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hx : Odd x) (hd : x ∣ 1 + q) : 2 * x ∣ 1 + q := by
  have h2 : 2 ∣ 1 + q := by
    simpa [Nat.add_comm] using even_iff_two_dvd.mp (hq.odd_of_ne_two hq2).add_one
  have hcop : Nat.Coprime 2 x := Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨k, hk⟩ := hx; omega)
  exact hcop.mul_dvd_of_dvd_of_dvd h2 hd

/-- Binary-seed grandparent case: `t ∣ 2 ^ a + 1` with `2 * (p * r) ∣ 1 + q`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 5 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S → w ∈ S →
      p ≠ r → w ≠ q → w ≠ p → w ≠ r → p < q → r < q → q < t → w < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ w ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s ∧ ¬ w ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      2 * (q * w) ∣ 1 + t → 2 * (p * r) ∣ 1 + q →
      t ∣ 2 ^ a + 1 →
      min p r ≤ B

/-- Chained grandparent case: `t` has a strictly larger supplier `t' ∈ S.erase t` with `2 * t ∣ 1 + t'`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 5 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S → w ∈ S →
      p ≠ r → w ≠ q → w ≠ p → w ≠ r → p < q → r < q → q < t → w < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ w ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s ∧ ¬ w ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      2 * (q * w) ∣ 1 + t → 2 * (p * r) ∣ 1 + q →
      (∃ t' ∈ S.erase t, t < t' ∧ 2 * t ∣ 1 + t') →
      min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨B₁, hB₁⟩ := h1 c hc hpow
  obtain ⟨B₂, hB₂⟩ := h2 c hc hpow
  set uc := ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s)
  refine ⟨max uc (max B₁ B₂), ?_⟩
  intro a S
  dsimp only
  set b := 2 ^ a * c
  set u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
  intro ha hS hsub hSp hbal t q p r w ht hq hp hr hw
    hpr hwq hwp hwr hpq hrq hqt hwt hnq hnw hnp hnr hex1 hex2 hd1 hd2
  have hp_prime : p.Prime := (hSp p hp).1
  have hr_prime : r.Prime := (hSp r hr).1
  have hq_prime : q.Prime := (hSp q hq).1
  have ht_prime : t.Prime := (hSp t ht).1
  have hp2 : p ≠ 2 := by have := (Finset.mem_Icc.mp (hsub hp)).1; omega
  have hr2 : r ≠ 2 := by have := (Finset.mem_Icc.mp (hsub hr)).1; omega
  have hq2 : q ≠ 2 := by have := (Finset.mem_Icc.mp (hsub hq)).1; omega
  have ht2 : t ≠ 2 := by have := (Finset.mem_Icc.mp (hsub ht)).1; omega
  have hd2' : 2 * (p * r) ∣ 1 + q :=
    two_mul_dvd_of_odd_primes hq_prime hq2
      ((hp_prime.odd_of_ne_two hp2).mul (hr_prime.odd_of_ne_two hr2)) hd2
  have ht_dvd_lhs : t ∣ u * ∏ s ∈ S, (1 + s) := by
    rw [hbal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id ht) _
  rcases ht_prime.dvd_mul.mp ht_dvd_lhs with htu | htS
  · have hu_eq : u = (1 + 2 ^ a) * uc := u_eq_mul_core hc ha
    rw [hu_eq] at htu
    rcases ht_prime.dvd_mul.mp htu with ht_bin | ht_core
    · have ht_bin' : t ∣ 2 ^ a + 1 := by rwa [Nat.add_comm] at ht_bin
      have hres := hB₁ a S ha hS hsub hSp hbal t q p r w ht hq hp hr hw
        hpr hwq hwp hwr hpq hrq hqt hwt hnq hnw hnp hnr hex1 hex2 hd1 hd2' ht_bin'
      exact hres.trans ((le_max_left B₁ B₂).trans (le_max_right uc _))
    · have huc_pos : 0 < uc := Finset.prod_pos fun s _ => by positivity
      have htle : t ≤ uc := Nat.le_of_dvd huc_pos ht_core
      have hmin : min p r ≤ uc := le_trans (min_le_left p r) (by omega)
      exact hmin.trans (le_max_left uc _)
  · obtain ⟨t', ht'S, htt'⟩ := (ht_prime.prime.dvd_finsetProd_iff (fun s : ℕ => 1 + s)).mp htS
    have ht'_prime : t'.Prime := (hSp t' ht'S).1
    have ht'2 : t' ≠ 2 := by have := (Finset.mem_Icc.mp (hsub ht'S)).1; omega
    have hne : t' ≠ t := by
      intro heq
      rw [heq] at htt'
      have h1 : t ∣ 1 := by
        have := Nat.dvd_sub htt' (dvd_refl t)
        rwa [Nat.add_sub_cancel] at this
      exact ht_prime.not_dvd_one h1
    have h2t : 2 * t ∣ 1 + t' :=
      two_mul_dvd_of_odd_primes ht'_prime ht'2 (ht_prime.odd_of_ne_two ht2) htt'
    have ht_lt : t < t' := by
      have hle : 2 * t ≤ 1 + t' := Nat.le_of_dvd (by positivity) h2t
      have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hsub ht)).1
      omega
    have hres := hB₂ a S ha hS hsub hSp hbal t q p r w ht hq hp hr hw
      hpr hwq hwp hwr hpq hrq hqt hwt hnq hnw hnp hnr hex1 hex2 hd1 hd2'
      ⟨t', Finset.mem_erase.mpr ⟨hne, ht'S⟩, ht_lt, h2t⟩
    exact hres.trans ((le_max_right B₁ B₂).trans (le_max_right uc _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2
