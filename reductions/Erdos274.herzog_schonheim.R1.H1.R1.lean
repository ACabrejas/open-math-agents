import OMAReductions.R_Erdos274_herzog_schonheim_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Reduction `Erdos274.herzog_schonheim.R1.H1.R1` of `Erdos274.herzog_schonheim.R1.H1`
(Herzog-Schonheim conjecture for finite non-nilpotent solvable groups, `k ≥ 5`,
trivial common normal core, all indices `≥ 3`, exact Egyptian-fraction sum `∑ 1/index = 1`).

Unconditionally proved in-file:
- `sum_inv_five_distinct_ge_four_lt_one` and `hs_card_five_ge_four`:
  Any five distinct integers `≥ 4` have reciprocal sum at most
  `1/4 + 1/5 + 1/6 + 1/7 + 1/8 = 743/840 < 1`.
  Consequently, any exact covering of length `k = 5` with all indices `≥ 4` must have
  two equal indices, reducing the all-indices-`≥ 4` case to `6 ≤ k`.

Remaining hypotheses:
- `H1`: At least one subgroup in the covering has index `3` (`∃ i : Fin k, (P.parts i).index = 3`, `5 ≤ k`).
- `H2`: Every subgroup in the covering has index at least `4` (`∀ i : Fin k, 4 ≤ (P.parts i).index`, `6 ≤ k`).
-/

namespace OMA.R_Erdos274_herzog_schonheim_R1_H1_R1

section Helpers

open Finset

private lemma sum_inv_five_distinct_ge_four_lt_one (S : Finset ℕ) (hcard : S.card = 5)
    (hge : ∀ x ∈ S, 4 ≤ x) : ∑ x ∈ S, (x : ℚ)⁻¹ < 1 := by
  classical
  let U : Finset ℕ := {4, 5, 6, 7}
  let A : Finset ℕ := S ∩ U
  let B : Finset ℕ := S \ U
  have hsplit : S = A ∪ B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, A, B]
    tauto
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB => by
    simp only [Finset.mem_inter, Finset.mem_sdiff, A, B] at hxA hxB
    exact hxB.2 hxA.2
  have hcardAB : A.card + B.card = 5 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, hcard]
  have hAU : A ⊆ U := Finset.inter_subset_right
  have hU_split : U = A ∪ (U \ A) := (Finset.union_sdiff_of_subset hAU).symm
  have hU_disj : Disjoint A (U \ A) := Finset.disjoint_sdiff
  have hU_card : A.card + (U \ A).card = 4 := by
    rw [← Finset.card_union_of_disjoint hU_disj, ← hU_split]
    decide
  have hB_ge8 : ∀ x ∈ B, 8 ≤ x := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hxS := hge x hx.1
    have hxU := hx.2
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or] at hxU
    omega
  have hB_sum : ∑ x ∈ B, (x : ℚ)⁻¹ ≤ (B.card : ℚ) * (1 / 8) := by
    have hterm : ∀ x ∈ B, (x : ℚ)⁻¹ ≤ 1 / 8 := fun x hx => by
      have hx8 := hB_ge8 x hx
      have hxp : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
      rw [inv_eq_one_div, one_div_le_one_div hxp (by norm_num)]
      exact_mod_cast hx8
    calc ∑ x ∈ B, (x : ℚ)⁻¹ ≤ ∑ _x ∈ B, (1 / 8 : ℚ) := Finset.sum_le_sum hterm
      _ = (B.card : ℚ) * (1 / 8) := by simp
  have hUA_sum : ((U \ A).card : ℚ) * (1 / 8) ≤ ∑ y ∈ U \ A, (y : ℚ)⁻¹ := by
    have hterm : ∀ y ∈ U \ A, (1 / 8 : ℚ) ≤ (y : ℚ)⁻¹ := fun y hy => by
      have hyU : y ∈ U := (Finset.mem_sdiff.mp hy).1
      have hy_le7 : y ≤ 7 := by
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hyU
        omega
      have hy_pos : (0 : ℚ) < y := by
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hyU
        exact_mod_cast (by omega : 0 < y)
      rw [inv_eq_one_div, one_div_le_one_div (by norm_num) hy_pos]
      exact_mod_cast (by omega : y ≤ 8)
    calc ((U \ A).card : ℚ) * (1 / 8) = ∑ _y ∈ U \ A, (1 / 8 : ℚ) := by simp
      _ ≤ ∑ y ∈ U \ A, (y : ℚ)⁻¹ := Finset.sum_le_sum hterm
  have hB_card_eq : (B.card : ℚ) = ((U \ A).card : ℚ) + 1 := by
    exact_mod_cast (by omega : B.card = (U \ A).card + 1)
  have hsum_U : ∑ x ∈ U, (x : ℚ)⁻¹ = 319 / 420 := by
    dsimp [U]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
  have hsum_S : ∑ x ∈ S, (x : ℚ)⁻¹ = ∑ x ∈ A, (x : ℚ)⁻¹ + ∑ x ∈ B, (x : ℚ)⁻¹ := by
    rw [hsplit, Finset.sum_union hdisj]
  have hsum_U_split : ∑ x ∈ U, (x : ℚ)⁻¹ = ∑ x ∈ A, (x : ℚ)⁻¹ + ∑ y ∈ U \ A, (y : ℚ)⁻¹ := by
    conv_lhs => rw [hU_split, Finset.sum_union hU_disj]
  linarith

private lemma hs_card_five_ge_four {G : Type} [Group G] [Fintype G]
    (P : Erdos274.Group.ExactCovering G (Fin 5))
    (hge4 : ∀ i : Fin 5, 4 ≤ (P.parts i).index)
    (hsum : ∑ i : Fin 5, ((P.parts i).index : ℚ)⁻¹ = 1) :
    ∃ i j : Fin 5, i ≠ j ∧ (P.parts i).index = (P.parts j).index := by
  by_contra hcon
  push Not at hcon
  let S : Finset ℕ := Finset.univ.image (fun i : Fin 5 => (P.parts i).index)
  have hinj : Function.Injective (fun i : Fin 5 => (P.parts i).index) := fun i j hij => by
    by_contra hne
    exact hcon i j hne hij
  have hScard : S.card = 5 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hSge4 : ∀ x ∈ S, 4 ≤ x := fun x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hge4 i
  have hlt := sum_inv_five_distinct_ge_four_lt_one S hScard hSge4
  have heq_sum : ∑ x ∈ S, (x : ℚ)⁻¹ = ∑ i : Fin 5, ((P.parts i).index : ℚ)⁻¹ :=
    Finset.sum_image (fun i _ j _ h => hinj h)
  rw [heq_sum, hsum] at hlt
  linarith

end Helpers

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G], ¬ Group.IsNilpotent G →
    ∀ {k : ℕ}, 5 ≤ k →
      ∀ (P : Erdos274.Group.ExactCovering G (Fin k)),
        (⨅ i : Fin k, (P.parts i).normalCore) = ⊥ →
        (∀ i : Fin k, 3 ≤ (P.parts i).index) →
        (∃ i : Fin k, (P.parts i).index = 3) →
        (∑ i : Fin k, ((P.parts i).index : ℚ)⁻¹ = 1) →
        ∃ i j : Fin k, i ≠ j ∧ (P.parts i).index = (P.parts j).index

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G], ¬ Group.IsNilpotent G →
    ∀ {k : ℕ}, 6 ≤ k →
      ∀ (P : Erdos274.Group.ExactCovering G (Fin k)),
        (⨅ i : Fin k, (P.parts i).normalCore) = ⊥ →
        (∀ i : Fin k, 4 ≤ (P.parts i).index) →
        (∑ i : Fin k, ((P.parts i).index : ℚ)⁻¹ = 1) →
        ∃ i j : Fin k, i ≠ j ∧ (P.parts i).index = (P.parts j).index

theorem main : H1 → H2 → OMA.R_Erdos274_herzog_schonheim_R1.H1 := by
  intro h1 h2 G _ _ _ hnil k hk5 P hbot hge3 hsum
  by_cases h3 : ∃ i : Fin k, (P.parts i).index = 3
  · exact h1 G hnil hk5 P hbot hge3 h3 hsum
  · push Not at h3
    have hge4 : ∀ i : Fin k, 4 ≤ (P.parts i).index := fun i => by
      have hi3 := hge3 i
      have hine := h3 i
      omega
    rcases eq_or_lt_of_le hk5 with rfl | hk6
    · exact hs_card_five_ge_four P hge4 hsum
    · exact h2 G hnil hk6 P hbot hge4 hsum

end OMA.R_Erdos274_herzog_schonheim_R1_H1_R1
