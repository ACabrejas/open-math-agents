import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R1
-- Credit: @ACabrejas
-- uses note #514185

/-!
# Modularity and two-sided polynomial-slack Selmer growth reduction for dyadic BSD log-slope

Reduces `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2` (existence of a meromorphic continuation
`L` with nonnegative integer order `a` at `s = 1` and a cofinal subsequence `u` along which
`log(X(u n)) / (u n) → a * log 2`) into three independent mathematical components:

- `H1`: **Hasse–Weil / modularity at `s = 1`**: every elliptic curve `E` over `ℚ` admits a
  meromorphic continuation `L` whose order at `s = 1` is a natural number `a : ℕ`;
- `H2`: **Upper dyadic descent growth bound** (with polynomial slack): for every meromorphic
  continuation `L` of order `a` at `s = 1`, there exist `C > 0` and `k : ℕ` such that eventually
  `X(n) ≤ C * n^k * 2^(a * n)`;
- `H3`: **Lower dyadic descent growth bound** (with polynomial slack): for every meromorphic
  continuation `L` of order `a` at `s = 1`, there exist `c > 0` and `k : ℕ` such that eventually
  `c * 2^(a * n) ≤ n^k * X(n)`.

`main` proves the two-sided polynomial-slack logarithmic-slope squeeze theorem:
`log(n) / n → 0` and `log(C) / n → 0` imply that any sequence `X : ℕ → ℕ` sandwiched between
`c * n^(-k₁) * 2^(a * n)` and `C * n^k₂ * 2^(a * n)` eventually satisfies
`Real.log (X n) / n → a * Real.log 2` along the full sequence `u = id`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1

open Filter
open scoped Topology

private lemma tendsto_log_nat_div_nat :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h.comp tendsto_natCast_atTop_atTop

private lemma tendsto_const_div_nat (A : ℝ) :
    Tendsto (fun n : ℕ ↦ A / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private lemma log_slope_of_poly_geometric_bounds (X : ℕ → ℕ) (a : ℕ)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (k₁ k₂ : ℕ)
    (hlo : ∀ᶠ n : ℕ in atTop, c * (2 : ℝ) ^ (a * n) ≤ (n : ℝ) ^ k₁ * (X n : ℝ))
    (hhi : ∀ᶠ n : ℕ in atTop, (X n : ℝ) ≤ C * (n : ℝ) ^ k₂ * (2 : ℝ) ^ (a * n)) :
    Tendsto (fun n : ℕ ↦ Real.log (X n : ℝ) / (n : ℝ)) atTop (𝓝 ((a : ℝ) * Real.log 2)) := by
  have hlo_t : Tendsto (fun n : ℕ ↦
      Real.log c / (n : ℝ) - (k₁ : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) + (a : ℝ) * Real.log 2)
      atTop (𝓝 ((a : ℝ) * Real.log 2)) := by
    have h1 := ((tendsto_const_div_nat (Real.log c)).sub
      ((tendsto_const_nhds (x := (k₁ : ℝ))).mul tendsto_log_nat_div_nat)).add
      (tendsto_const_nhds (x := (a : ℝ) * Real.log 2))
    simpa using h1
  have hhi_t : Tendsto (fun n : ℕ ↦
      Real.log C / (n : ℝ) + (k₂ : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) + (a : ℝ) * Real.log 2)
      atTop (𝓝 ((a : ℝ) * Real.log 2)) := by
    have h1 := ((tendsto_const_div_nat (Real.log C)).add
      ((tendsto_const_nhds (x := (k₂ : ℝ))).mul tendsto_log_nat_div_nat)).add
      (tendsto_const_nhds (x := (a : ℝ) * Real.log 2))
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [hlo, eventually_ge_atTop 1] with n hn h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp h1)
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (a * n) := by positivity
    have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k₁ := by positivity
    have hprod_pos : (0 : ℝ) < (n : ℝ) ^ k₁ * (X n : ℝ) := lt_of_lt_of_le (mul_pos hc h2_pos) hn
    have hX_pos : (0 : ℝ) < (X n : ℝ) := pos_of_mul_pos_right hprod_pos hnk_pos.le
    have hlog_le : Real.log (c * (2 : ℝ) ^ (a * n)) ≤ Real.log ((n : ℝ) ^ k₁ * (X n : ℝ)) :=
      Real.log_le_log (mul_pos hc h2_pos) hn
    rw [Real.log_mul hc.ne' h2_pos.ne', Real.log_pow,
      Real.log_mul hnk_pos.ne' hX_pos.ne', Real.log_pow] at hlog_le
    have hle : Real.log c - (k₁ : ℝ) * Real.log (n : ℝ) + (a : ℝ) * (n : ℝ) * Real.log 2 ≤
        Real.log (X n : ℝ) := by
      push_cast at hlog_le
      linarith
    have hdiv := div_le_div_of_nonneg_right hle hn_pos.le
    have hsimp : (Real.log c - (k₁ : ℝ) * Real.log (n : ℝ) + (a : ℝ) * (n : ℝ) * Real.log 2) /
        (n : ℝ) =
        Real.log c / (n : ℝ) - (k₁ : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) + (a : ℝ) * Real.log 2 := by
      field_simp [hn_pos.ne']
    rwa [hsimp] at hdiv
  · filter_upwards [hlo, hhi, eventually_ge_atTop 1] with n hn_lo hn_hi h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp h1)
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (a * n) := by positivity
    have hnk1_pos : (0 : ℝ) < (n : ℝ) ^ k₁ := by positivity
    have hnk2_pos : (0 : ℝ) < (n : ℝ) ^ k₂ := by positivity
    have hprod_pos : (0 : ℝ) < (n : ℝ) ^ k₁ * (X n : ℝ) := lt_of_lt_of_le (mul_pos hc h2_pos) hn_lo
    have hX_pos : (0 : ℝ) < (X n : ℝ) := pos_of_mul_pos_right hprod_pos hnk1_pos.le
    have hlog_le : Real.log (X n : ℝ) ≤ Real.log (C * (n : ℝ) ^ k₂ * (2 : ℝ) ^ (a * n)) :=
      Real.log_le_log hX_pos hn_hi
    rw [Real.log_mul (mul_pos hC hnk2_pos).ne' h2_pos.ne', Real.log_mul hC.ne' hnk2_pos.ne',
      Real.log_pow, Real.log_pow] at hlog_le
    have hle : Real.log (X n : ℝ) ≤
        Real.log C + (k₂ : ℝ) * Real.log (n : ℝ) + (a : ℝ) * (n : ℝ) * Real.log 2 := by
      push_cast at hlog_le
      linarith
    have hdiv := div_le_div_of_nonneg_right hle hn_pos.le
    have hsimp : (Real.log C + (k₂ : ℝ) * Real.log (n : ℝ) + (a : ℝ) * (n : ℝ) * Real.log 2) /
        (n : ℝ) =
        Real.log C / (n : ℝ) + (k₂ : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) + (a : ℝ) * Real.log 2 := by
      field_simp [hn_pos.ne']
    rwa [hsimp] at hdiv

/-- Hasse–Weil meromorphic continuation over `ℚ` with nonnegative integer order at `s = 1`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a

/-- Upper polynomial-slack bound on the dyadic descent product `X(n)` by `2^(a * n)`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = a →
    let X := fun n : ℕ ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ᶠ n : ℕ in atTop, (X n : ℝ) ≤ C * (n : ℝ) ^ k * (2 : ℝ) ^ (a * n)

/-- Lower polynomial-slack bound on the dyadic descent product `X(n)` by `2^(a * n)`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = a →
    let X := fun n : ℕ ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ (c : ℝ) (k : ℕ), 0 < c ∧
      ∀ᶠ n : ℕ in atTop, c * (2 : ℝ) ^ (a * n) ≤ (n : ℝ) ^ k * (X n : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4.H2 := by
  intro h1 h2 h3 E _
  obtain ⟨L, a, hL, hord⟩ := h1 E
  obtain ⟨C, k₂, hC, hhi⟩ := h2 E L a hL hord
  obtain ⟨c, k₁, hc, hlo⟩ := h3 E L a hL hord
  refine ⟨L, a, id, hL, hord, tendsto_id, ?_⟩
  exact log_slope_of_poly_geometric_bounds _ a hc hC k₁ k₂ hlo hhi

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1
