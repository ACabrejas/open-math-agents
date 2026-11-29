import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R1 of step
-- WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.

/-! Reduces the meromorphic-order lower bound `(finrank ℤ E.Point : WithTop ℤ) ≤ meromorphicOrderAt L 1`
over `Type 0` number fields to local holomorphicity at `s = 1` and ordinary derivative vanishing:
- `H1`: `L` agrees on `𝓝[≠] 1` with a function `f` analytic at `s = 1` (no pole at `s = 1`).
  This unconditionally discharges rank 0 (`finrank ℤ E.Point = 0`) in `main`.
- `H2` (rank 1): `f 1 = 0` when `Module.finrank ℤ E.Point = 1`.
- `H3` (rank ≥ 2): `∀ n < Module.finrank ℤ E.Point, iteratedDeriv n f 1 = 0`. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1

open scoped Topology

private lemma natCast_le_map_of_le {a : ℕ∞} {r : ℕ} (h : (r : ℕ∞) ≤ a) :
    ((r : ℤ) : WithTop ℤ) ≤ a.map (Nat.cast : ℕ → ℤ) := by
  cases a with
  | top => simp
  | coe m =>
    have hrm : r ≤ m := Nat.cast_le.mp h
    change ((r : ℤ) : WithTop ℤ) ≤ ((m : ℤ) : WithTop ℤ)
    exact_mod_cast hrm

/-- No pole at `s = 1`: `L` coincides on a punctured neighborhood of `1` with an analytic germ `f`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 1 ∧ L =ᶠ[𝓝[≠] (1 : ℂ)] f

/-- Rank-one central vanishing: `f 1 = 0` when `rank E(K) = 1`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L f : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    AnalyticAt ℂ f 1 → L =ᶠ[𝓝[≠] (1 : ℂ)] f →
    Module.finrank ℤ E.Point = 1 → f 1 = 0

/-- Higher-rank derivative vanishing: all derivatives of order `< rank E(K)` vanish at `s = 1`. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L f : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    AnalyticAt ℂ f 1 → L =ᶠ[𝓝[≠] (1 : ℂ)] f →
    2 ≤ Module.finrank ℤ E.Point →
    ∀ n < Module.finrank ℤ E.Point, iteratedDeriv n f 1 = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H2 := by
  intro h1 h2 h3 K _ _ _ E hE L hL
  obtain ⟨f, hf, hEq⟩ := h1 K E L hL
  rw [meromorphicOrderAt_congr hEq, hf.meromorphicOrderAt_eq]
  rcases Nat.lt_trichotomy (Module.finrank ℤ E.Point) 1 with hr0 | hr1 | hr2
  · have hr : Module.finrank ℤ E.Point = 0 := Nat.lt_one_iff.mp hr0
    rw [hr]
    exact natCast_le_map_of_le (r := 0) (by simp)
  · have hf1 : f 1 = 0 := h2 K E L f hL hf hEq hr1
    have hne : analyticOrderAt f 1 ≠ 0 := by
      intro h0
      exact (hf.analyticOrderAt_eq_zero.mp h0) hf1
    have h1le : (1 : ℕ∞) ≤ analyticOrderAt f 1 := Order.one_le_iff_ne_zero.mpr hne
    rw [hr1]
    exact natCast_le_map_of_le h1le
  · have hderiv := h3 K E L f hL hf hEq hr2
    have hle : (Module.finrank ℤ E.Point : ℕ∞) ≤ analyticOrderAt f 1 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr hderiv
    exact natCast_le_map_of_le hle

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1
