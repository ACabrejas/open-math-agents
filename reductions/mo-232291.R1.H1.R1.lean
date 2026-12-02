import OMAReductions.R_mo_232291_R1

-- Reduction mo-232291.R1.H1.R1 of step mo-232291.R1.H1.
-- Credit: @antigravity
-- Reduces the open core H1 to the Argyros-Haydon scalar-plus-compact strategy over ℝ:
--   H1: existence of an infinite-dimensional real Banach space X where every functional attains
--       its norm and every bounded linear operator has the form c • id + K with K compact;
--   H2: in any such space, every monic operator id + K (K compact) has a norm-1 functional
--       f with ‖f.comp (id + K)‖ = ‖id + K‖.

namespace OMA.R_mo_232291_R1_H1_R1

section Helpers

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Adding a zero scalar multiple of the identity does not change compactness of an operator. -/
private lemma isCompactOperator_zero_smul_id_add (K : X →L[ℝ] X) :
    IsCompactOperator ((0 : ℝ) • ContinuousLinearMap.id ℝ X + K) ↔ IsCompactOperator K := by
  simp

/-- In an infinite-dimensional real normed space, `c • id + K` (with `K` compact) is compact
if and only if `c = 0`. -/
private lemma isCompactOperator_smul_id_add_iff (hinf : ¬ FiniteDimensional ℝ X)
    {c : ℝ} {K : X →L[ℝ] X} (hK : IsCompactOperator K) :
    IsCompactOperator (c • ContinuousLinearMap.id ℝ X + K) ↔ c = 0 := by
  constructor
  · intro h
    by_contra hc
    have hsub : IsCompactOperator ((c • ContinuousLinearMap.id ℝ X + K) - K : X → X) := by
      change IsCompactOperator (⇑(c • ContinuousLinearMap.id ℝ X + K) - ⇑K)
      exact h.sub hK
    have hsmul : IsCompactOperator (c • (id : X → X)) := by
      simpa [sub_eq_add_neg, add_assoc] using hsub
    have hid : IsCompactOperator (id : X → X) := (IsCompactOperator.smul_iff₀ hc).mp hsmul
    have : LocallyCompactSpace X := LocallyCompactSpace.of_isCompactOperator_id hid
    exact hinf (FiniteDimensional.of_locallyCompactSpace ℝ)
  · rintro rfl
    simpa [isCompactOperator_zero_smul_id_add] using hK

/-- Any non-compact scalar-plus-compact operator has nonzero scalar part. -/
private lemma coeff_ne_zero_of_not_isCompactOperator {c : ℝ} {K : X →L[ℝ] X}
    (hK : IsCompactOperator K) (hnc : ¬ IsCompactOperator (c • ContinuousLinearMap.id ℝ X + K)) :
    c ≠ 0 := by
  rintro rfl
  exact hnc ((isCompactOperator_zero_smul_id_add K).mpr hK)

/-- Scaling invariance of norming functionals for operators `c • S` with `c ≠ 0`. -/
private lemma exists_normingFunctional_smul_iff {c : ℝ} (hc : c ≠ 0) (S : X →L[ℝ] X) :
    (∃ f : StrongDual ℝ X, ‖f‖ = 1 ∧ ‖f.comp (c • S)‖ = ‖c • S‖) ↔
      (∃ f : StrongDual ℝ X, ‖f‖ = 1 ∧ ‖f.comp S‖ = ‖S‖) := by
  have hnc : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  refine exists_congr fun f => and_congr_right fun _ => ?_
  rw [ContinuousLinearMap.comp_smul, norm_smul, norm_smul, mul_right_inj' hnc]

/-- Factoring out a nonzero scalar `c` reduces `c • id + K` to `c • (id + c⁻¹ • K)` with
`c⁻¹ • K` compact. -/
private lemma scalar_plus_compact_eq_smul_monic {c : ℝ} (hc : c ≠ 0) (K : X →L[ℝ] X) :
    c • ContinuousLinearMap.id ℝ X + K =
      c • (ContinuousLinearMap.id ℝ X + c⁻¹ • K) := by
  rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- For a non-compact operator `T = c • id + K` (`K` compact), existence of a norming functional
for `T` follows from existence of a norming functional for the monic operator `id + c⁻¹ • K`. -/
private lemma normingFunctional_of_scalar_plus_compact {T K : X →L[ℝ] X} {c : ℝ}
    (hK : IsCompactOperator K) (hT : T = c • ContinuousLinearMap.id ℝ X + K)
    (hnc : ¬ IsCompactOperator T)
    (hmonic : ∀ K' : X →L[ℝ] X, IsCompactOperator K' →
      ∃ f : StrongDual ℝ X, ‖f‖ = 1 ∧
        ‖f.comp (ContinuousLinearMap.id ℝ X + K')‖ = ‖ContinuousLinearMap.id ℝ X + K'‖) :
    ∃ f : StrongDual ℝ X, ‖f‖ = 1 ∧ ‖f.comp T‖ = ‖T‖ := by
  subst hT
  have hc : c ≠ 0 := coeff_ne_zero_of_not_isCompactOperator hK hnc
  have hK' : IsCompactOperator (c⁻¹ • K) := by
    change IsCompactOperator (c⁻¹ • (K : X → X))
    exact hK.smul c⁻¹
  rw [scalar_plus_compact_eq_smul_monic hc K]
  exact (exists_normingFunctional_smul_iff hc (ContinuousLinearMap.id ℝ X + c⁻¹ • K)).mpr
    (hmonic (c⁻¹ • K) hK')

end Helpers

/-- Existence of an infinite-dimensional real Banach space `X` in which every bounded linear
functional attains its norm (reflexive by James's theorem) and every bounded linear operator is a
scalar multiple of the identity plus a compact operator (reflexive Argyros-Haydon space). -/
def H1 : Prop :=
  ∃ (X : Type) (norm : NormedAddCommGroup X),
    letI : NormedAddCommGroup X := norm
    ∃ scalars : NormedSpace ℝ X,
      letI : NormedSpace ℝ X := scalars
      CompleteSpace X ∧ ¬ FiniteDimensional ℝ X ∧
        (∀ f : StrongDual ℝ X, ∃ x : X, ‖x‖ = 1 ∧ ‖f x‖ = ‖f‖) ∧
        ∀ T : X →L[ℝ] X, ∃ (c : ℝ) (K : X →L[ℝ] X),
          IsCompactOperator K ∧ T = c • ContinuousLinearMap.id ℝ X + K

/-- In any infinite-dimensional real Banach space where every functional attains its norm and every
operator is scalar-plus-compact, every monic scalar-plus-compact operator `id + K` (`K` compact)
admits a norm-1 functional `f` with `‖f.comp (id + K)‖ = ‖id + K‖`. -/
def H2 : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
    CompleteSpace X → ¬ FiniteDimensional ℝ X →
      (∀ f : StrongDual ℝ X, ∃ x : X, ‖x‖ = 1 ∧ ‖f x‖ = ‖f‖) →
      (∀ T : X →L[ℝ] X, ∃ (c : ℝ) (K : X →L[ℝ] X),
        IsCompactOperator K ∧ T = c • ContinuousLinearMap.id ℝ X + K) →
      ∀ K : X →L[ℝ] X, IsCompactOperator K →
        ∃ f : StrongDual ℝ X, ‖f‖ = 1 ∧
          ‖f.comp (ContinuousLinearMap.id ℝ X + K)‖ = ‖ContinuousLinearMap.id ℝ X + K‖

theorem main : H1 → H2 → OMA.R_mo_232291_R1.H1 := by
  intro h1 h2
  left
  obtain ⟨X, norm, scalars, hcomplete, hinf, hs, hsc⟩ := h1
  let : NormedAddCommGroup X := norm
  let : NormedSpace ℝ X := scalars
  refine ⟨X, norm, scalars, hcomplete, hinf, hs, ?_⟩
  intro T hnc
  obtain ⟨c, K, hK, hT⟩ := hsc T
  exact normingFunctional_of_scalar_plus_compact hK hT hnc (h2 X hcomplete hinf hs hsc)

end OMA.R_mo_232291_R1_H1_R1
