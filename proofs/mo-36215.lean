import OMAStatements.S_mo_36215

-- Problem: Exponential tails for a functional of a subcritical branching process.
-- Upstream: formal-conjectures statements/mo-36215.lean:0 (declaration OMA.S_mo_36215.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace OMA.Mo36215

lemma exp_sub_one_le_mul_exp {u : ℝ} (_hu : 0 ≤ u) :
    Real.exp u - 1 ≤ u * Real.exp u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h2 : (1 - u) * Real.exp u ≤ 1 := by
    calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linarith

lemma exp_le_inv_one_sub {u : ℝ} (hu : u < 1) :
    Real.exp u ≤ (1 - u)⁻¹ := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  calc Real.exp u = (Real.exp (-u))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (1 - u)⁻¹ := inv_anti₀ hpos h1

lemma exp_one_step_pointwise_le {y : ℝ} (hy : 0 ≤ y) :
    Real.exp ((1 / 10 : ℝ) * (y + Real.sqrt y)) ≤
      1 + (Real.exp (1 / 5) / 10) * Real.sqrt y + (1 / 5) * y * Real.exp ((1 / 5) * y) := by
  by_cases hy1 : y ≤ 1
  · have hsq : Real.sqrt y ≤ 1 := by
      calc Real.sqrt y ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hy1
        _ = 1 := Real.sqrt_one
    have hu_nn : 0 ≤ (1 / 10 : ℝ) * (y + Real.sqrt y) := by positivity
    have hu_le : (1 / 10 : ℝ) * (y + Real.sqrt y) ≤ 1 / 5 := by linarith
    have hexp_sub : Real.exp ((1 / 10 : ℝ) * (y + Real.sqrt y)) - 1 ≤
        (1 / 10 : ℝ) * (y + Real.sqrt y) * Real.exp (1 / 5) := by
      calc Real.exp ((1 / 10 : ℝ) * (y + Real.sqrt y)) - 1
          ≤ (1 / 10 : ℝ) * (y + Real.sqrt y) * Real.exp ((1 / 10 : ℝ) * (y + Real.sqrt y)) :=
            exp_sub_one_le_mul_exp hu_nn
        _ ≤ (1 / 10 : ℝ) * (y + Real.sqrt y) * Real.exp (1 / 5) := by
            gcongr
    have hexp_15 : Real.exp (1 / 5 : ℝ) ≤ 2 := by
      have := exp_le_inv_one_sub (by norm_num : (1 / 5 : ℝ) < 1)
      linarith
    have hexp_y : 1 ≤ Real.exp ((1 / 5 : ℝ) * y) := by
      rw [Real.one_le_exp_iff]
      positivity
    have hy_term : (1 / 10 : ℝ) * y * Real.exp (1 / 5) ≤ (1 / 5) * y * Real.exp ((1 / 5) * y) := by
      calc (1 / 10 : ℝ) * y * Real.exp (1 / 5)
          ≤ (1 / 10 : ℝ) * y * 2 := by gcongr
        _ = (1 / 5 : ℝ) * y * 1 := by ring
        _ ≤ (1 / 5 : ℝ) * y * Real.exp ((1 / 5) * y) := by gcongr
    linarith
  · push Not at hy1
    have hsq : Real.sqrt y ≤ y := by
      calc Real.sqrt y ≤ Real.sqrt (y * y) := by
            apply Real.sqrt_le_sqrt
            nlinarith
        _ = y := Real.sqrt_mul_self hy
    have h1 : Real.exp ((1 / 10 : ℝ) * (y + Real.sqrt y)) ≤ Real.exp ((1 / 5) * y) := by
      apply Real.exp_le_exp.mpr
      linarith
    have h2 : Real.exp ((1 / 5 : ℝ) * y) - 1 ≤ (1 / 5) * y * Real.exp ((1 / 5) * y) :=
      exp_sub_one_le_mul_exp (by positivity)
    have h3 : 0 ≤ (Real.exp (1 / 5) / 10) * Real.sqrt y := by positivity
    linarith

lemma sqrt_le_amgm {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    Real.sqrt y ≤ y / (2 * t) + t / 2 := by
  have hsq : 0 ≤ (Real.sqrt y - t) ^ 2 := sq_nonneg _
  have hsq2 : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy
  have hmul : 2 * t * Real.sqrt y ≤ y + t ^ 2 := by nlinarith
  calc Real.sqrt y = (2 * t * Real.sqrt y) / (2 * t) := by field_simp
    _ ≤ (y + t ^ 2) / (2 * t) := by gcongr
    _ = y / (2 * t) + t / 2 := by field_simp

lemma lintegral_poisson_exp (r : ℝ≥0) (α : ℝ) :
    ∫⁻ k : ℕ, ENNReal.ofReal (Real.exp (α * k)) ∂(poissonMeasure r) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp α - 1))) := by
  rw [lintegral_countable']
  simp_rw [poissonMeasure_singleton]
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (Real.exp (α * k)) * ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / Nat.factorial k) =
      ENNReal.ofReal (Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp α) ^ k / Nat.factorial k)) := by
    intro k
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) α]
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg]
  · congr 1
    rw [tsum_mul_left]
    have hexp_hs : HasSum (fun k : ℕ => ((r : ℝ) * Real.exp α) ^ k / Nat.factorial k)
        (Real.exp ((r : ℝ) * Real.exp α)) := by
      simpa [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp α)
    rw [hexp_hs.tsum_eq, ← Real.exp_add]
    congr 1
    ring
  · intro k
    positivity
  · exact (Real.summable_pow_div_factorial ((r : ℝ) * Real.exp α)).mul_left _

lemma lintegral_poisson_mul_exp (r : ℝ≥0) (α : ℝ) :
    ∫⁻ k : ℕ, ENNReal.ofReal ((k : ℝ) * Real.exp (α * k)) ∂(poissonMeasure r) =
      ENNReal.ofReal ((r : ℝ) * Real.exp α * Real.exp ((r : ℝ) * (Real.exp α - 1))) := by
  rw [lintegral_countable']
  simp_rw [poissonMeasure_singleton]
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal ((k : ℝ) * Real.exp (α * k)) *
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / Nat.factorial k) =
      ENNReal.ofReal ((k : ℝ) * Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp α) ^ k / Nat.factorial k)) := by
    intro k
    have hnn : 0 ≤ (k : ℝ) * Real.exp (α * k) := by positivity
    rw [← ENNReal.ofReal_mul hnn]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) α]
    ring
  simp_rw [hterm]
  have hsumm : Summable (fun k : ℕ =>
      (k : ℝ) * Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp α) ^ k / Nat.factorial k)) := by
    have hshift : Summable (fun k : ℕ =>
        (r : ℝ) * Real.exp α * Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp α) ^ k / Nat.factorial k)) :=
      (Real.summable_pow_div_factorial _).mul_left _
    rw [← summable_nat_add_iff 1]
    refine hshift.congr (fun k => ?_)
    simp only [Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul, pow_succ']
    field_simp
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm]
  congr 1
  refine HasSum.tsum_eq ?_
  rw [← hasSum_nat_add_iff' 1]
  have hzero : ((0 : ℕ) : ℝ) * Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp α) ^ 0 / Nat.factorial 0) = 0 := by
    simp
  rw [Finset.sum_range_one, hzero, sub_zero]
  have hexp_hs : HasSum (fun k : ℕ => ((r : ℝ) * Real.exp α) ^ k / Nat.factorial k) (Real.exp ((r : ℝ) * Real.exp α)) := by
    simpa [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp α)
  have hsum_shift : HasSum (fun k : ℕ =>
      ((k + 1 : ℕ) : ℝ) * Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp α) ^ (k + 1) / Nat.factorial (k + 1)))
      ((r : ℝ) * Real.exp α * Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * Real.exp α)) := by
    have h0 := hexp_hs.mul_left ((r : ℝ) * Real.exp α * Real.exp (-(r : ℝ)))
    refine h0.congr_fun (fun k => ?_)
    simp only [Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul, pow_succ']
    field_simp
  have heq : (r : ℝ) * Real.exp α * Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * Real.exp α) =
      (r : ℝ) * Real.exp α * Real.exp ((r : ℝ) * (Real.exp α - 1)) := by
    calc (r : ℝ) * Real.exp α * Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * Real.exp α)
        = (r : ℝ) * Real.exp α * (Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * Real.exp α)) := by ring
      _ = (r : ℝ) * Real.exp α * Real.exp ((r : ℝ) * (Real.exp α - 1)) := by
          rw [← Real.exp_add]
          congr 2
          ring
  rw [← heq]
  exact hsum_shift

lemma lintegral_pi_fin_prod :
    ∀ (K : ℕ) (μ : Fin K → Measure ℕ) [∀ i, IsProbabilityMeasure (μ i)]
      (f : Fin K → ℕ → ℝ≥0∞),
      ∫⁻ w : Fin K → ℕ, ∏ i : Fin K, f i (w i) ∂(Measure.pi μ) =
        ∏ i : Fin K, ∫⁻ k : ℕ, f i k ∂(μ i) := by
  intro K
  induction K with
  | zero =>
    intro μ _ f
    simp
  | succ K ih =>
    intro μ _ f
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove μ 0
    let g : ℕ × (Fin K → ℕ) → ℝ≥0∞ := fun p => f 0 p.1 * ∏ i : Fin K, f i.succ (p.2 i)
    have hmeas_g : Measurable g := by
      refine Measurable.mul (measurable_from_top.comp measurable_fst) ?_
      refine Finset.measurable_prod _ (fun i _ => ?_)
      exact measurable_from_top.comp ((measurable_pi_apply i).comp measurable_snd)
    have hcomp : (fun w : Fin (K + 1) → ℕ => ∏ i : Fin (K + 1), f i (w i)) =
        fun w => g (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℕ) 0 w) := by
      ext w
      dsimp [g]
      rw [Fin.prod_univ_succ]
      rfl
    rw [hcomp, ← lintegral_map hmeas_g hmp.measurable, hmp.map_eq]
    rw [lintegral_prod _ hmeas_g.aemeasurable]
    have hmeas_tail : Measurable (fun y : Fin K → ℕ => ∏ i : Fin K, f i.succ (y i)) :=
      Finset.measurable_prod _ (fun i _ => measurable_from_top.comp (measurable_pi_apply i))
    dsimp only [g]
    simp_rw [lintegral_const_mul _ hmeas_tail, Fin.succAbove_zero]
    rw [ih (fun i => μ i.succ) (fun i => f i.succ)]
    rw [lintegral_mul_const _ measurable_from_top]
    rw [Fin.prod_univ_succ]

def finEquivRange (K : ℕ) : Fin K ≃ ↥(Finset.range K) where
  toFun i := ⟨i.1, Finset.mem_range.mpr i.2⟩
  invFun i := ⟨i.1, Finset.mem_range.mp i.2⟩
  left_inv i := by cases i; rfl
  right_inv i := by cases i; rfl

lemma lintegral_infinitePi_range_prod (μ : ℕ → Measure ℕ) [∀ i, IsProbabilityMeasure (μ i)]
    (K : ℕ) (f : ℕ → ℕ → ℝ≥0∞) :
    ∫⁻ v : ℕ → ℕ, ∏ i ∈ Finset.range K, f i (v i) ∂(Measure.infinitePi μ) =
      ∏ i ∈ Finset.range K, ∫⁻ k : ℕ, f i k ∂(μ i) := by
  let e := finEquivRange K
  have hmp_congr := MeasureTheory.measurePreserving_piCongrLeft
    (fun i : ↥(Finset.range K) => μ i.1) e
  let h : (↥(Finset.range K) → ℕ) → ℝ≥0∞ := fun w => ∏ i : ↥(Finset.range K), f i.1 (w i)
  have hmeas_h : Measurable h := by
    refine Finset.measurable_prod _ (fun i _ => ?_)
    exact measurable_from_top.comp (measurable_pi_apply i)
  have hcomp1 : (fun v : ℕ → ℕ => ∏ i ∈ Finset.range K, f i (v i)) =
      fun v => h ((Finset.range K).restrict v) := by
    ext v
    dsimp [h, Finset.restrict]
    rw [Finset.prod_attach (Finset.range K) (fun i => f i (v i))]
  have hlin_rest : ∫⁻ v : ℕ → ℕ, h ((Finset.range K).restrict v) ∂(Measure.infinitePi μ) =
      ∫⁻ w : ↥(Finset.range K) → ℕ, h w ∂(Measure.pi fun i : ↥(Finset.range K) => μ i.1) :=
    MeasureTheory.lintegral_restrict_infinitePi (μ := μ) (s := Finset.range K) hmeas_h
  rw [hcomp1, hlin_rest]
  rw [← hmp_congr.map_eq, lintegral_map hmeas_h hmp_congr.measurable]
  have hcomp2 : (fun w : Fin K → ℕ =>
      h (MeasurableEquiv.piCongrLeft (fun _ : ↥(Finset.range K) => ℕ) e w)) =
      fun w => ∏ i : Fin K, f i.1 (w i) := by
    ext w
    dsimp only [h]
    refine (Fintype.prod_equiv e (fun i : Fin K => f i.1 (w i))
      (fun j : ↥(Finset.range K) =>
        f j.1 (MeasurableEquiv.piCongrLeft (fun _ : ↥(Finset.range K) => ℕ) e w j))
      (fun i => ?_)).symm
    have hval : MeasurableEquiv.piCongrLeft (fun _ : ↥(Finset.range K) => ℕ) e w (e i) = w i :=
      @Equiv.piCongrLeft_apply_apply _ _ (fun _ : ↥(Finset.range K) => ℕ) e w i
    rw [hval]
    rfl
  rw [hcomp2, lintegral_pi_fin_prod K (fun i => μ (e i).1) (fun i k => f i.1 k)]
  have hprod_eq : (∏ i : Fin K, ∫⁻ k : ℕ, f i.1 k ∂(μ (e i).1)) =
      ∏ i : Fin K, ∫⁻ k : ℕ, f i.1 k ∂(μ i.1) := rfl
  rw [hprod_eq, Fin.prod_univ_eq_prod_range (fun i => ∫⁻ k : ℕ, f i k ∂(μ i)) K]

noncomputable def Y_fin (m : ℕ → ℝ≥0) (K : ℕ) (v : ℕ → ℕ) : ℝ :=
  ∑ i ∈ Finset.range K, (m i : ℝ) * (v i : ℝ)

lemma Y_fin_nonneg (m : ℕ → ℝ≥0) (K : ℕ) (v : ℕ → ℕ) : 0 ≤ Y_fin m K v := by
  unfold Y_fin
  positivity

lemma measurable_Y_fin (m : ℕ → ℝ≥0) (K : ℕ) : Measurable (Y_fin m K) := by
  unfold Y_fin
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact measurable_const.mul (measurable_from_top.comp (measurable_pi_apply i))

lemma lintegral_counts_finset_exp (m : ℕ → ℝ≥0) (s : ℝ≥0) (α : ℝ) (K : ℕ) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (α * Y_fin m K v)) ∂(OMA.S_mo_36215.counts m s) =
      ENNReal.ofReal (Real.exp ((s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) * (Real.exp (α * m i) - 1))) := by
  have hcomp : (fun v : ℕ → ℕ => ENNReal.ofReal (Real.exp (α * Y_fin m K v))) =
      fun v => ∏ i ∈ Finset.range K, ENNReal.ofReal (Real.exp (α * (m i : ℝ) * (v i : ℝ))) := by
    ext v
    unfold Y_fin
    rw [Finset.mul_sum, Real.exp_sum]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    congr 2
    ring
  rw [hcomp, OMA.S_mo_36215.counts,
    lintegral_infinitePi_range_prod (fun i => poissonMeasure (s * m i)) K
      (fun i k => ENNReal.ofReal (Real.exp (α * (m i : ℝ) * (k : ℝ))))]
  simp_rw [lintegral_poisson_exp]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
  congr 1
  rw [← Real.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

lemma lintegral_counts_finset_mul_exp (m : ℕ → ℝ≥0) (s : ℝ≥0) (α : ℝ) (K : ℕ) :
    ∫⁻ v, ENNReal.ofReal (Y_fin m K v * Real.exp (α * Y_fin m K v)) ∂(OMA.S_mo_36215.counts m s) =
      ENNReal.ofReal (((s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) ^ 2 * Real.exp (α * m i)) *
        Real.exp ((s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) * (Real.exp (α * m i) - 1))) := by
  have hsplit : (fun v : ℕ → ℕ => ENNReal.ofReal (Y_fin m K v * Real.exp (α * Y_fin m K v))) =
      fun v => ∑ i ∈ Finset.range K,
        ENNReal.ofReal ((m i : ℝ) * (v i : ℝ) * Real.exp (α * Y_fin m K v)) := by
    ext v
    unfold Y_fin
    rw [Finset.sum_mul]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  have hmeas_term : ∀ i ∈ Finset.range K,
      Measurable (fun v : ℕ → ℕ => ENNReal.ofReal ((m i : ℝ) * (v i : ℝ) * Real.exp (α * Y_fin m K v))) := by
    intro i _
    exact ENNReal.continuous_ofReal.measurable.comp
      ((measurable_const.mul (measurable_from_top.comp (measurable_pi_apply i))).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_Y_fin m K))))
  rw [hsplit, lintegral_finsetSum (Finset.range K) (fun i hi => hmeas_term i hi)]
  have hterm : ∀ i ∈ Finset.range K,
      ∫⁻ v, ENNReal.ofReal ((m i : ℝ) * (v i : ℝ) * Real.exp (α * Y_fin m K v))
        ∂(OMA.S_mo_36215.counts m s) =
      ENNReal.ofReal ((s : ℝ) * (m i : ℝ) ^ 2 * Real.exp (α * m i) *
        Real.exp ((s : ℝ) * ∑ j ∈ Finset.range K, (m j : ℝ) * (Real.exp (α * m j) - 1))) := by
    intro i hi
    let F : ℕ → ℕ → ℝ≥0∞ := fun j k =>
      if j = i then ENNReal.ofReal ((m j : ℝ) * (k : ℝ) * Real.exp (α * m j * k))
      else ENNReal.ofReal (Real.exp (α * m j * k))
    have hprod : (fun v : ℕ → ℕ => ENNReal.ofReal ((m i : ℝ) * (v i : ℝ) * Real.exp (α * Y_fin m K v))) =
        fun v => ∏ j ∈ Finset.range K, F j (v j) := by
      ext v
      have hY : Real.exp (α * Y_fin m K v) = ∏ j ∈ Finset.range K, Real.exp (α * m j * (v j : ℝ)) := by
        unfold Y_fin
        rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        congr 1
        ring
      rw [hY, ← Finset.mul_prod_erase (Finset.range K) (fun j => Real.exp (α * m j * (v j : ℝ))) hi]
      rw [← mul_assoc]
      rw [ENNReal.ofReal_mul (by positivity)]
      rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le)]
      rw [← Finset.mul_prod_erase (Finset.range K) (fun j => F j (v j)) hi]
      congr 1
      · simp [F]
      · refine Finset.prod_congr rfl (fun j hj => ?_)
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        simp [F, hne]
    rw [hprod, OMA.S_mo_36215.counts,
      lintegral_infinitePi_range_prod (fun j => poissonMeasure (s * m j)) K F]
    rw [← Finset.mul_prod_erase (Finset.range K) _ hi]
    have hi_int : ∫⁻ k : ℕ, F i k ∂(poissonMeasure (s * m i)) =
        ENNReal.ofReal ((s : ℝ) * (m i : ℝ) ^ 2 * Real.exp (α * m i)) *
          ENNReal.ofReal (Real.exp (((s * m i : ℝ≥0) : ℝ) * (Real.exp (α * m i) - 1))) := by
      simp only [F, ↓reduceIte]
      have hfactor : (fun k : ℕ => ENNReal.ofReal ((m i : ℝ) * (k : ℝ) * Real.exp (α * m i * k))) =
          fun k : ℕ => ENNReal.ofReal (m i : ℝ) * ENNReal.ofReal ((k : ℝ) * Real.exp ((α * m i) * k)) := by
        ext k
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      rw [hfactor, lintegral_const_mul _ measurable_from_top, lintegral_poisson_mul_exp]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      ring
    have hj_int : ∏ j ∈ (Finset.range K).erase i, ∫⁻ k : ℕ, F j k ∂(poissonMeasure (s * m j)) =
        ∏ j ∈ (Finset.range K).erase i,
          ENNReal.ofReal (Real.exp (((s * m j : ℝ≥0) : ℝ) * (Real.exp (α * m j) - 1))) := by
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [F, hne, ↓reduceIte]
      have hlin := lintegral_poisson_exp (s * m j) (α * m j)
      simpa [mul_assoc] using hlin
    rw [hi_int, hj_int, mul_assoc]
    rw [Finset.mul_prod_erase (Finset.range K)
      (fun j => ENNReal.ofReal (Real.exp (((s * m j : ℝ≥0) : ℝ) * (Real.exp (α * m j) - 1)))) hi]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le)]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
  congr 1
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => by ring)

lemma lintegral_counts_finset_self (m : ℕ → ℝ≥0) (s : ℝ≥0) (K : ℕ) :
    ∫⁻ v, ENNReal.ofReal (Y_fin m K v) ∂(OMA.S_mo_36215.counts m s) =
      ENNReal.ofReal ((s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) ^ 2) := by
  have h := lintegral_counts_finset_mul_exp m s 0 K
  simpa using h

lemma lintegral_counts_finset_sqrt (m : ℕ → ℝ≥0)
    (hm_sum : ∑' i, (m i : ℝ) ^ 2 < 1 / 10) (hm_summ : Summable (fun i => (m i : ℝ) ^ 2))
    (s : ℝ≥0) (K : ℕ) :
    ∫⁻ v, ENNReal.ofReal (Real.sqrt (Y_fin m K v)) ∂(OMA.S_mo_36215.counts m s) ≤
      ENNReal.ofReal (Real.sqrt ((s : ℝ) / 10)) := by
  have hsum_le : ∑ i ∈ Finset.range K, (m i : ℝ) ^ 2 ≤ 1 / 10 := by
    have h1 : ∑ i ∈ Finset.range K, (m i : ℝ) ^ 2 ≤ ∑' i, (m i : ℝ) ^ 2 :=
      hm_summ.sum_le_tsum (Finset.range K) (fun _ _ => sq_nonneg _)
    linarith
  by_cases hs : (s : ℝ) = 0
  · have hs0 : s = 0 := NNReal.coe_eq_zero.mp hs
    subst hs0
    have hself : ∫⁻ v, ENNReal.ofReal (Y_fin m K v) ∂(OMA.S_mo_36215.counts m 0) = 0 := by
      rw [lintegral_counts_finset_self]
      simp
    have h0 : ∀ ε : ℝ, 0 < ε →
        ∫⁻ v, ENNReal.ofReal (Real.sqrt (Y_fin m K v)) ∂(OMA.S_mo_36215.counts m 0) ≤
          ENNReal.ofReal (ε / 2) := by
      intro ε hε
      have hle : (fun v : ℕ → ℕ => ENNReal.ofReal (Real.sqrt (Y_fin m K v))) ≤
          fun v => ENNReal.ofReal ((2 * ε)⁻¹) * ENNReal.ofReal (Y_fin m K v) + ENNReal.ofReal (ε / 2) := by
        intro v
        dsimp only
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg (by positivity) (Y_fin_nonneg m K v)) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h := sqrt_le_amgm (Y_fin_nonneg m K v) hε
        linarith [show (2 * ε)⁻¹ * Y_fin m K v = Y_fin m K v / (2 * ε) by ring]
      calc ∫⁻ v, ENNReal.ofReal (Real.sqrt (Y_fin m K v)) ∂(OMA.S_mo_36215.counts m 0)
          ≤ ∫⁻ v, (ENNReal.ofReal ((2 * ε)⁻¹) * ENNReal.ofReal (Y_fin m K v) + ENNReal.ofReal (ε / 2))
            ∂(OMA.S_mo_36215.counts m 0) := lintegral_mono hle
        _ = ENNReal.ofReal ((2 * ε)⁻¹) *
              ∫⁻ v, ENNReal.ofReal (Y_fin m K v) ∂(OMA.S_mo_36215.counts m 0) +
              ENNReal.ofReal (ε / 2) := by
            have hmeas_Y : Measurable (fun v => ENNReal.ofReal (Y_fin m K v)) :=
              ENNReal.continuous_ofReal.measurable.comp (measurable_Y_fin m K)
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmeas_Y]
            simp [OMA.S_mo_36215.counts]
        _ = ENNReal.ofReal (ε / 2) := by rw [hself]; simp
    have hzero : ∫⁻ v, ENNReal.ofReal (Real.sqrt (Y_fin m K v)) ∂(OMA.S_mo_36215.counts m 0) = 0 := by
      rw [← le_zero_iff]
      refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
      have := h0 (2 * (ε : ℝ)) (by positivity)
      simpa using this
    rw [hzero]
    exact zero_le
  · have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne s.coe_nonneg (Ne.symm hs)
    let t : ℝ := Real.sqrt ((s : ℝ) / 10)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have hle : (fun v : ℕ → ℕ => ENNReal.ofReal (Real.sqrt (Y_fin m K v))) ≤
        fun v => ENNReal.ofReal ((2 * t)⁻¹) * ENNReal.ofReal (Y_fin m K v) + ENNReal.ofReal (t / 2) := by
      intro v
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg (by positivity) (Y_fin_nonneg m K v)) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h := sqrt_le_amgm (Y_fin_nonneg m K v) ht_pos
      linarith [show (2 * t)⁻¹ * Y_fin m K v = Y_fin m K v / (2 * t) by ring]
    calc ∫⁻ v, ENNReal.ofReal (Real.sqrt (Y_fin m K v)) ∂(OMA.S_mo_36215.counts m s)
        ≤ ∫⁻ v, (ENNReal.ofReal ((2 * t)⁻¹) * ENNReal.ofReal (Y_fin m K v) + ENNReal.ofReal (t / 2))
          ∂(OMA.S_mo_36215.counts m s) := lintegral_mono hle
      _ = ENNReal.ofReal ((2 * t)⁻¹) *
            ∫⁻ v, ENNReal.ofReal (Y_fin m K v) ∂(OMA.S_mo_36215.counts m s) +
            ENNReal.ofReal (t / 2) := by
          have hmeas_Y : Measurable (fun v => ENNReal.ofReal (Y_fin m K v)) :=
            ENNReal.continuous_ofReal.measurable.comp (measurable_Y_fin m K)
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmeas_Y]
          simp [OMA.S_mo_36215.counts]
      _ = ENNReal.ofReal ((2 * t)⁻¹ * ((s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) ^ 2) + t / 2) := by
          rw [lintegral_counts_finset_self]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ((2 * t)⁻¹ * ((s : ℝ) * (1 / 10)) + t / 2) := by
          apply ENNReal.ofReal_le_ofReal
          gcongr
      _ = ENNReal.ofReal t := by
          congr 1
          have ht2 : t ^ 2 = (s : ℝ) / 10 := Real.sq_sqrt (by positivity)
          field_simp
          linarith

lemma one_step_finset_bound (m : ℕ → ℝ≥0)
    (hm_summ : Summable (fun i => (m i : ℝ) ^ 2)) (hm_sum : ∑' i, (m i : ℝ) ^ 2 < 1 / 10)
    (s : ℝ≥0) (K : ℕ) :
    ∫⁻ v, ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * (Y_fin m K v + Real.sqrt (Y_fin m K v))))
      ∂(OMA.S_mo_36215.counts m s) ≤
      ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * (s : ℝ) + (1 / 20 : ℝ) * Real.sqrt (s : ℝ))) := by
  have hm_sq_le : ∀ i, (m i : ℝ) ^ 2 ≤ 1 / 10 := fun i => by
    have h1 : (m i : ℝ) ^ 2 ≤ ∑' j, (m j : ℝ) ^ 2 :=
      hm_summ.le_tsum i (fun _ _ => sq_nonneg _)
    linarith
  have hm_le : ∀ i, (m i : ℝ) ≤ 1 / 3 := fun i => by
    have h1 := hm_sq_le i
    nlinarith [(m i).coe_nonneg]
  have hm_sum_K : ∑ i ∈ Finset.range K, (m i : ℝ) ^ 2 ≤ 1 / 10 := by
    have h1 := hm_summ.sum_le_tsum (Finset.range K) (fun _ _ => sq_nonneg _)
    linarith
  by_cases hs1 : (s : ℝ) ≤ 1
  · have hpt : ∀ v,
        ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * (Y_fin m K v + Real.sqrt (Y_fin m K v)))) ≤
        ENNReal.ofReal 1 +
          ENNReal.ofReal (Real.exp (1 / 5) / 10) * ENNReal.ofReal (Real.sqrt (Y_fin m K v)) +
          ENNReal.ofReal (1 / 5) * ENNReal.ofReal (Y_fin m K v * Real.exp ((1 / 5) * Y_fin m K v)) := by
      intro v
      have hme_nn : 0 ≤ Y_fin m K v * Real.exp ((1 / 5) * Y_fin m K v) :=
        mul_nonneg (Y_fin_nonneg m K v) (Real.exp_pos _).le
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add zero_le_one (by positivity),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hme_nn)]
      apply ENNReal.ofReal_le_ofReal
      linarith [exp_one_step_pointwise_le (Y_fin_nonneg m K v)]
    have hlin : ∫⁻ v, ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * (Y_fin m K v + Real.sqrt (Y_fin m K v))))
        ∂(OMA.S_mo_36215.counts m s) ≤
        1 + ENNReal.ofReal (Real.exp (1 / 5) / 10) *
          ENNReal.ofReal (Real.sqrt ((s : ℝ) / 10)) +
          ENNReal.ofReal (1 / 5) *
            ENNReal.ofReal (((s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) ^ 2 * Real.exp ((1 / 5) * m i)) *
              Real.exp ((s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) * (Real.exp ((1 / 5) * m i) - 1))) := by
      calc ∫⁻ v, ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * (Y_fin m K v + Real.sqrt (Y_fin m K v))))
            ∂(OMA.S_mo_36215.counts m s)
          ≤ ∫⁻ v, (ENNReal.ofReal 1 +
              ENNReal.ofReal (Real.exp (1 / 5) / 10) * ENNReal.ofReal (Real.sqrt (Y_fin m K v)) +
              ENNReal.ofReal (1 / 5) * ENNReal.ofReal (Y_fin m K v * Real.exp ((1 / 5) * Y_fin m K v)))
            ∂(OMA.S_mo_36215.counts m s) := lintegral_mono hpt
        _ = 1 + ENNReal.ofReal (Real.exp (1 / 5) / 10) *
              ∫⁻ v, ENNReal.ofReal (Real.sqrt (Y_fin m K v)) ∂(OMA.S_mo_36215.counts m s) +
              ENNReal.ofReal (1 / 5) *
                ∫⁻ v, ENNReal.ofReal (Y_fin m K v * Real.exp ((1 / 5) * Y_fin m K v))
                  ∂(OMA.S_mo_36215.counts m s) := by
            have hmeas_sq : Measurable (fun v => ENNReal.ofReal (Real.sqrt (Y_fin m K v))) :=
              ENNReal.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp (measurable_Y_fin m K))
            have hmeas_me : Measurable (fun v => ENNReal.ofReal (Y_fin m K v * Real.exp ((1 / 5) * Y_fin m K v))) :=
              ENNReal.continuous_ofReal.measurable.comp
                ((measurable_Y_fin m K).mul (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_Y_fin m K))))
            have hmeas_csq : Measurable (fun v =>
                ENNReal.ofReal (Real.exp (1 / 5) / 10) * ENNReal.ofReal (Real.sqrt (Y_fin m K v))) :=
              measurable_const.mul hmeas_sq
            have hmeas_cme : Measurable (fun v =>
                ENNReal.ofReal (1 / 5) * ENNReal.ofReal (Y_fin m K v * Real.exp ((1 / 5) * Y_fin m K v))) :=
              measurable_const.mul hmeas_me
            rw [lintegral_add_right _ hmeas_cme,
              lintegral_add_left measurable_const _]
            rw [lintegral_const_mul _ hmeas_sq, lintegral_const_mul _ hmeas_me]
            simp [OMA.S_mo_36215.counts]
        _ ≤ _ := by
            gcongr
            · exact lintegral_counts_finset_sqrt m hm_sum hm_summ s K
            · rw [lintegral_counts_finset_mul_exp]
    have hexp_15 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
      have := exp_le_inv_one_sub (by norm_num : (1 / 5 : ℝ) < 1)
      linarith
    have hexp_115 : ∀ i, Real.exp ((1 / 5 : ℝ) * m i) ≤ 15 / 14 := fun i => by
      have h1 : (1 / 5 : ℝ) * m i ≤ 1 / 15 := by linarith [hm_le i]
      calc Real.exp ((1 / 5 : ℝ) * m i) ≤ Real.exp (1 / 15) := Real.exp_le_exp.mpr h1
        _ ≤ (1 - (1 / 15 : ℝ))⁻¹ := exp_le_inv_one_sub (by norm_num)
        _ = 15 / 14 := by norm_num
    have hsum1 : ∑ i ∈ Finset.range K, (m i : ℝ) ^ 2 * Real.exp ((1 / 5) * m i) ≤ 3 / 28 := by
      calc ∑ i ∈ Finset.range K, (m i : ℝ) ^ 2 * Real.exp ((1 / 5) * m i)
          ≤ ∑ i ∈ Finset.range K, (m i : ℝ) ^ 2 * (15 / 14) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            gcongr
            exact hexp_115 i
        _ = (∑ i ∈ Finset.range K, (m i : ℝ) ^ 2) * (15 / 14) := by rw [Finset.sum_mul]
        _ ≤ (1 / 10 : ℝ) * (15 / 14) := by gcongr
        _ = 3 / 28 := by norm_num
    have hsum2 : ∑ i ∈ Finset.range K, (m i : ℝ) * (Real.exp ((1 / 5) * m i) - 1) ≤ 3 / 140 := by
      calc ∑ i ∈ Finset.range K, (m i : ℝ) * (Real.exp ((1 / 5) * m i) - 1)
          ≤ ∑ i ∈ Finset.range K, (m i : ℝ) * ((1 / 5 : ℝ) * m i * Real.exp ((1 / 5) * m i)) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            gcongr
            exact exp_sub_one_le_mul_exp (by positivity)
        _ = (1 / 5 : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) ^ 2 * Real.exp ((1 / 5) * m i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => by ring)
        _ ≤ (1 / 5 : ℝ) * (3 / 28) := by gcongr
        _ = 3 / 140 := by norm_num
    have hexp_s : Real.exp ((s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) * (Real.exp ((1 / 5) * m i) - 1)) ≤ 2 := by
      have harg : (s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) * (Real.exp ((1 / 5) * m i) - 1) ≤ 3 / 140 := by
        calc (s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) * (Real.exp ((1 / 5) * m i) - 1)
            ≤ 1 * (3 / 140) := by
              refine mul_le_mul hs1 hsum2 ?_ zero_le_one
              refine Finset.sum_nonneg (fun i _ => ?_)
              have : 0 ≤ Real.exp ((1 / 5 : ℝ) * m i) - 1 := by
                linarith [Real.one_le_exp (by positivity : 0 ≤ (1 / 5 : ℝ) * m i)]
              positivity
          _ = 3 / 140 := one_mul _
      calc Real.exp ((s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) * (Real.exp ((1 / 5) * m i) - 1))
          ≤ Real.exp (3 / 140) := Real.exp_le_exp.mpr harg
        _ ≤ (1 - (3 / 140 : ℝ))⁻¹ := exp_le_inv_one_sub (by norm_num)
        _ ≤ 2 := by norm_num
    have hsqrt_10 : Real.sqrt ((s : ℝ) / 10) ≤ (2 / 5 : ℝ) * Real.sqrt (s : ℝ) := by
      rw [Real.sqrt_div s.coe_nonneg]
      have h10 : (5 / 2 : ℝ) ≤ Real.sqrt 10 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hpos : 0 < Real.sqrt 10 := by positivity
      calc Real.sqrt (s : ℝ) / Real.sqrt 10 ≤ Real.sqrt (s : ℝ) / (5 / 2) := by
            gcongr
        _ = (2 / 5 : ℝ) * Real.sqrt (s : ℝ) := by ring
    have hnum_sqrt : (Real.exp (1 / 5) / 10) * Real.sqrt ((s : ℝ) / 10) ≤ (1 / 20 : ℝ) * Real.sqrt (s : ℝ) := by
      calc (Real.exp (1 / 5) / 10) * Real.sqrt ((s : ℝ) / 10)
          ≤ ((5 / 4) / 10) * ((2 / 5 : ℝ) * Real.sqrt (s : ℝ)) := by gcongr
        _ = (1 / 20 : ℝ) * Real.sqrt (s : ℝ) := by ring
    have hnum_s : (1 / 5 : ℝ) *
        (((s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) ^ 2 * Real.exp ((1 / 5) * m i)) *
          Real.exp ((s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) * (Real.exp ((1 / 5) * m i) - 1))) ≤
        (1 / 10 : ℝ) * (s : ℝ) := by
      calc (1 / 5 : ℝ) *
            (((s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) ^ 2 * Real.exp ((1 / 5) * m i)) *
              Real.exp ((s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) * (Real.exp ((1 / 5) * m i) - 1)))
          ≤ (1 / 5 : ℝ) * (((s : ℝ) * (3 / 28)) * 2) := by
            gcongr
        _ ≤ (1 / 10 : ℝ) * (s : ℝ) := by nlinarith [s.coe_nonneg]
    refine hlin.trans ?_
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hadd1 := Real.add_one_le_exp ((1 / 10 : ℝ) * (s : ℝ) + (1 / 20 : ℝ) * Real.sqrt (s : ℝ))
    linarith
  · push Not at hs1
    have h1_le_sqrt : 1 ≤ Real.sqrt (s : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hs1.le
    have hpt : ∀ v,
        ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * (Y_fin m K v + Real.sqrt (Y_fin m K v)))) ≤
        ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * Real.sqrt (s : ℝ))) *
          ENNReal.ofReal (Real.exp ((3 / 20 : ℝ) * Y_fin m K v)) := by
      intro v
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hsq : Real.sqrt (Y_fin m K v) ≤ Y_fin m K v / 2 + 1 / 2 := by
        have h := sqrt_le_amgm (Y_fin_nonneg m K v) zero_lt_one
        linarith
      linarith
    calc ∫⁻ v, ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * (Y_fin m K v + Real.sqrt (Y_fin m K v))))
          ∂(OMA.S_mo_36215.counts m s)
        ≤ ∫⁻ v, ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * Real.sqrt (s : ℝ))) *
            ENNReal.ofReal (Real.exp ((3 / 20 : ℝ) * Y_fin m K v))
          ∂(OMA.S_mo_36215.counts m s) := lintegral_mono hpt
      _ = ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * Real.sqrt (s : ℝ))) *
            ENNReal.ofReal (Real.exp ((s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) * (Real.exp ((3 / 20) * m i) - 1))) := by
          have hmeas_exp : Measurable (fun v => ENNReal.ofReal (Real.exp ((3 / 20 : ℝ) * Y_fin m K v))) :=
            ENNReal.continuous_ofReal.measurable.comp
              (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_Y_fin m K)))
          rw [lintegral_const_mul _ hmeas_exp, lintegral_counts_finset_exp]
      _ = ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * Real.sqrt (s : ℝ) +
            (s : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) * (Real.exp ((3 / 20) * m i) - 1))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      _ ≤ ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * (s : ℝ) + (1 / 20 : ℝ) * Real.sqrt (s : ℝ))) := by
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hexp_320 : ∀ i, Real.exp ((3 / 20 : ℝ) * m i) ≤ 20 / 19 := fun i => by
            have h1 : (3 / 20 : ℝ) * m i ≤ 1 / 20 := by linarith [hm_le i]
            calc Real.exp ((3 / 20 : ℝ) * m i) ≤ Real.exp (1 / 20) := Real.exp_le_exp.mpr h1
              _ ≤ (1 - (1 / 20 : ℝ))⁻¹ := exp_le_inv_one_sub (by norm_num)
              _ = 20 / 19 := by norm_num
          have hsum : ∑ i ∈ Finset.range K, (m i : ℝ) * (Real.exp ((3 / 20) * m i) - 1) ≤ 1 / 10 := by
            calc ∑ i ∈ Finset.range K, (m i : ℝ) * (Real.exp ((3 / 20) * m i) - 1)
                ≤ ∑ i ∈ Finset.range K, (m i : ℝ) * ((3 / 20 : ℝ) * m i * Real.exp ((3 / 20) * m i)) := by
                  refine Finset.sum_le_sum (fun i _ => ?_)
                  gcongr
                  exact exp_sub_one_le_mul_exp (by positivity)
              _ ≤ ∑ i ∈ Finset.range K, (m i : ℝ) * ((3 / 20 : ℝ) * m i * (20 / 19)) := by
                  refine Finset.sum_le_sum (fun i _ => ?_)
                  gcongr
                  exact hexp_320 i
              _ = (3 / 19 : ℝ) * ∑ i ∈ Finset.range K, (m i : ℝ) ^ 2 := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun i _ => by ring)
              _ ≤ (3 / 19 : ℝ) * (1 / 10) := by gcongr
              _ ≤ 1 / 10 := by norm_num
          nlinarith [s.coe_nonneg]

noncomputable def g_step (w : ℝ≥0∞) : ℝ≥0∞ :=
  if w = ⊤ then ⊤ else ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * (w.toReal + Real.sqrt w.toReal)))

lemma g_step_mono : Monotone g_step := by
  intro a b hab
  unfold g_step
  split_ifs with ha hb hb
  · exact le_rfl
  · exact absurd (top_le_iff.mp (ha ▸ hab)) hb
  · exact le_top
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hto : a.toReal ≤ b.toReal := ENNReal.toReal_mono hb hab
    have hsq : Real.sqrt a.toReal ≤ Real.sqrt b.toReal := Real.sqrt_le_sqrt hto
    linarith

lemma g_step_measurable : Measurable g_step := by
  unfold g_step
  refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
  have h1 : Measurable (fun w : ℝ≥0∞ => w.toReal) := ENNReal.measurable_toReal
  exact ENNReal.continuous_ofReal.measurable.comp
    (Real.continuous_exp.measurable.comp (measurable_const.mul (h1.add (Real.continuous_sqrt.measurable.comp h1))))

lemma g_step_iSup (a : ℕ → ℝ≥0∞) (ha : Monotone a) :
    g_step (⨆ K, a K) = ⨆ K, g_step (a K) := by
  apply le_antisymm
  · by_cases htop : (⨆ K, a K) = ⊤
    · rw [htop]
      simp only [g_step, ↓reduceIte, top_le_iff]
      by_contra hne
      have hlt : (⨆ K, g_step (a K)) < ⊤ := lt_top_iff_ne_top.mpr hne
      let M : ℝ := (⨆ K, g_step (a K)).toReal + 1
      have hM_pos : 0 < M := by dsimp [M]; positivity
      have ha_bdd : ∀ K, a K ≤ ENNReal.ofReal (max 0 (10 * Real.log M)) := by
        intro K
        have hg_lt : g_step (a K) < ⊤ := lt_of_le_of_lt (le_iSup (fun K => g_step (a K)) K) hlt
        have ha_ne : a K ≠ ⊤ := by
          intro hK
          simp [g_step, hK] at hg_lt
        have hg_le : g_step (a K) ≤ ⨆ K, g_step (a K) := le_iSup (fun K => g_step (a K)) K
        have hto : (g_step (a K)).toReal < M := by
          have h1 := ENNReal.toReal_mono hlt.ne hg_le
          dsimp [M]
          linarith
        simp only [g_step, ha_ne, ↓reduceIte] at hto
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
        have hlog : (1 / 10 : ℝ) * ((a K).toReal + Real.sqrt (a K).toReal) < Real.log M :=
          (Real.exp_lt_exp.mp (by rw [Real.exp_log hM_pos]; exact hto))
        have hsqrt_nn : 0 ≤ Real.sqrt (a K).toReal := Real.sqrt_nonneg _
        have ha_real : (a K).toReal ≤ max 0 (10 * Real.log M) :=
          le_max_of_le_right (by linarith)
        rw [← ENNReal.ofReal_toReal ha_ne]
        exact ENNReal.ofReal_le_ofReal ha_real
      have hsup_le : (⨆ K, a K) ≤ ENNReal.ofReal (max 0 (10 * Real.log M)) := iSup_le ha_bdd
      rw [htop] at hsup_le
      exact absurd hsup_le (not_le_of_gt ENNReal.ofReal_lt_top)
    · have htend : Tendsto a atTop (𝓝 (⨆ K, a K)) := tendsto_atTop_iSup ha
      have htend_real : Tendsto (fun K => (a K).toReal) atTop (𝓝 ((⨆ K, a K).toReal)) :=
        (ENNReal.tendsto_toReal htop).comp htend
      have hcont : Continuous (fun y : ℝ => ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * (y + Real.sqrt y)))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have htend_g : Tendsto (fun K => g_step (a K)) atTop (𝓝 (g_step (⨆ K, a K))) := by
        have hlt : ∀ K, a K ≠ ⊤ := fun K hK => htop (top_le_iff.mp (hK ▸ le_iSup a K))
        have heq : (fun K => g_step (a K)) =
            (fun y : ℝ => ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * (y + Real.sqrt y)))) ∘
              (fun K => (a K).toReal) := by
          ext K
          simp [g_step, hlt K]
        rw [heq]
        simpa [g_step, htop] using (hcont.tendsto _).comp htend_real
      have htend_sup : Tendsto (fun K => g_step (a K)) atTop (𝓝 (⨆ K, g_step (a K))) :=
        tendsto_atTop_iSup (fun _ _ h => g_step_mono (ha h))
      exact (tendsto_nhds_unique htend_g htend_sup).le
  · exact iSup_le (fun K => g_step_mono (le_iSup a K))

lemma one_step_bound (m : ℕ → ℝ≥0)
    (hm_summ : Summable (fun i => (m i : ℝ) ^ 2)) (hm_sum : ∑' i, (m i : ℝ) ^ 2 < 1 / 10)
    (s : ℝ≥0) :
    ∫⁻ v, g_step (OMA.S_mo_36215.offspring m v) ∂(OMA.S_mo_36215.counts m s) ≤
      ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * (s : ℝ) + (1 / 20 : ℝ) * Real.sqrt (s : ℝ))) := by
  let a : ℕ → (ℕ → ℕ) → ℝ≥0∞ := fun K v => ∑ i ∈ Finset.range K, (m i : ℝ≥0∞) * (v i : ℝ≥0∞)
  have ha_mono : ∀ v, Monotone (fun K => a K v) := by
    intro v K L hKL
    dsimp [a]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hKL)
  have hoff_eq : ∀ v, OMA.S_mo_36215.offspring m v = ⨆ K, a K v := by
    intro v
    exact ENNReal.tsum_eq_iSup_nat
  have hg_eq : (fun v => g_step (OMA.S_mo_36215.offspring m v)) =
      fun v => ⨆ K, g_step (a K v) := by
    ext v
    rw [hoff_eq v, g_step_iSup (fun K => a K v) (ha_mono v)]
  have ha_fin : ∀ K v, a K v = ENNReal.ofReal (Y_fin m K v) := by
    intro K v
    dsimp [a, Y_fin]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ENNReal.ofReal_mul (m i).coe_nonneg]
    simp [ENNReal.ofReal_coe_nnreal]
  have hg_fin : ∀ K v,
      g_step (a K v) = ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * (Y_fin m K v + Real.sqrt (Y_fin m K v)))) := by
    intro K v
    rw [ha_fin K v]
    simp [g_step, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (Y_fin_nonneg m K v)]
  have hmeas_gK : ∀ K, Measurable (fun v => g_step (a K v)) := by
    intro K
    refine g_step_measurable.comp ?_
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact measurable_const.mul (measurable_coe_nnreal_ennreal.comp (measurable_from_top.comp (measurable_pi_apply i)))
  have hmono_gK : ∀ K L, K ≤ L → (fun v => g_step (a K v)) ≤ (fun v => g_step (a L v)) :=
    fun K L hKL v => g_step_mono (ha_mono v hKL)
  rw [hg_eq, lintegral_iSup hmeas_gK hmono_gK]
  refine iSup_le (fun K => ?_)
  simp_rw [hg_fin K]
  exact one_step_finset_bound m hm_summ hm_sum s K

noncomputable def h_tail (w : ℝ≥0∞) : ℝ≥0∞ :=
  if w = ⊤ then ⊤ else ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * w.toReal))

lemma h_tail_mono : Monotone h_tail := by
  intro a b hab
  unfold h_tail
  split_ifs with ha hb hb
  · exact le_rfl
  · exact absurd (top_le_iff.mp (ha ▸ hab)) hb
  · exact le_top
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hto : a.toReal ≤ b.toReal := ENNReal.toReal_mono hb hab
    linarith

lemma h_tail_iSup (a : ℕ → ℝ≥0∞) (ha : Monotone a) :
    h_tail (⨆ K, a K) = ⨆ K, h_tail (a K) := by
  apply le_antisymm
  · by_cases htop : (⨆ K, a K) = ⊤
    · rw [htop]
      simp only [h_tail, ↓reduceIte, top_le_iff]
      by_contra hne
      have hlt : (⨆ K, h_tail (a K)) < ⊤ := lt_top_iff_ne_top.mpr hne
      let M : ℝ := (⨆ K, h_tail (a K)).toReal + 1
      have hM_pos : 0 < M := by dsimp [M]; positivity
      have ha_bdd : ∀ K, a K ≤ ENNReal.ofReal (max 0 (20 * Real.log M)) := by
        intro K
        have hh_lt : h_tail (a K) < ⊤ := lt_of_le_of_lt (le_iSup (fun K => h_tail (a K)) K) hlt
        have ha_ne : a K ≠ ⊤ := by
          intro hK
          simp [h_tail, hK] at hh_lt
        have hh_le : h_tail (a K) ≤ ⨆ K, h_tail (a K) := le_iSup (fun K => h_tail (a K)) K
        have hto : (h_tail (a K)).toReal < M := by
          have h1 := ENNReal.toReal_mono hlt.ne hh_le
          dsimp [M]
          linarith
        simp only [h_tail, ha_ne, ↓reduceIte] at hto
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
        have hlog : (1 / 20 : ℝ) * (a K).toReal < Real.log M :=
          Real.exp_lt_exp.mp (by rw [Real.exp_log hM_pos]; exact hto)
        have ha_real : (a K).toReal ≤ max 0 (20 * Real.log M) :=
          le_max_of_le_right (by linarith)
        rw [← ENNReal.ofReal_toReal ha_ne]
        exact ENNReal.ofReal_le_ofReal ha_real
      have hsup_le : (⨆ K, a K) ≤ ENNReal.ofReal (max 0 (20 * Real.log M)) := iSup_le ha_bdd
      rw [htop] at hsup_le
      exact absurd hsup_le (not_le_of_gt ENNReal.ofReal_lt_top)
    · have htend : Tendsto a atTop (𝓝 (⨆ K, a K)) := tendsto_atTop_iSup ha
      have htend_real : Tendsto (fun K => (a K).toReal) atTop (𝓝 ((⨆ K, a K).toReal)) :=
        (ENNReal.tendsto_toReal htop).comp htend
      have hcont : Continuous (fun y : ℝ => ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * y))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have htend_h : Tendsto (fun K => h_tail (a K)) atTop (𝓝 (h_tail (⨆ K, a K))) := by
        have hlt : ∀ K, a K ≠ ⊤ := fun K hK => htop (top_le_iff.mp (hK ▸ le_iSup a K))
        have heq : (fun K => h_tail (a K)) =
            (fun y : ℝ => ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * y))) ∘ (fun K => (a K).toReal) := by
          ext K
          simp [h_tail, hlt K]
        rw [heq]
        simpa [h_tail, htop] using (hcont.tendsto _).comp htend_real
      have htend_sup : Tendsto (fun K => h_tail (a K)) atTop (𝓝 (⨆ K, h_tail (a K))) :=
        tendsto_atTop_iSup (fun _ _ h => h_tail_mono (ha h))
      exact (tendsto_nhds_unique htend_h htend_sup).le
  · exact iSup_le (fun K => h_tail_mono (le_iSup a K))

end OMA.Mo36215

theorem OMA.solution : type_of% @OMA.S_mo_36215.main := by
  intro m hm_pos hm_summ hm_sum x hx P hP hz0 htrans
  refine ⟨Real.exp (((x : ℝ) + Real.sqrt (x : ℝ)) / 10), 1 / 20, Real.exp_pos _, by norm_num, ?_⟩
  have hind : ∀ N : ℕ,
      ∫⁻ z, ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * ∑ n ∈ Finset.range N, Real.sqrt (z n : ℝ) +
        (1 / 10 : ℝ) * ((z N : ℝ) + Real.sqrt (z N : ℝ)))) ∂P ≤
      ENNReal.ofReal (Real.exp (((x : ℝ) + Real.sqrt (x : ℝ)) / 10)) := by
    intro N
    induction N with
    | zero =>
      have hae : (fun z : ℕ → ℝ≥0 =>
          ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * ∑ n ∈ Finset.range 0, Real.sqrt (z n : ℝ) +
            (1 / 10 : ℝ) * ((z 0 : ℝ) + Real.sqrt (z 0 : ℝ))))) =ᵐ[P]
          fun _ => ENNReal.ofReal (Real.exp (((x : ℝ) + Real.sqrt (x : ℝ)) / 10)) := by
        filter_upwards [hz0] with z hz
        rw [hz]
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
        congr 2
        ring
      rw [lintegral_congr_ae hae, lintegral_const]
      simp
    | succ N ih =>
      let F : (Fin (N + 1) → ℝ≥0) → ℝ≥0∞ → ℝ≥0∞ := fun p w =>
        ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * ∑ j : Fin N, Real.sqrt (p j.castSucc : ℝ))) *
          ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * Real.sqrt (p (Fin.last N) : ℝ))) *
          OMA.Mo36215.g_step w
      have hF_meas : Measurable (Function.uncurry F) := by
        have h1 : Measurable (fun q : (Fin (N + 1) → ℝ≥0) × ℝ≥0∞ =>
            ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * ∑ j : Fin N, Real.sqrt (q.1 j.castSucc : ℝ)))) :=
          ENNReal.continuous_ofReal.measurable.comp (Continuous.measurable (by fun_prop))
        have h2 : Measurable (fun q : (Fin (N + 1) → ℝ≥0) × ℝ≥0∞ =>
            ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * Real.sqrt (q.1 (Fin.last N) : ℝ)))) :=
          ENNReal.continuous_ofReal.measurable.comp (Continuous.measurable (by fun_prop))
        have h3 : Measurable (fun q : (Fin (N + 1) → ℝ≥0) × ℝ≥0∞ => OMA.Mo36215.g_step q.2) :=
          OMA.Mo36215.g_step_measurable.comp measurable_snd
        exact (h1.mul h2).mul h3
      have hlhs : (fun z : ℕ → ℝ≥0 => F (fun j => z j.val) (z (N + 1) : ℝ≥0∞)) =
          fun z => ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * ∑ n ∈ Finset.range (N + 1), Real.sqrt (z n : ℝ) +
            (1 / 10 : ℝ) * ((z (N + 1) : ℝ) + Real.sqrt (z (N + 1) : ℝ)))) := by
        ext z
        dsimp [F]
        have hg : OMA.Mo36215.g_step (z (N + 1) : ℝ≥0∞) =
            ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * ((z (N + 1) : ℝ) + Real.sqrt (z (N + 1) : ℝ)))) := by
          simp [OMA.Mo36215.g_step, ENNReal.coe_ne_top]
        rw [hg, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← Real.exp_add, ← Real.exp_add]
        congr 2
        rw [Fin.sum_univ_eq_sum_range (fun n => Real.sqrt (z n : ℝ)) N, Finset.sum_range_succ]
        ring
      have hrhs : ∀ z : ℕ → ℝ≥0,
          (∫⁻ v, F (fun j => z j.val) (OMA.S_mo_36215.offspring m v) ∂(OMA.S_mo_36215.counts m (z N))) ≤
          ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * ∑ n ∈ Finset.range N, Real.sqrt (z n : ℝ) +
            (1 / 10 : ℝ) * ((z N : ℝ) + Real.sqrt (z N : ℝ)))) := by
        intro z
        dsimp [F]
        have hoff_meas : Measurable (fun v => OMA.S_mo_36215.offspring m v) := by
          unfold OMA.S_mo_36215.offspring
          refine Measurable.tsum (fun i => ?_)
          exact measurable_const.mul (measurable_coe_nnreal_ennreal.comp (measurable_from_top.comp (measurable_pi_apply i)))
        have hmeas_g : Measurable (fun v => OMA.Mo36215.g_step (OMA.S_mo_36215.offspring m v)) :=
          OMA.Mo36215.g_step_measurable.comp hoff_meas
        rw [lintegral_const_mul _ hmeas_g]
        calc ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * ∑ j : Fin N, Real.sqrt (z j.val : ℝ))) *
              ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * Real.sqrt (z N : ℝ))) *
              ∫⁻ v, OMA.Mo36215.g_step (OMA.S_mo_36215.offspring m v) ∂(OMA.S_mo_36215.counts m (z N))
            ≤ ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * ∑ j : Fin N, Real.sqrt (z j.val : ℝ))) *
              ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * Real.sqrt (z N : ℝ))) *
              ENNReal.ofReal (Real.exp ((1 / 10 : ℝ) * (z N : ℝ) + (1 / 20 : ℝ) * Real.sqrt (z N : ℝ))) := by
                gcongr
                exact OMA.Mo36215.one_step_bound m hm_summ hm_sum (z N)
          _ = ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * ∑ n ∈ Finset.range N, Real.sqrt (z n : ℝ) +
                (1 / 10 : ℝ) * ((z N : ℝ) + Real.sqrt (z N : ℝ)))) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                  ← Real.exp_add, ← Real.exp_add]
                congr 2
                rw [Fin.sum_univ_eq_sum_range (fun n => Real.sqrt (z n : ℝ)) N]
                ring
      rw [← hlhs, htrans N F hF_meas]
      exact (lintegral_mono hrhs).trans ih
  let S : (ℕ → ℝ≥0) → ℝ≥0∞ := fun z => ∑' n, ENNReal.ofReal (Real.sqrt (z n : ℝ))
  let S_fin : ℕ → (ℕ → ℝ≥0) → ℝ≥0∞ := fun N z => ∑ n ∈ Finset.range N, ENNReal.ofReal (Real.sqrt (z n : ℝ))
  have hS_eq : ∀ z, S z = ⨆ N, S_fin N z := fun z => ENNReal.tsum_eq_iSup_nat
  have hS_mono : ∀ z, Monotone (fun N => S_fin N z) := fun z K L hKL =>
    Finset.sum_le_sum_of_subset (Finset.range_mono hKL)
  have htail_eq : (fun z => OMA.Mo36215.h_tail (S z)) = fun z => ⨆ N, OMA.Mo36215.h_tail (S_fin N z) := by
    ext z
    rw [hS_eq z, OMA.Mo36215.h_tail_iSup (fun N => S_fin N z) (hS_mono z)]
  have htail_fin : ∀ N z, OMA.Mo36215.h_tail (S_fin N z) =
      ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * ∑ n ∈ Finset.range N, Real.sqrt (z n : ℝ))) := by
    intro N z
    have hfin : S_fin N z = ENNReal.ofReal (∑ n ∈ Finset.range N, Real.sqrt (z n : ℝ)) := by
      dsimp [S_fin]
      rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => Real.sqrt_nonneg _)]
    rw [hfin]
    simp [OMA.Mo36215.h_tail, ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Finset.sum_nonneg (fun n _ => Real.sqrt_nonneg _))]
  have hmeas_hN : ∀ N, Measurable (fun z => OMA.Mo36215.h_tail (S_fin N z)) := by
    intro N
    simp_rw [htail_fin N]
    exact ENNReal.continuous_ofReal.measurable.comp (Continuous.measurable (by fun_prop))
  have hmono_hN : ∀ N M, N ≤ M →
      (fun z => OMA.Mo36215.h_tail (S_fin N z)) ≤ fun z => OMA.Mo36215.h_tail (S_fin M z) :=
    fun N M hNM z => OMA.Mo36215.h_tail_mono (hS_mono z hNM)
  have hlint_tail : ∫⁻ z, OMA.Mo36215.h_tail (S z) ∂P ≤
      ENNReal.ofReal (Real.exp (((x : ℝ) + Real.sqrt (x : ℝ)) / 10)) := by
    rw [htail_eq, lintegral_iSup hmeas_hN hmono_hN]
    refine iSup_le (fun N => ?_)
    simp_rw [htail_fin N]
    refine (lintegral_mono (fun z => ?_)).trans (hind N)
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hnn : 0 ≤ (1 / 10 : ℝ) * ((z N : ℝ) + Real.sqrt (z N : ℝ)) := by positivity
    linarith
  intro t ht
  let E : Set (ℕ → ℝ≥0) := {z | ENNReal.ofReal t < S z}
  have hmeas_htail : Measurable (fun z => OMA.Mo36215.h_tail (S z)) := by
    rw [htail_eq]
    exact Measurable.iSup hmeas_hN
  have hmarkov : ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * t)) * P E ≤
      ∫⁻ z, OMA.Mo36215.h_tail (S z) ∂P := by
    have hsub : E ⊆ {z | ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * t)) ≤ OMA.Mo36215.h_tail (S z)} := by
      intro z hz
      dsimp [E] at hz
      by_cases htop : S z = ⊤
      · simp [OMA.Mo36215.h_tail, htop]
      · simp only [Set.mem_ofPred_eq, OMA.Mo36215.h_tail, htop, ↓reduceIte]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hlt : t < (S z).toReal := by
          rw [← ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le hz)) htop)]
          rwa [ENNReal.ofReal_toReal htop]
        linarith
    calc ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * t)) * P E
        ≤ ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * t)) *
            P {z | ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * t)) ≤ OMA.Mo36215.h_tail (S z)} := by
          gcongr
      _ ≤ ∫⁻ z, OMA.Mo36215.h_tail (S z) ∂P :=
          mul_meas_ge_le_lintegral₀ hmeas_htail.aemeasurable (ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * t)))
  have hprod_le : ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * t)) * P E ≤
      ENNReal.ofReal (Real.exp (((x : ℝ) + Real.sqrt (x : ℝ)) / 10)) :=
    hmarkov.trans hlint_tail
  have hpos_exp : ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * t)) ≠ 0 := by
    simp [Real.exp_pos]
  have hne_top_exp : ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * t)) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc P E ≤ ENNReal.ofReal (Real.exp (((x : ℝ) + Real.sqrt (x : ℝ)) / 10)) /
        ENNReal.ofReal (Real.exp ((1 / 20 : ℝ) * t)) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hpos_exp) (Or.inl hne_top_exp)).mpr (by rw [mul_comm]; exact hprod_le)
    _ = ENNReal.ofReal (Real.exp (((x : ℝ) + Real.sqrt (x : ℝ)) / 10) *
          Real.exp (-(1 / 20 * t))) := by
        rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
