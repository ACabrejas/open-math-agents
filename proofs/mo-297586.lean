import OMAStatements.S_mo_297586

-- Problem: Estimate a function given an estimate of its Laplacian
-- Upstream: formal-conjectures statements/mo-297586.lean:0 (declaration OMA.S_mo_297586.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Metric Filter Set
open scoped ContDiff Topology BigOperators

namespace OMA_mo_297586_aux

open OMA.S_mo_297586 (Space partialD lap)

lemma contDiffAt_two_of_infty {n : ℕ} {f : Space n → ℝ} {x : Space n}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ 2 f x :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

lemma contDiffAt_three_of_infty {n : ℕ} {f : Space n → ℝ} {x : Space n}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ 3 f x :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

noncomputable def eVec {n : ℕ} (i : Fin n) : Space n :=
  EuclideanSpace.basisFun (Fin n) ℝ i

lemma eVec_norm_sq {n : ℕ} (i : Fin n) : ‖eVec i‖ ^ 2 = 1 := by
  have h : ‖eVec i‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one i
  rw [h, one_pow]

lemma inner_eVec {n : ℕ} (u : Space n) (i : Fin n) : inner ℝ u (eVec i) = u i := by
  simpa [eVec] using EuclideanSpace.inner_basisFun_real (Fin n) u i

lemma eVec_apply {n : ℕ} (i j : Fin n) : (eVec i) j = if i = j then 1 else 0 := by
  simp [eVec, EuclideanSpace.basisFun_apply, eq_comm]

lemma norm_sq_eq_sum_sq {n : ℕ} (u : Space n) : ‖u‖ ^ 2 = ∑ i : Fin n, (u i) ^ 2 := by
  simpa using PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) u

lemma partialD_sub {n : ℕ} (i : Fin n) {f g : Space n → ℝ} {x : Space n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialD i (fun y => f y - g y) x = partialD i f x - partialD i g x := by
  simp only [partialD]
  have h : HasFDerivAt (fun y => f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [h.fderiv, sub_apply]

lemma partialD_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {f : Space n → ℝ} {x : Space n}
    (hf : DifferentiableAt ℝ f x) :
    partialD i (fun y => c * f y) x = c * partialD i f x := by
  simp only [partialD]
  have h : HasFDerivAt (fun y => c * f y) (c • fderiv ℝ f x) x :=
    hf.hasFDerivAt.const_mul c
  rw [h.fderiv, smul_apply, smul_eq_mul]

lemma partialD_sq {n : ℕ} (i : Fin n) {f : Space n → ℝ} {x : Space n}
    (hf : DifferentiableAt ℝ f x) :
    partialD i (fun y => (f y) ^ 2) x = 2 * f x * partialD i f x := by
  simp only [partialD]
  have h : HasFDerivAt (fun y => (f y) ^ 2) ((2 * f x) • fderiv ℝ f x) x := by
    have h1 := (hf.hasFDerivAt).pow 2
    simpa [pow_one, mul_comm, mul_assoc] using h1
  rw [h.fderiv, smul_apply, smul_eq_mul]

lemma differentiableAt_partialD_of_contDiffAt {n : ℕ} (i : Fin n) {f : Space n → ℝ}
    {x : Space n} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (partialD i f) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiableAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (eVec i)).differentiableAt.comp x h2

lemma lap_sub_const_mul {n : ℕ} {f g : Space n → ℝ} (c : ℝ) {x : Space n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    lap (fun y => f y - c * g y) x = lap f x - c * lap g x := by
  simp only [lap]
  have hsub : ∀ i, partialD i (fun y => f y - c * g y) =ᶠ[𝓝 x]
      fun y => partialD i f y - c * partialD i g y := by
    intro i
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    have dfy : DifferentiableAt ℝ f y := hfy.differentiableAt (by norm_num)
    have dgy : DifferentiableAt ℝ g y := hgy.differentiableAt (by norm_num)
    rw [partialD_sub i dfy (dgy.const_mul c), partialD_const_mul i c dgy]
  have h2 : ∀ i, partialD i (partialD i (fun y => f y - c * g y)) x =
      partialD i (partialD i f) x - c * partialD i (partialD i g) x := by
    intro i
    have heq : fderiv ℝ (partialD i (fun y => f y - c * g y)) x =
        fderiv ℝ (fun y => partialD i f y - c * partialD i g y) x :=
      (hsub i).fderiv_eq
    have dfi := differentiableAt_partialD_of_contDiffAt i hf
    have dgi := differentiableAt_partialD_of_contDiffAt i hg
    have hd : HasFDerivAt (fun y => partialD i f y - c * partialD i g y)
        (fderiv ℝ (partialD i f) x - c • fderiv ℝ (partialD i g) x) x :=
      dfi.hasFDerivAt.sub (dgi.hasFDerivAt.const_mul c)
    have hfd : fderiv ℝ (partialD i (fun y => f y - c * g y)) x =
        fderiv ℝ (partialD i f) x - c • fderiv ℝ (partialD i g) x := by
      rw [heq, hd.fderiv]
    simp only [partialD, OMA.S_mo_297586.partialD] at hfd ⊢
    rw [hfd]
    simp [sub_apply, smul_apply, smul_eq_mul]
  simp_rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma lap_sq_nonneg {n : ℕ} {f : Space n → ℝ} {x : Space n}
    (hf : ContDiffAt ℝ 2 f x) (hf0 : 0 ≤ f x) (hlap : 0 ≤ lap f x) :
    0 ≤ lap (fun y => (f y) ^ 2) x := by
  simp only [lap] at hlap ⊢
  have h1 : ∀ i, partialD i (fun y => (f y) ^ 2) =ᶠ[𝓝 x]
      fun y => 2 * f y * partialD i f y := by
    intro i
    filter_upwards [hf.eventually (by simp)] with y hfy
    exact partialD_sq i (hfy.differentiableAt (by norm_num))
  have h2 : ∀ i, partialD i (partialD i (fun y => (f y) ^ 2)) x =
      2 * (partialD i f x) ^ 2 + 2 * f x * partialD i (partialD i f) x := by
    intro i
    have heq : fderiv ℝ (partialD i (fun y => (f y) ^ 2)) x =
        fderiv ℝ (fun y => 2 * f y * partialD i f y) x := (h1 i).fderiv_eq
    have df := hf.differentiableAt (by norm_num)
    have dfi := differentiableAt_partialD_of_contDiffAt i hf
    have hm : HasFDerivAt (fun y => (2 * f y) * partialD i f y)
        ((2 * f x) • fderiv ℝ (partialD i f) x + (partialD i f x) • ((2 : ℝ) • fderiv ℝ f x)) x := by
      have ha : HasFDerivAt (fun y => 2 * f y) ((2 : ℝ) • fderiv ℝ f x) x :=
        df.hasFDerivAt.const_mul 2
      exact ha.mul dfi.hasFDerivAt
    have hfd : fderiv ℝ (partialD i (fun y => (f y) ^ 2)) x =
        (2 * f x) • fderiv ℝ (partialD i f) x + (partialD i f x) • ((2 : ℝ) • fderiv ℝ f x) := by
      rw [heq, hm.fderiv]
    simp only [partialD, OMA.S_mo_297586.partialD] at hfd ⊢
    rw [hfd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum1 : 0 ≤ 2 * ∑ i : Fin n, (partialD i f x) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hsum2 : 0 ≤ 2 * f x * ∑ i : Fin n, partialD i (partialD i f) x :=
    mul_nonneg (mul_nonneg (by norm_num) hf0) hlap
  exact add_nonneg hsum1 hsum2

lemma hasDerivAt_line {n : ℕ} (i : Fin n) {f : Space n → ℝ} {x : Space n} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x + t • eVec i)) :
    HasDerivAt (fun s : ℝ => f (x + s • eVec i)) (partialD i f (x + t • eVec i)) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • eVec i) (eVec i) t := by
    have h := ((hasDerivAt_id t).smul_const (eVec i)).const_add x
    simpa using h
  exact hf.hasFDerivAt.comp_hasDerivAt t hline

lemma partialD_eq_deriv_line {n : ℕ} (i : Fin n) {f : Space n → ℝ} {x : Space n}
    (hf : ContDiffAt ℝ 2 f x) :
    partialD i (partialD i f) x = deriv (deriv (fun s : ℝ => f (x + s • eVec i))) 0 := by
  have hline : ContDiff ℝ ∞ (fun t : ℝ => x + t • eVec i) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hev : (fun t => deriv (fun s : ℝ => f (x + s • eVec i)) t) =ᶠ[𝓝 (0 : ℝ)]
      fun t => partialD i f (x + t • eVec i) := by
    have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (x + t • eVec i) := by
      have h0 : x + (0 : ℝ) • eVec i = x := by simp
      have hcd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
      rw [← h0] at hcd
      exact hline.continuous.continuousAt.eventually hcd
    filter_upwards [hnhds] with t ht
    have hdiff : DifferentiableAt ℝ f (x + t • eVec i) := ht.differentiableAt (by norm_num)
    exact (hasDerivAt_line i hdiff).deriv
  rw [hev.deriv_eq]
  have hdiff2 : DifferentiableAt ℝ (partialD i f) (x + (0 : ℝ) • eVec i) := by
    simpa using differentiableAt_partialD_of_contDiffAt i hf
  simpa using (hasDerivAt_line i hdiff2).deriv.symm

lemma second_deriv_nonpos_of_isLocalMax {φ : ℝ → ℝ}
    (hφ : ContDiffAt ℝ 2 φ 0) (hmax : IsLocalMax φ 0) :
    deriv (deriv φ) 0 ≤ 0 := by
  have h1 : deriv φ 0 = 0 := hmax.deriv_eq_zero
  have hcont : ContDiffAt ℝ 1 (deriv φ) 0 := by
    have h : ContDiffAt ℝ 1 (fderiv ℝ φ) 0 := hφ.fderiv_right (m := 1) (by norm_num)
    have h' : deriv φ = fun t => fderiv ℝ φ t 1 := by
      ext t; rfl
    rw [h']
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0 h
  have hd2 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 :=
    (hcont.differentiableAt (by norm_num)).hasDerivAt
  by_contra hpos
  push Not at hpos
  have h_pos_near : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv φ t := by
    have hslope := hd2.tendsto_slope_zero_right
    have hev := hslope.eventually (lt_mem_nhds hpos)
    filter_upwards [hev, self_mem_nhdsWithin] with t ht ht0
    simp only [zero_add, h1, sub_zero, smul_eq_mul] at ht
    have ht_pos : 0 < t := mem_Ioi.mp ht0
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht_pos)).mp ht
  have h_ev : ∀ᶠ t in 𝓝 (0 : ℝ), φ t ≤ φ 0 ∧ ContDiffAt ℝ 2 φ t :=
    hmax.and (hφ.eventually (by simp))
  rcases Metric.mem_nhds_iff.mp h_ev with ⟨δ₁, hδ₁, hB₁⟩
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h_pos_near with ⟨U₂, hU₂_nhds, hU₂_sub⟩
  rcases Metric.mem_nhds_iff.mp hU₂_nhds with ⟨δ₂, hδ₂, hB₂⟩
  let δ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  have hδ_le1 : δ < δ₁ := by dsimp only [δ]; linarith [min_le_left δ₁ δ₂]
  have hδ_le2 : δ < δ₂ := by dsimp only [δ]; linarith [min_le_right δ₁ δ₂]
  have hcont_Icc : ContinuousOn φ (Icc 0 δ) := by
    intro t ht
    have ht_ball : t ∈ Metric.ball 0 δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2]
    exact ((hB₁ ht_ball).2.continuousAt).continuousWithinAt
  have hderiv_pos : ∀ t ∈ Ioo (0 : ℝ) δ, 0 < deriv φ t := by
    intro t ht
    apply hU₂_sub
    refine ⟨hB₂ ?_, ht.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    linarith [ht.2]
  have hdiff_Ioo : DifferentiableOn ℝ φ (Ioo 0 δ) := by
    intro t ht
    have ht_ball : t ∈ Metric.ball 0 δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      linarith [ht.2]
    exact ((hB₁ ht_ball).2.differentiableAt (by norm_num)).differentiableWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope φ hδ hcont_Icc hdiff_Ioo
  have hφ_le : φ δ ≤ φ 0 := by
    have hδ_ball : δ ∈ Metric.ball 0 δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
      exact hδ_le1
    exact (hB₁ hδ_ball).1
  have hc_pos : 0 < deriv φ c := hderiv_pos c hc_mem
  rw [hc_eq] at hc_pos
  have hnum_pos : 0 < φ δ - φ 0 := by
    by_contra hle
    push Not at hle
    have hdiv : (φ δ - φ 0) / (δ - 0) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (by linarith)
    linarith
  linarith

lemma lap_nonpos_of_isLocalMax {n : ℕ} {h : Space n → ℝ} {y : Space n}
    (hh : ContDiffAt ℝ 2 h y) (hmax : IsLocalMax h y) :
    lap h y ≤ 0 := by
  simp only [lap]
  apply Finset.sum_nonpos
  intro i _
  let φ : ℝ → ℝ := fun t => h (y + t • eVec i)
  have hline : ContDiff ℝ ∞ (fun t : ℝ => y + t • eVec i) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hφ_cd : ContDiffAt ℝ 2 φ 0 := by
    have hh' : ContDiffAt ℝ 2 h (y + (0 : ℝ) • eVec i) := by
      rw [zero_smul, add_zero]
      exact hh
    exact hh'.comp 0 (hline.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have hφ_max : IsLocalMax φ 0 := by
    have hline_cont : ContinuousAt (fun t : ℝ => y + t • eVec i) 0 := hline.continuous.continuousAt
    have hmax' : IsLocalMax h (y + (0 : ℝ) • eVec i) := by
      rw [zero_smul, add_zero]
      exact hmax
    exact IsMaxFilter.comp_tendsto hmax' hline_cont
  have h2 := second_deriv_nonpos_of_isLocalMax hφ_cd hφ_max
  rw [partialD_eq_deriv_line i hh]
  exact h2

lemma hasDerivAt_cutoff_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ => (max 0 (1 - s)) ^ 2) (-2 * max 0 (1 - t)) t := by
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · have hev : (fun s : ℝ => (max 0 (1 - s)) ^ 2) =ᶠ[𝓝 t] fun s => (1 - s) ^ 2 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      have h1 : 0 ≤ 1 - s := by linarith [mem_Iio.mp hs]
      rw [max_eq_right h1]
    have hd : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - t)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      have h2 := h1.fun_pow 2
      have heq : 2 * (1 - t) ^ (2 - 1) * (-1) = -2 * (1 - t) := by ring
      simpa [heq] using h2
    have hmax : max 0 (1 - t) = 1 - t := max_eq_right (by linarith)
    rw [hmax]
    exact hd.congr_of_eventuallyEq hev
  · have hmax : max 0 (1 - (1 : ℝ)) = 0 := by norm_num
    rw [hmax, mul_zero]
    rw [hasDerivAt_iff_isLittleO]
    have hbound : ∀ s : ℝ, ‖(max 0 (1 - s)) ^ 2 - (max 0 (1 - (1 : ℝ))) ^ 2 - (0 : ℝ) • (s - 1)‖ ≤
        ‖s - 1‖ * ‖s - 1‖ := by
      intro s
      simp only [sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, zero_smul, Real.norm_eq_abs, abs_pow]
      have hle : |max 0 (1 - s)| ≤ |s - 1| := by
        rcases le_or_gt 1 s with hs | hs
        · rw [max_eq_left (by linarith), abs_zero]; exact abs_nonneg _
        · rw [max_eq_right (by linarith), abs_of_pos (by linarith), abs_of_neg (by linarith)]
          linarith
      nlinarith [abs_nonneg (max 0 (1 - s)), abs_nonneg (s - 1)]
    refine Asymptotics.isLittleO_iff.mpr (fun c hc => ?_)
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hc] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    simpa [smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc] using
      le_trans (hbound s) (mul_le_mul_of_nonneg_right hs.le (abs_nonneg (s - 1)))
  · have hev : (fun s : ℝ => (max 0 (1 - s)) ^ 2) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have h1 : 1 - s ≤ 0 := by linarith [mem_Ioi.mp hs]
      rw [max_eq_left h1, zero_pow (by norm_num)]
    have hmax : max 0 (1 - t) = 0 := max_eq_left (by linarith)
    rw [hmax, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

noncomputable def psi {n : ℕ} (u : Space n) : ℝ := max 0 (1 - ‖u‖ ^ 2)

noncomputable def phi {n : ℕ} (u : Space n) : ℝ := (psi u) ^ 2

lemma continuous_psi {n : ℕ} : Continuous (psi (n := n)) :=
  continuous_const.max (continuous_const.sub (continuous_norm.pow 2))

lemma continuous_phi {n : ℕ} : Continuous (phi (n := n)) :=
  continuous_psi.pow 2

lemma phi_eq_zero_of_norm_ge_one {n : ℕ} {u : Space n} (hu : 1 ≤ ‖u‖) : phi u = 0 := by
  have h1 : 1 ≤ ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  simp [phi, psi, max_eq_left (by linarith : 1 - ‖u‖ ^ 2 ≤ 0)]

lemma psi_eq_zero_of_norm_ge_one {n : ℕ} {u : Space n} (hu : 1 ≤ ‖u‖) : psi u = 0 := by
  have h1 : 1 ≤ ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  simp [psi, max_eq_left (by linarith : 1 - ‖u‖ ^ 2 ≤ 0)]

lemma psi_le_one {n : ℕ} (u : Space n) : psi u ≤ 1 := by
  simp only [psi]
  exact max_le (by norm_num) (by linarith [sq_nonneg ‖u‖])

lemma hasDerivAt_norm_sq_line {n : ℕ} (u : Space n) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ‖u + s • eVec i‖ ^ 2) (2 * (u + t • eVec i) i) t := by
  have heq : (fun s : ℝ => ‖u + s • eVec i‖ ^ 2) =
      fun s => ‖u‖ ^ 2 + 2 * s * u i + s ^ 2 := by
    ext s
    rw [norm_add_sq_real, real_inner_smul_right, inner_eVec, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, eVec_norm_sq, mul_one]
    ring
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ => ‖u‖ ^ 2 + 2 * s * u i + s ^ 2)
      (0 + 2 * 1 * u i + 2 * t) t := by
    have h1 : HasDerivAt (fun s : ℝ => 2 * s * u i) (2 * 1 * u i) t :=
      ((hasDerivAt_id t).const_mul 2).mul_const (u i)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa [pow_one] using (hasDerivAt_id t).fun_pow 2
    exact ((hasDerivAt_const t (‖u‖ ^ 2)).fun_add h1).fun_add h2
  have hcoord : (u + t • eVec i) i = u i + t := by
    simp [eVec_apply]
  rw [hcoord]
  convert hd using 1
  ring

lemma hasDerivAt_phi_line {n : ℕ} (u : Space n) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => phi (u + s • eVec i))
      (-4 * psi (u + t • eVec i) * (u + t • eVec i) i) t := by
  have hcomp := (hasDerivAt_cutoff_sq (‖u + t • eVec i‖ ^ 2)).comp t
    (hasDerivAt_norm_sq_line u i t)
  change HasDerivAt (fun s : ℝ => (max 0 (1 - ‖u + s • eVec i‖ ^ 2)) ^ 2) _ t
  refine hcomp.congr_deriv ?_
  have hpsi : psi (u + t • eVec i) = max 0 (1 - ‖u + t • eVec i‖ ^ 2) := rfl
  rw [hpsi]
  ring

def Qpi (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1)

noncomputable def radR (m : ℕ) : ℝ := 1 / (4 * Real.sqrt ((m + 1 : ℕ) : ℝ))

lemma radR_pos (m : ℕ) : 0 < radR m := by
  dsimp only [radR]; positivity

lemma Qpi_isCompact (n : ℕ) : IsCompact (Qpi n) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

lemma Q_subset_ball {m : ℕ} {x₀ : Space (m + 1)} (hx₀ : x₀ ∈ ball 0 (3 / 4)) :
    ∀ (r : ℝ), r ∈ Icc 0 (radR m) → ∀ (v : Fin (m + 1) → ℝ),
      v ∈ Qpi (m + 1) →
      x₀ + r • WithLp.toLp 2 v ∈ ball 0 1 := by
  intro r hr v hv
  let u : Space (m + 1) := WithLp.toLp 2 v
  have hnorm_sq : ‖u‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [norm_sq_eq_sum_sq]
    have hle : ∑ i : Fin (m + 1), (u i) ^ 2 ≤ ∑ _i : Fin (m + 1), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : v i ∈ Set.Icc (-1 : ℝ) 1 := hv i (mem_univ i)
      have habs : |v i| ≤ 1 := abs_le.mpr hi
      have hsq : (v i) ^ 2 ≤ 1 := by
        rw [← sq_abs (v i)]
        nlinarith [abs_nonneg (v i)]
      simpa [u] using hsq
    simpa using hle
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hnorm_le : ‖u‖ ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg u)]
    exact Real.sqrt_le_sqrt hnorm_sq
  have hr_norm : ‖r • u‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg hr.1]
    have hR_nn : 0 ≤ radR m := (radR_pos m).le
    have h1 : r * ‖u‖ ≤ radR m * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      mul_le_mul hr.2 hnorm_le (norm_nonneg u) hR_nn
    have h2 : radR m * Real.sqrt ((m + 1 : ℕ) : ℝ) = 1 / 4 := by
      simp only [radR]
      have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  rw [mem_ball_zero_iff] at hx₀ ⊢
  calc ‖x₀ + r • u‖ ≤ ‖x₀‖ + ‖r • u‖ := norm_add_le _ _
    _ < 3 / 4 + 1 / 4 := by linarith
    _ = 1 := by norm_num

lemma Qpi_cn_pos (n : ℕ) :
    0 < ∫ v in Qpi n, psi (WithLp.toLp 2 v) := by
  let toSp : (Fin n → ℝ) → Space n := WithLp.toLp 2
  let B : Set (Fin n → ℝ) := toSp ⁻¹' ball 0 (1 / 2)
  have hB_sub : B ⊆ Qpi n := by
    intro v hv
    simp only [B, mem_preimage, mem_ball_zero_iff] at hv
    intro i _
    have hi : |toSp v i| ≤ ‖toSp v‖ := by
      have hsq : (toSp v i) ^ 2 ≤ ‖toSp v‖ ^ 2 := by
        rw [norm_sq_eq_sum_sq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (toSp v j)) (Finset.mem_univ i)
      nlinarith [abs_nonneg (toSp v i), norm_nonneg (toSp v), sq_abs (toSp v i)]
    have habs : |v i| ≤ 1 / 2 := by simpa [toSp] using hi.trans hv.le
    rw [mem_Icc]
    constructor <;> linarith [abs_le.mp habs]
  have hmp : MeasurePreserving toSp volume volume := PiLp.volume_preserving_toLp (Fin n)
  have hcont_toSp : Continuous toSp := PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)
  have hvol : 0 < volume B := by
    have hB_eq : B = toSp ⁻¹' ball 0 (1 / 2) := rfl
    rw [hB_eq, hmp.measure_preimage measurableSet_ball.nullMeasurableSet]
    exact Metric.measure_ball_pos volume 0 (by norm_num)
  have hB_meas : MeasurableSet B := measurableSet_ball.preimage hcont_toSp.measurable
  have hQ_compact : IsCompact (Qpi n) := Qpi_isCompact n
  have hint : IntegrableOn (fun v => psi (toSp v)) (Qpi n) :=
    (continuous_psi.comp hcont_toSp).continuousOn.integrableOn_compact hQ_compact
  have h_le : (3 / 4 : ℝ) * (volume B).toReal ≤ ∫ v in Qpi n, psi (toSp v) := by
    have h1 : ∫ v in B, (3 / 4 : ℝ) ≤ ∫ v in B, psi (toSp v) := by
      apply setIntegral_mono_on
      · exact integrableOn_const (lt_of_le_of_lt (measure_mono hB_sub)
          hQ_compact.measure_lt_top).ne
      · exact hint.mono_set hB_sub
      · exact hB_meas
      · intro v hv
        simp only [B, mem_preimage, mem_ball_zero_iff] at hv
        have hsq : ‖toSp v‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg (toSp v)]
        simp only [psi]
        exact le_max_of_le_right (by linarith)
    have h2 : ∫ v in B, psi (toSp v) ≤ ∫ v in Qpi n, psi (toSp v) := by
      apply setIntegral_mono_set hint
      · filter_upwards with v; exact le_max_left _ _
      · exact hB_sub.eventuallyLE
    have h3 : ∫ v in B, (3 / 4 : ℝ) = (3 / 4 : ℝ) * (volume B).toReal := by
      simp [Measure.real_def, smul_eq_mul, mul_comm]
    linarith
  have hvol_pos : 0 < (volume B).toReal := by
    rw [ENNReal.toReal_pos_iff]
    exact ⟨hvol, lt_of_le_of_lt (measure_mono hB_sub) hQ_compact.measure_lt_top⟩
  linarith [mul_pos (by norm_num : (0 : ℝ) < 3 / 4) hvol_pos]

lemma ibp_1d_line {m : ℕ} {g : Space (m + 1) → ℝ} (hg : ContDiffOn ℝ ∞ g (ball 0 1))
    {x₀ : Space (m + 1)} {r : ℝ} (i : Fin (m + 1)) (xw : Space (m + 1))
    (hxw_i : xw i = 0)
    (hmem_line : ∀ t ∈ Icc (-1 : ℝ) 1, x₀ + r • (xw + t • eVec i) ∈ ball 0 1) :
    ∫ t in Set.Icc (-1 : ℝ) 1,
      psi (xw + t • eVec i) * (xw + t • eVec i) i * partialD i g (x₀ + r • (xw + t • eVec i)) =
    (r / 4) * ∫ t in Set.Icc (-1 : ℝ) 1,
      phi (xw + t • eVec i) * partialD i (partialD i g) (x₀ + r • (xw + t • eVec i)) := by
  have hpd2_cont : ContinuousOn (fun x => partialD i (partialD i g) x) (ball 0 1) := by
    intro x hx
    have hcd3 : ContDiffAt ℝ 3 g x := contDiffAt_three_of_infty (hg.contDiffAt (isOpen_ball.mem_nhds hx))
    have hcd2_fd : ContDiffAt ℝ 2 (fderiv ℝ g) x := hcd3.fderiv_right (m := 2) (by norm_num)
    have hcd2_pd : ContDiffAt ℝ 2 (partialD i g) x :=
      (ContinuousLinearMap.apply ℝ ℝ (eVec i)).contDiff.contDiffAt.comp x hcd2_fd
    exact (differentiableAt_partialD_of_contDiffAt i hcd2_pd).continuousAt.continuousWithinAt
  have hu_deriv : ∀ t ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun s => phi (xw + s • eVec i))
        (-4 * psi (xw + t • eVec i) * (xw + t • eVec i) i) t :=
    fun t _ => hasDerivAt_phi_line xw i t
  have hv_deriv : ∀ t ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun s => partialD i g (x₀ + r • (xw + s • eVec i)))
        (r * partialD i (partialD i g) (x₀ + r • (xw + t • eVec i))) t := by
    intro t ht
    have hmem := hmem_line t ht
    have hg_cd : ContDiffAt ℝ 2 g (x₀ + r • (xw + t • eVec i)) :=
      contDiffAt_two_of_infty (hg.contDiffAt (isOpen_ball.mem_nhds hmem))
    have hdiff_pd := differentiableAt_partialD_of_contDiffAt i hg_cd
    have hline : HasDerivAt (fun s : ℝ => x₀ + r • (xw + s • eVec i)) (r • eVec i) t := by
      have h1 := ((hasDerivAt_id t).smul_const (eVec i)).const_add xw
      have h2 := (h1.const_smul r).const_add x₀
      simpa using h2
    have hc := hdiff_pd.hasFDerivAt.comp_hasDerivAt t hline
    refine hc.congr_deriv ?_
    simp only [partialD, OMA.S_mo_297586.partialD, map_smul, smul_eq_mul]
    rfl
  have hu_int : IntervalIntegrable (fun t => -4 * psi (xw + t • eVec i) * (xw + t • eVec i) i)
      volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    have hline_c : Continuous (fun t : ℝ => xw + t • eVec i) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (continuous_const.mul (continuous_psi.comp hline_c)).mul
      ((EuclideanSpace.proj i).continuous.comp hline_c)
  have hv_int : IntervalIntegrable
      (fun t => r * partialD i (partialD i g) (x₀ + r • (xw + t • eVec i))) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.mul (hpd2_cont.comp ?_ (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      exact hmem_line t ht))
    have hline_c : Continuous (fun t : ℝ => x₀ + r • (xw + t • eVec i)) := by fun_prop
    exact hline_c.continuousOn
  have hibp_1d := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      exact hu_deriv t ht)
    (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      exact hv_deriv t ht)
    hu_int hv_int
  have hphi_1 : phi (xw + (1 : ℝ) • eVec i) = 0 := by
    apply phi_eq_zero_of_norm_ge_one
    have hcoord : (xw + (1 : ℝ) • eVec i) i = 1 := by
      simp [hxw_i, eVec_apply]
    have hsq : 1 ≤ ‖xw + (1 : ℝ) • eVec i‖ ^ 2 := by
      rw [norm_sq_eq_sum_sq]
      calc (1 : ℝ) = ((xw + (1 : ℝ) • eVec i) i) ^ 2 := by rw [hcoord]; norm_num
        _ ≤ ∑ j : Fin (m + 1), ((xw + (1 : ℝ) • eVec i) j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (xw + (1 : ℝ) • eVec i)]
  have hphi_neg1 : phi (xw + (-1 : ℝ) • eVec i) = 0 := by
    apply phi_eq_zero_of_norm_ge_one
    have hcoord : (xw + (-1 : ℝ) • eVec i) i = -1 := by
      simp [hxw_i, eVec_apply]
    have hsq : 1 ≤ ‖xw + (-1 : ℝ) • eVec i‖ ^ 2 := by
      rw [norm_sq_eq_sum_sq]
      calc (1 : ℝ) = ((xw + (-1 : ℝ) • eVec i) i) ^ 2 := by rw [hcoord]; norm_num
        _ ≤ ∑ j : Fin (m + 1), ((xw + (-1 : ℝ) • eVec i) j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (xw + (-1 : ℝ) • eVec i)]
  rw [hphi_1, hphi_neg1, zero_mul, zero_mul, sub_zero] at hibp_1d
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have h1 : ∫ t in (-1 : ℝ)..1,
        phi (xw + t • eVec i) * (r * partialD i (partialD i g) (x₀ + r • (xw + t • eVec i))) =
      r * ∫ t in (-1 : ℝ)..1,
        phi (xw + t • eVec i) * partialD i (partialD i g) (x₀ + r • (xw + t • eVec i)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  have h2 : ∫ t in (-1 : ℝ)..1,
        -4 * psi (xw + t • eVec i) * (xw + t • eVec i) i *
          partialD i g (x₀ + r • (xw + t • eVec i)) =
      (-4) * ∫ t in (-1 : ℝ)..1,
        psi (xw + t • eVec i) * (xw + t • eVec i) i *
          partialD i g (x₀ + r • (xw + t • eVec i)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  rw [h1, h2] at hibp_1d
  linarith

lemma ibp_coord_i {m : ℕ} {g : Space (m + 1) → ℝ} (hg : ContDiffOn ℝ ∞ g (ball 0 1))
    {x₀ : Space (m + 1)} (hx₀ : x₀ ∈ ball 0 (3 / 4))
    {r : ℝ} (hr : r ∈ Ioo 0 (radR m)) (i : Fin (m + 1)) :
    ∫ v in Qpi (m + 1),
      psi (WithLp.toLp 2 v) * v i * partialD i g (x₀ + r • WithLp.toLp 2 v) =
    (r / 4) * ∫ v in Qpi (m + 1),
      phi (WithLp.toLp 2 v) * partialD i (partialD i g) (x₀ + r • WithLp.toLp 2 v) := by
  let e_pi := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have hmp_pi : MeasurePreserving e_pi volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  have hcont_toSp : Continuous (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Space (m + 1)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)
  have h_ball : ∀ v ∈ Qpi (m + 1), x₀ + r • WithLp.toLp 2 v ∈ ball 0 1 :=
    fun v hv => Q_subset_ball hx₀ r ⟨hr.1.le, hr.2.le⟩ v hv
  have hpre : e_pi ⁻¹' (Set.Icc (-1 : ℝ) 1 ×ˢ Qpi m) = Qpi (m + 1) := by
    ext v
    simp only [e_pi, mem_preimage, mem_prod, Qpi, mem_univ_pi,
      MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨ht, hw⟩ j
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
      · exact ht
      · exact hw k
    · intro hv
      exact ⟨hv i, fun k => hv (i.succAbove k)⟩
  have hLHS : ∫ v in Qpi (m + 1),
      psi (WithLp.toLp 2 v) * v i * partialD i g (x₀ + r • WithLp.toLp 2 v) =
      ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Qpi m,
        psi (WithLp.toLp 2 (e_pi.symm p)) * e_pi.symm p i *
          partialD i g (x₀ + r • WithLp.toLp 2 (e_pi.symm p)) := by
    have h := hmp_pi.setIntegral_preimage_emb e_pi.measurableEmbedding
      (fun p : ℝ × (Fin m → ℝ) =>
        psi (WithLp.toLp 2 (e_pi.symm p)) * e_pi.symm p i *
          partialD i g (x₀ + r • WithLp.toLp 2 (e_pi.symm p)))
      (Set.Icc (-1 : ℝ) 1 ×ˢ Qpi m)
    simp only [MeasurableEquiv.symm_apply_apply] at h
    rw [hpre] at h
    exact h
  have hRHS : ∫ v in Qpi (m + 1),
      phi (WithLp.toLp 2 v) * partialD i (partialD i g) (x₀ + r • WithLp.toLp 2 v) =
      ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Qpi m,
        phi (WithLp.toLp 2 (e_pi.symm p)) *
          partialD i (partialD i g) (x₀ + r • WithLp.toLp 2 (e_pi.symm p)) := by
    have h := hmp_pi.setIntegral_preimage_emb e_pi.measurableEmbedding
      (fun p : ℝ × (Fin m → ℝ) =>
        phi (WithLp.toLp 2 (e_pi.symm p)) *
          partialD i (partialD i g) (x₀ + r • WithLp.toLp 2 (e_pi.symm p)))
      (Set.Icc (-1 : ℝ) 1 ×ˢ Qpi m)
    simp only [MeasurableEquiv.symm_apply_apply] at h
    rw [hpre] at h
    exact h
  rw [hLHS, hRHS]
  have hQm_compact : IsCompact (Qpi m) := Qpi_isCompact m
  have hcont_symm : Continuous (e_pi.symm : ℝ × (Fin m → ℝ) → (Fin (m + 1) → ℝ)) := by
    rw [continuous_pi_iff]
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with hji | ⟨k, rfl⟩
    · subst hji
      have hfn : (fun p : ℝ × (Fin m → ℝ) => e_pi.symm p j) = fun p => p.1 := by
        ext p; simp [e_pi]
      rw [hfn]; exact continuous_fst
    · have hfn : (fun p : ℝ × (Fin m → ℝ) => e_pi.symm p (i.succAbove k)) = fun p => p.2 k := by
        ext p; simp [e_pi]
      rw [hfn]; fun_prop
  have hpd_cont : ContinuousOn (fun x => partialD i g x) (ball 0 1) := fun x hx =>
    (differentiableAt_partialD_of_contDiffAt i
      (contDiffAt_two_of_infty (hg.contDiffAt (isOpen_ball.mem_nhds hx)))).continuousAt.continuousWithinAt
  have hpd2_cont : ContinuousOn (fun x => partialD i (partialD i g) x) (ball 0 1) := by
    intro x hx
    have hcd3 : ContDiffAt ℝ 3 g x := contDiffAt_three_of_infty (hg.contDiffAt (isOpen_ball.mem_nhds hx))
    have hcd2_fd : ContDiffAt ℝ 2 (fderiv ℝ g) x := hcd3.fderiv_right (m := 2) (by norm_num)
    have hcd2_pd : ContDiffAt ℝ 2 (partialD i g) x :=
      (ContinuousLinearMap.apply ℝ ℝ (eVec i)).contDiff.contDiffAt.comp x hcd2_fd
    exact (differentiableAt_partialD_of_contDiffAt i hcd2_pd).continuousAt.continuousWithinAt
  have hmem_p : ∀ p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Qpi m,
      x₀ + r • WithLp.toLp 2 (e_pi.symm p) ∈ ball 0 1 := by
    intro p hp
    have hv : e_pi.symm p ∈ Qpi (m + 1) := by
      rw [← hpre, mem_preimage, MeasurableEquiv.apply_symm_apply]
      exact hp
    exact h_ball _ hv
  have hL_swap : ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Qpi m,
      psi (WithLp.toLp 2 (e_pi.symm p)) * e_pi.symm p i *
        partialD i g (x₀ + r • WithLp.toLp 2 (e_pi.symm p)) =
      ∫ q in Qpi m ×ˢ Set.Icc (-1 : ℝ) 1,
        psi (WithLp.toLp 2 (e_pi.symm q.swap)) * e_pi.symm q.swap i *
          partialD i g (x₀ + r • WithLp.toLp 2 (e_pi.symm q.swap)) :=
    (setIntegral_prod_swap (Set.Icc (-1 : ℝ) 1) (Qpi m) _).symm
  have hR_swap : ∫ p in Set.Icc (-1 : ℝ) 1 ×ˢ Qpi m,
      phi (WithLp.toLp 2 (e_pi.symm p)) *
        partialD i (partialD i g) (x₀ + r • WithLp.toLp 2 (e_pi.symm p)) =
      ∫ q in Qpi m ×ˢ Set.Icc (-1 : ℝ) 1,
        phi (WithLp.toLp 2 (e_pi.symm q.swap)) *
          partialD i (partialD i g) (x₀ + r • WithLp.toLp 2 (e_pi.symm q.swap)) :=
    (setIntegral_prod_swap (Set.Icc (-1 : ℝ) 1) (Qpi m) _).symm
  have hint_swap_L : IntegrableOn (fun q : (Fin m → ℝ) × ℝ =>
      psi (WithLp.toLp 2 (e_pi.symm q.swap)) * e_pi.symm q.swap i *
        partialD i g (x₀ + r • WithLp.toLp 2 (e_pi.symm q.swap))) (Qpi m ×ˢ Set.Icc (-1 : ℝ) 1) := by
    apply ContinuousOn.integrableOn_compact (hQm_compact.prod isCompact_Icc)
    have hcont_swap : Continuous (fun q : (Fin m → ℝ) × ℝ => e_pi.symm q.swap) :=
      hcont_symm.comp continuous_swap
    have h1 : Continuous (fun q : (Fin m → ℝ) × ℝ =>
        psi (WithLp.toLp 2 (e_pi.symm q.swap)) * e_pi.symm q.swap i) :=
      (continuous_psi.comp (hcont_toSp.comp hcont_swap)).mul ((continuous_apply i).comp hcont_swap)
    have hmap_q : Continuous (fun q : (Fin m → ℝ) × ℝ =>
        x₀ + r • WithLp.toLp 2 (e_pi.symm q.swap)) := by fun_prop
    have hmem_q : ∀ q ∈ Qpi m ×ˢ Set.Icc (-1 : ℝ) 1,
        x₀ + r • WithLp.toLp 2 (e_pi.symm q.swap) ∈ ball 0 1 :=
      fun q hq => hmem_p q.swap ⟨hq.2, hq.1⟩
    exact h1.continuousOn.mul (hpd_cont.comp hmap_q.continuousOn hmem_q)
  have hint_swap_R : IntegrableOn (fun q : (Fin m → ℝ) × ℝ =>
      phi (WithLp.toLp 2 (e_pi.symm q.swap)) *
        partialD i (partialD i g) (x₀ + r • WithLp.toLp 2 (e_pi.symm q.swap)))
      (Qpi m ×ˢ Set.Icc (-1 : ℝ) 1) := by
    apply ContinuousOn.integrableOn_compact (hQm_compact.prod isCompact_Icc)
    have hcont_swap : Continuous (fun q : (Fin m → ℝ) × ℝ => e_pi.symm q.swap) :=
      hcont_symm.comp continuous_swap
    have h1 : Continuous (fun q : (Fin m → ℝ) × ℝ =>
        phi (WithLp.toLp 2 (e_pi.symm q.swap))) :=
      continuous_phi.comp (hcont_toSp.comp hcont_swap)
    have hmap_q : Continuous (fun q : (Fin m → ℝ) × ℝ =>
        x₀ + r • WithLp.toLp 2 (e_pi.symm q.swap)) := by fun_prop
    have hmem_q : ∀ q ∈ Qpi m ×ˢ Set.Icc (-1 : ℝ) 1,
        x₀ + r • WithLp.toLp 2 (e_pi.symm q.swap) ∈ ball 0 1 :=
      fun q hq => hmem_p q.swap ⟨hq.2, hq.1⟩
    exact h1.continuousOn.mul (hpd2_cont.comp hmap_q.continuousOn hmem_q)
  rw [hL_swap, hR_swap, Measure.volume_eq_prod]
  rw [setIntegral_prod _ hint_swap_L, setIntegral_prod _ hint_swap_R]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun hQm_compact.measurableSet (fun w hw => ?_)
  let xw : Space (m + 1) := WithLp.toLp 2 (e_pi.symm (0, w))
  have hxw_i : xw i = 0 := by simp [xw, e_pi]
  have hxw_line : ∀ t : ℝ, WithLp.toLp 2 (e_pi.symm (t, w)) = xw + t • eVec i := by
    intro t
    ext j
    simp only [xw, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eVec_apply, e_pi]
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp
    · simp
  have hmem_line : ∀ t ∈ Icc (-1 : ℝ) 1, x₀ + r • (xw + t • eVec i) ∈ ball 0 1 := by
    intro t ht
    rw [← hxw_line t]
    have hv : e_pi.symm (t, w) ∈ Qpi (m + 1) := by
      rw [← hpre, mem_preimage, MeasurableEquiv.apply_symm_apply]
      exact ⟨ht, hw⟩
    exact h_ball _ hv
  have h_congr1 : ∫ t in Set.Icc (-1 : ℝ) 1,
      psi (WithLp.toLp 2 (e_pi.symm (w, t).swap)) * e_pi.symm (w, t).swap i *
        partialD i g (x₀ + r • WithLp.toLp 2 (e_pi.symm (w, t).swap)) =
      ∫ t in Set.Icc (-1 : ℝ) 1,
        psi (xw + t • eVec i) * (xw + t • eVec i) i *
          partialD i g (x₀ + r • (xw + t • eVec i)) := by
    congr 1; ext t
    have hcoord : e_pi.symm (t, w) i = (WithLp.toLp 2 (e_pi.symm (t, w))) i := rfl
    change psi (WithLp.toLp 2 (e_pi.symm (t, w))) * e_pi.symm (t, w) i *
      partialD i g (x₀ + r • WithLp.toLp 2 (e_pi.symm (t, w))) = _
    rw [hcoord, hxw_line t]
  have h_congr2 : ∫ t in Set.Icc (-1 : ℝ) 1,
      phi (WithLp.toLp 2 (e_pi.symm (w, t).swap)) *
        partialD i (partialD i g) (x₀ + r • WithLp.toLp 2 (e_pi.symm (w, t).swap)) =
      ∫ t in Set.Icc (-1 : ℝ) 1,
        phi (xw + t • eVec i) *
          partialD i (partialD i g) (x₀ + r • (xw + t • eVec i)) := by
    congr 1; ext t
    change phi (WithLp.toLp 2 (e_pi.symm (t, w))) *
      partialD i (partialD i g) (x₀ + r • WithLp.toLp 2 (e_pi.symm (t, w))) = _
    rw [hxw_line t]
  rw [h_congr1, h_congr2]
  exact ibp_1d_line hg i xw hxw_i hmem_line

lemma A_continuousOn {m : ℕ} {g : Space (m + 1) → ℝ} (hg : ContDiffOn ℝ ∞ g (ball 0 1))
    {x₀ : Space (m + 1)} (hx₀ : x₀ ∈ ball 0 (3 / 4)) :
    ContinuousOn (fun r : ℝ => ∫ v in Qpi (m + 1), psi (WithLp.toLp 2 v) * g (x₀ + r • WithLp.toLp 2 v))
      (Icc 0 (radR m)) := by
  have hQ_compact : IsCompact (Qpi (m + 1)) := Qpi_isCompact (m + 1)
  have hcont_toSp : Continuous (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Space (m + 1)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)
  have hR_pos : 0 < radR m := radR_pos m
  have h_ball : ∀ r ∈ Icc 0 (radR m), ∀ v ∈ Qpi (m + 1), x₀ + r • WithLp.toLp 2 v ∈ ball 0 1 :=
    fun r hr v hv => Q_subset_ball hx₀ r hr v hv
  have hg_cont : ContinuousOn g (ball 0 1) := hg.continuousOn
  have hmap_cont : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) => x₀ + p.1 • WithLp.toLp 2 p.2) := by
    fun_prop
  have hjoint : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) =>
      psi (WithLp.toLp 2 p.2) * g (x₀ + p.1 • WithLp.toLp 2 p.2)) (Icc 0 (radR m) ×ˢ Qpi (m + 1)) :=
    (continuous_psi.comp (hcont_toSp.comp continuous_snd)).continuousOn.mul
      (hg_cont.comp hmap_cont.continuousOn (fun p hp => h_ball p.1 hp.1 p.2 hp.2))
  have h0_mem : ((0 : ℝ), (0 : Fin (m + 1) → ℝ)) ∈ Icc 0 (radR m) ×ˢ Qpi (m + 1) :=
    ⟨⟨le_rfl, hR_pos.le⟩, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  have hC_ex : ∃ C : ℝ, ∀ p ∈ Icc 0 (radR m) ×ˢ Qpi (m + 1),
      ‖psi (WithLp.toLp 2 p.2) * g (x₀ + p.1 • WithLp.toLp 2 p.2)‖ ≤ C := by
    obtain ⟨pmax, _, hpmax⟩ := (isCompact_Icc.prod hQ_compact).exists_isMaxOn ⟨_, h0_mem⟩ hjoint.norm
    exact ⟨_, fun p hp => hpmax hp⟩
  obtain ⟨C, hC⟩ := hC_ex
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_of_dominated (bound := fun _ => C)
  · intro r
    have hmap_r : Continuous (fun v : Fin (m + 1) → ℝ => x₀ + r.1 • WithLp.toLp 2 v) := by fun_prop
    have hcont_r : ContinuousOn (fun v => psi (WithLp.toLp 2 v) * g (x₀ + r.1 • WithLp.toLp 2 v))
        (Qpi (m + 1)) :=
      (continuous_psi.comp hcont_toSp).continuousOn.mul
        (hg_cont.comp hmap_r.continuousOn (fun v hv => h_ball r.1 r.2 v hv))
    exact hcont_r.aestronglyMeasurable hQ_compact.measurableSet
  · intro r
    rw [ae_restrict_iff' hQ_compact.measurableSet]
    exact ae_of_all _ (fun v hv => hC (r.1, v) ⟨r.2, hv⟩)
  · exact integrableOn_const hQ_compact.measure_lt_top.ne
  · rw [ae_restrict_iff' hQ_compact.measurableSet]
    filter_upwards with v hv
    have h1 : ContinuousOn (fun r : ℝ => psi (WithLp.toLp 2 v) * g (x₀ + r • WithLp.toLp 2 v))
        (Icc 0 (radR m)) := by
      refine continuousOn_const.mul (hg_cont.comp ?_ (fun r hr => h_ball r hr v hv))
      exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    exact h1.domRestrict

lemma A_hasDerivAt {m : ℕ} {g : Space (m + 1) → ℝ} (hg : ContDiffOn ℝ ∞ g (ball 0 1))
    {x₀ : Space (m + 1)} (hx₀ : x₀ ∈ ball 0 (3 / 4))
    {r : ℝ} (hr : r ∈ Ioo 0 (radR m)) :
    HasDerivAt
      (fun s : ℝ => ∫ v in Qpi (m + 1), psi (WithLp.toLp 2 v) * g (x₀ + s • WithLp.toLp 2 v))
      (∫ v in Qpi (m + 1), psi (WithLp.toLp 2 v) *
        (∑ i : Fin (m + 1), v i * partialD i g (x₀ + r • WithLp.toLp 2 v))) r := by
  have hQ_compact : IsCompact (Qpi (m + 1)) := Qpi_isCompact (m + 1)
  have hcont_toSp : Continuous (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Space (m + 1)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)
  have h_ball : ∀ s ∈ Icc 0 (radR m), ∀ v ∈ Qpi (m + 1), x₀ + s • WithLp.toLp 2 v ∈ ball 0 1 :=
    fun s hs v hv => Q_subset_ball hx₀ s hs v hv
  have hg_cont : ContinuousOn g (ball 0 1) := hg.continuousOn
  let δ := min r (radR m - r)
  have hδ : 0 < δ := lt_min hr.1 (sub_pos.mpr hr.2)
  have hK_mem : ∀ s ∈ Metric.ball r δ, ∀ v ∈ Qpi (m + 1), x₀ + s • WithLp.toLp 2 v ∈ ball 0 1 := by
    intro s hs v hv
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs1 : s ∈ Icc 0 (radR m) := by
      have h1 : |s - r| < r := lt_of_lt_of_le hs (min_le_left _ _)
      have h2 : |s - r| < radR m - r := lt_of_lt_of_le hs (min_le_right _ _)
      constructor <;> linarith [abs_lt.mp h1, abs_lt.mp h2]
    exact h_ball s hs1 v hv
  have hderiv_pt : ∀ s ∈ Metric.ball r δ, ∀ v ∈ Qpi (m + 1),
      HasDerivAt (fun t : ℝ => psi (WithLp.toLp 2 v) * g (x₀ + t • WithLp.toLp 2 v))
        (psi (WithLp.toLp 2 v) *
          ∑ i : Fin (m + 1), v i * partialD i g (x₀ + s • WithLp.toLp 2 v)) s := by
    intro s hs v hv
    have hmem := hK_mem s hs v hv
    have hg_diff : DifferentiableAt ℝ g (x₀ + s • WithLp.toLp 2 v) :=
      (hg.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt (by norm_num)
    have hline : HasDerivAt (fun t : ℝ => x₀ + t • WithLp.toLp 2 v) (WithLp.toLp 2 v) s := by
      simpa using ((hasDerivAt_id s).smul_const (WithLp.toLp 2 v)).const_add x₀
    have hchain := hg_diff.hasFDerivAt.comp_hasDerivAt s hline
    have hsum : fderiv ℝ g (x₀ + s • WithLp.toLp 2 v) (WithLp.toLp 2 v) =
        ∑ i : Fin (m + 1), v i * partialD i g (x₀ + s • WithLp.toLp 2 v) := by
      have hrep : WithLp.toLp 2 v = ∑ i : Fin (m + 1), v i • eVec i := by
        ext j
        have hsum_j : (∑ i : Fin (m + 1), v i • eVec i) j = ∑ i : Fin (m + 1), (v i • eVec i) j := by
          simp [Finset.sum_apply]
        rw [hsum_j]
        simp [eVec_apply]
      conv_lhs => arg 2; rw [hrep]
      simp [map_sum, map_smul, smul_eq_mul, partialD, OMA.S_mo_297586.partialD, eVec]
    rw [hsum] at hchain
    exact hchain.const_mul _
  have hmap_cont : Continuous (fun p : ℝ × (Fin (m + 1) → ℝ) => x₀ + p.1 • WithLp.toLp 2 p.2) := by
    fun_prop
  have hjoint_deriv : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) =>
      psi (WithLp.toLp 2 p.2) *
        ∑ i : Fin (m + 1), p.2 i * partialD i g (x₀ + p.1 • WithLp.toLp 2 p.2))
      (Icc (r - δ / 2) (r + δ / 2) ×ˢ Qpi (m + 1)) := by
    apply ContinuousOn.mul
    · exact (continuous_psi.comp (hcont_toSp.comp continuous_snd)).continuousOn
    · apply continuousOn_finsetSum
      intro i _
      apply ContinuousOn.mul
      · exact ((continuous_apply i).comp continuous_snd).continuousOn
      · have hpd : ContinuousOn (fun x => partialD i g x) (ball 0 1) := fun x hx =>
          (differentiableAt_partialD_of_contDiffAt i
            (contDiffAt_two_of_infty (hg.contDiffAt (isOpen_ball.mem_nhds hx)))).continuousAt.continuousWithinAt
        refine hpd.comp hmap_cont.continuousOn (fun p hp => hK_mem p.1 ?_ p.2 hp.2)
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hp.1.1, hp.1.2]
  have hr0_mem : (r, (0 : Fin (m + 1) → ℝ)) ∈ Icc (r - δ / 2) (r + δ / 2) ×ˢ Qpi (m + 1) :=
    ⟨⟨by linarith, by linarith⟩, fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  have hM'_ex : ∃ M' : ℝ, ∀ p ∈ Icc (r - δ / 2) (r + δ / 2) ×ˢ Qpi (m + 1),
      ‖psi (WithLp.toLp 2 p.2) *
        ∑ i : Fin (m + 1), p.2 i * partialD i g (x₀ + p.1 • WithLp.toLp 2 p.2)‖ ≤ M' := by
    obtain ⟨pmax, _, hpmax⟩ := (isCompact_Icc.prod hQ_compact).exists_isMaxOn ⟨_, hr0_mem⟩
      hjoint_deriv.norm
    exact ⟨_, fun p hp => hpmax hp⟩
  obtain ⟨M', hM'⟩ := hM'_ex
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball r (δ / 2))
    (Metric.ball_mem_nhds r (by positivity))
    (F' := fun s v => psi (WithLp.toLp 2 v) *
      ∑ i : Fin (m + 1), v i * partialD i g (x₀ + s • WithLp.toLp 2 v))
    (bound := fun _ => M') ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds r (by positivity : 0 < δ / 2)] with s hs
    have hmap_s : Continuous (fun v : Fin (m + 1) → ℝ => x₀ + s • WithLp.toLp 2 v) := by fun_prop
    have hcont_s : ContinuousOn (fun v => psi (WithLp.toLp 2 v) * g (x₀ + s • WithLp.toLp 2 v))
        (Qpi (m + 1)) :=
      (continuous_psi.comp hcont_toSp).continuousOn.mul
        (hg_cont.comp hmap_s.continuousOn
          (fun v hv => hK_mem s (Metric.ball_subset_ball (by linarith) hs) v hv))
    exact hcont_s.aestronglyMeasurable hQ_compact.measurableSet
  · have hmap_r : Continuous (fun v : Fin (m + 1) → ℝ => x₀ + r • WithLp.toLp 2 v) := by fun_prop
    have hcont_r : ContinuousOn (fun v => psi (WithLp.toLp 2 v) * g (x₀ + r • WithLp.toLp 2 v))
        (Qpi (m + 1)) :=
      (continuous_psi.comp hcont_toSp).continuousOn.mul
        (hg_cont.comp hmap_r.continuousOn (fun v hv => h_ball r ⟨hr.1.le, hr.2.le⟩ v hv))
    exact hcont_r.integrableOn_compact hQ_compact
  · exact (hjoint_deriv.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v hv => ⟨⟨by linarith, by linarith⟩, hv⟩)).aestronglyMeasurable
      hQ_compact.measurableSet
  · rw [ae_restrict_iff' hQ_compact.measurableSet]
    filter_upwards with v hv
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    exact hM' (s, v) ⟨⟨by linarith [abs_lt.mp hs], by linarith [abs_lt.mp hs]⟩, hv⟩
  · exact integrableOn_const hQ_compact.measure_lt_top.ne
  · rw [ae_restrict_iff' hQ_compact.measurableSet]
    filter_upwards with v hv
    intro s hs
    exact hderiv_pt s (Metric.ball_subset_ball (by linarith) hs) v hv

lemma A_R_le {m : ℕ} {g : Space (m + 1) → ℝ} (hg : ContDiffOn ℝ ∞ g (ball 0 1))
    (hg0 : ∀ x ∈ ball (0 : Space (m + 1)) 1, 0 ≤ g x)
    (hg_int : IntegrableOn g (ball 0 1)) (hg_le : (∫ x in ball 0 1, g x) ≤ 1)
    {x₀ : Space (m + 1)} (hx₀ : x₀ ∈ ball 0 (3 / 4)) :
    ∫ v in Qpi (m + 1), psi (WithLp.toLp 2 v) * g (x₀ + radR m • WithLp.toLp 2 v) ≤
      1 / (radR m) ^ (m + 1) := by
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Space (m + 1)) volume volume :=
    PiLp.volume_preserving_toLp (Fin (m + 1))
  have hQ_compact : IsCompact (Qpi (m + 1)) := Qpi_isCompact (m + 1)
  have hcont_toSp : Continuous (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Space (m + 1)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)
  have hR_pos : 0 < radR m := radR_pos m
  have hg_cont : ContinuousOn g (ball 0 1) := hg.continuousOn
  have h_ball : ∀ v ∈ Qpi (m + 1), x₀ + radR m • WithLp.toLp 2 v ∈ ball 0 1 :=
    fun v hv => Q_subset_ball hx₀ (radR m) ⟨hR_pos.le, le_rfl⟩ v hv
  have hB_sub : (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Space (m + 1)) ⁻¹' ball 0 1 ⊆ Qpi (m + 1) := by
    intro v hv
    simp only [mem_preimage, mem_ball_zero_iff] at hv
    intro i _
    have hi : |WithLp.toLp 2 v i| ≤ ‖WithLp.toLp 2 v‖ := by
      have hsq : (WithLp.toLp 2 v i) ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
        rw [norm_sq_eq_sum_sq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (WithLp.toLp 2 v j)) (Finset.mem_univ i)
      nlinarith [abs_nonneg (WithLp.toLp 2 v i), norm_nonneg (WithLp.toLp 2 v),
        sq_abs (WithLp.toLp 2 v i)]
    have habs : |v i| ≤ 1 := by simpa using hi.trans hv.le
    exact abs_le.mp habs
  have hB_meas : MeasurableSet
      ((WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Space (m + 1)) ⁻¹' ball 0 1) :=
    measurableSet_ball.preimage hcont_toSp.measurable
  have hmap_cont : Continuous (fun v : Fin (m + 1) → ℝ => x₀ + radR m • WithLp.toLp 2 v) := by
    fun_prop
  have hAR_le_Q : ∫ v in Qpi (m + 1), psi (WithLp.toLp 2 v) * g (x₀ + radR m • WithLp.toLp 2 v) ≤
      ∫ v in Qpi (m + 1),
        ((WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Space (m + 1)) ⁻¹' ball 0 1).indicator
          (fun v => g (x₀ + radR m • WithLp.toLp 2 v)) v := by
    apply setIntegral_mono_on
    · exact ((continuous_psi.comp hcont_toSp).continuousOn.mul
        (hg_cont.comp hmap_cont.continuousOn h_ball)).integrableOn_compact hQ_compact
    · exact ((hg_cont.comp hmap_cont.continuousOn h_ball).integrableOn_compact hQ_compact).indicator
        hB_meas
    · exact hQ_compact.measurableSet
    · intro v hv
      by_cases hmem : v ∈ (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Space (m + 1)) ⁻¹' ball 0 1
      · rw [indicator_of_mem hmem]
        have hg_nonneg : 0 ≤ g (x₀ + radR m • WithLp.toLp 2 v) := hg0 _ (h_ball v hv)
        exact mul_le_of_le_one_left hg_nonneg (psi_le_one (WithLp.toLp 2 v))
      · rw [indicator_of_notMem hmem]
        simp only [mem_preimage, mem_ball_zero_iff, not_lt] at hmem
        rw [psi_eq_zero_of_norm_ge_one hmem, zero_mul]
  have h_ind_eq : ∫ v in Qpi (m + 1),
      ((WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Space (m + 1)) ⁻¹' ball 0 1).indicator
        (fun v => g (x₀ + radR m • WithLp.toLp 2 v)) v =
      ∫ v in (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Space (m + 1)) ⁻¹' ball 0 1,
        g (x₀ + radR m • WithLp.toLp 2 v) := by
    rw [← integral_indicator hQ_compact.measurableSet, ← integral_indicator hB_meas]
    congr 1; ext v
    rw [indicator_indicator, inter_eq_right.mpr hB_sub]
  have h_comp : ∫ v in (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Space (m + 1)) ⁻¹' ball 0 1,
      g (x₀ + radR m • WithLp.toLp 2 v) = ∫ u in ball 0 1, g (x₀ + radR m • u) := by
    have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).measurableEmbedding
      (fun u => g (x₀ + radR m • u)) (ball 0 1)
    exact h
  have h_scale : ∫ u in ball 0 1, g (x₀ + radR m • u) =
      ((radR m) ^ (m + 1))⁻¹ * ∫ y in ball x₀ (radR m), g y := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have hind_eq : (fun u : Space (m + 1) => (ball 0 1).indicator (fun u => g (x₀ + radR m • u)) u) =
        fun u => (ball x₀ (radR m)).indicator g (x₀ + radR m • u) := by
      ext u
      by_cases hu : u ∈ ball 0 1
      · have hu' : x₀ + radR m • u ∈ ball x₀ (radR m) := by
          rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR_pos.le]
          rw [mem_ball_zero_iff] at hu
          nlinarith
        rw [indicator_of_mem hu, indicator_of_mem hu']
      · have hu' : x₀ + radR m • u ∉ ball x₀ (radR m) := by
          rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR_pos.le]
          rw [mem_ball_zero_iff] at hu
          intro hlt
          apply hu
          exact lt_of_mul_lt_mul_left (by simpa [mul_one] using hlt) hR_pos.le
        rw [indicator_of_notMem hu, indicator_of_notMem hu']
    rw [hind_eq]
    calc ∫ u, (ball x₀ (radR m)).indicator g (x₀ + radR m • u)
        = ∫ u, (fun y => (ball x₀ (radR m)).indicator g (x₀ + y)) (radR m • u) := rfl
      _ = ((radR m) ^ (m + 1))⁻¹ * ∫ y, (ball x₀ (radR m)).indicator g (x₀ + y) := by
          have hs := Measure.integral_comp_smul volume
            (fun y => (ball x₀ (radR m)).indicator g (x₀ + y)) (radR m)
          simpa [finrank_euclideanSpace_fin, abs_of_pos hR_pos, smul_eq_mul, inv_pow] using hs
      _ = ((radR m) ^ (m + 1))⁻¹ * ∫ y, (ball x₀ (radR m)).indicator g y := by
          congr 1; exact integral_add_left_eq_self ((ball x₀ (radR m)).indicator g) x₀
  have hball_sub : ball x₀ (radR m) ⊆ ball 0 1 := by
    intro y hy
    rw [mem_ball_iff_norm] at hy
    rw [mem_ball_zero_iff] at hx₀ ⊢
    have hR_le : radR m ≤ 1 / 4 := by
      simp only [radR]
      have h1 : (1 : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos m)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by congr 1; abel
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < radR m + 3 / 4 := by linarith
      _ ≤ 1 / 4 + 3 / 4 := by linarith
      _ = 1 := by norm_num
  have hint_ball_le : ∫ y in ball x₀ (radR m), g y ≤ ∫ y in ball 0 1, g y := by
    apply setIntegral_mono_set hg_int
    · exact ae_restrict_of_forall_mem measurableSet_ball hg0
    · exact hball_sub.eventuallyLE
  have h_final : ((radR m) ^ (m + 1))⁻¹ * ∫ y in ball x₀ (radR m), g y ≤ 1 / (radR m) ^ (m + 1) := by
    rw [one_div]
    exact mul_le_of_le_one_right (by positivity) (le_trans hint_ball_le hg_le)
  linarith

lemma uniform_bound_subharmonic {m : ℕ} :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (g : Space (m + 1) → ℝ),
      ContDiffOn ℝ ∞ g (ball 0 1) →
      (∀ x ∈ ball (0 : Space (m + 1)) 1, 0 ≤ g x) →
      IntegrableOn g (ball 0 1) →
      (∫ x in ball 0 1, g x) ≤ 1 →
      (∀ x ∈ ball (0 : Space (m + 1)) 1, 0 ≤ lap g x) →
      ∀ x₀ ∈ ball (0 : Space (m + 1)) (3 / 4), g x₀ ≤ M := by
  let c_n : ℝ := ∫ v in Qpi (m + 1), psi (WithLp.toLp 2 v)
  have hQ_compact : IsCompact (Qpi (m + 1)) := Qpi_isCompact (m + 1)
  have hcont_toSp : Continuous (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → Space (m + 1)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ)
  have hc_pos : 0 < c_n := Qpi_cn_pos (m + 1)
  have hR_pos : 0 < radR m := radR_pos m
  refine ⟨1 / ((radR m) ^ (m + 1) * c_n), by positivity, ?_⟩
  intro g hg hg0 hg_int hg_le hlap x₀ hx₀
  let A : ℝ → ℝ := fun r =>
    ∫ v in Qpi (m + 1), psi (WithLp.toLp 2 v) * g (x₀ + r • WithLp.toLp 2 v)
  have h_ball : ∀ r ∈ Icc 0 (radR m), ∀ v ∈ Qpi (m + 1), x₀ + r • WithLp.toLp 2 v ∈ ball 0 1 :=
    fun r hr v hv => Q_subset_ball hx₀ r hr v hv
  have hA_cont : ContinuousOn A (Icc 0 (radR m)) := A_continuousOn hg hx₀
  have hA_diff : DifferentiableOn ℝ A (Ioo 0 (radR m)) :=
    fun r hr => (A_hasDerivAt hg hx₀ hr).differentiableAt.differentiableWithinAt
  have hA_deriv : ∀ r ∈ Ioo 0 (radR m), 0 ≤ deriv A r := by
    intro r hr
    rw [(A_hasDerivAt hg hx₀ hr).deriv]
    have hmap_cont : Continuous (fun v : Fin (m + 1) → ℝ => x₀ + r • WithLp.toLp 2 v) := by
      fun_prop
    have hint_i : ∀ i : Fin (m + 1), IntegrableOn
        (fun v => psi (WithLp.toLp 2 v) * v i *
          partialD i g (x₀ + r • WithLp.toLp 2 v)) (Qpi (m + 1)) := by
      intro i
      apply ContinuousOn.integrableOn_compact hQ_compact
      apply ContinuousOn.mul
      · exact ((continuous_psi.comp hcont_toSp).mul (continuous_apply i)).continuousOn
      · have hpd : ContinuousOn (fun x => partialD i g x) (ball 0 1) := fun x hx =>
          (differentiableAt_partialD_of_contDiffAt i
            (contDiffAt_two_of_infty (hg.contDiffAt (isOpen_ball.mem_nhds hx)))).continuousAt.continuousWithinAt
        exact hpd.comp hmap_cont.continuousOn (fun v hv => h_ball r ⟨hr.1.le, hr.2.le⟩ v hv)
    have hrewrite : (fun v => psi (WithLp.toLp 2 v) *
          ∑ i : Fin (m + 1), v i * partialD i g (x₀ + r • WithLp.toLp 2 v)) =
        fun v => ∑ i : Fin (m + 1), psi (WithLp.toLp 2 v) * v i *
          partialD i g (x₀ + r • WithLp.toLp 2 v) := by
      ext v; rw [Finset.mul_sum]; congr 1; ext i; ring
    rw [hrewrite, integral_finsetSum Finset.univ (fun i _ => hint_i i)]
    have hibp : ∀ i : Fin (m + 1),
        ∫ v in Qpi (m + 1), psi (WithLp.toLp 2 v) * v i *
          partialD i g (x₀ + r • WithLp.toLp 2 v) =
        (r / 4) * ∫ v in Qpi (m + 1), phi (WithLp.toLp 2 v) *
          partialD i (partialD i g) (x₀ + r • WithLp.toLp 2 v) :=
      fun i => ibp_coord_i hg hx₀ hr i
    simp_rw [hibp, ← Finset.mul_sum]
    have hint_lap : ∀ i : Fin (m + 1), IntegrableOn
        (fun v => phi (WithLp.toLp 2 v) *
          partialD i (partialD i g) (x₀ + r • WithLp.toLp 2 v)) (Qpi (m + 1)) := by
      intro i
      apply ContinuousOn.integrableOn_compact hQ_compact
      apply ContinuousOn.mul (continuous_phi.comp hcont_toSp).continuousOn
      have hpd2 : ContinuousOn (fun x => partialD i (partialD i g) x) (ball 0 1) := by
        intro x hx
        have hcd3 : ContDiffAt ℝ 3 g x :=
          contDiffAt_three_of_infty (hg.contDiffAt (isOpen_ball.mem_nhds hx))
        have hcd2_fd : ContDiffAt ℝ 2 (fderiv ℝ g) x := hcd3.fderiv_right (m := 2) (by norm_num)
        have hcd2_pd : ContDiffAt ℝ 2 (partialD i g) x :=
          (ContinuousLinearMap.apply ℝ ℝ (eVec i)).contDiff.contDiffAt.comp x hcd2_fd
        exact (differentiableAt_partialD_of_contDiffAt i hcd2_pd).continuousAt.continuousWithinAt
      exact hpd2.comp hmap_cont.continuousOn (fun v hv => h_ball r ⟨hr.1.le, hr.2.le⟩ v hv)
    rw [← integral_finsetSum Finset.univ (fun i _ => hint_lap i)]
    refine mul_nonneg (by linarith [hr.1]) ?_
    apply setIntegral_nonneg hQ_compact.measurableSet
    intro v hv
    have hsum_lap : (∑ i : Fin (m + 1), phi (WithLp.toLp 2 v) *
          partialD i (partialD i g) (x₀ + r • WithLp.toLp 2 v)) =
        phi (WithLp.toLp 2 v) * lap g (x₀ + r • WithLp.toLp 2 v) := by
      rw [← Finset.mul_sum]; rfl
    rw [hsum_lap]
    exact mul_nonneg (sq_nonneg _) (hlap _ (h_ball r ⟨hr.1.le, hr.2.le⟩ v hv))
  have hA_mono : MonotoneOn A (Icc 0 (radR m)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (radR m)) hA_cont
    · simpa [interior_Icc] using hA_diff
    · intro r hr
      rw [interior_Icc] at hr
      exact hA_deriv r hr
  have hA0_le_AR : A 0 ≤ A (radR m) := hA_mono ⟨le_rfl, hR_pos.le⟩ ⟨hR_pos.le, le_rfl⟩ hR_pos.le
  have hA0 : A 0 = c_n * g x₀ := by
    simp [A, c_n, integral_mul_const]
  have hAR : A (radR m) ≤ 1 / (radR m) ^ (m + 1) := A_R_le hg hg0 hg_int hg_le hx₀
  have hc_ge : c_n * g x₀ ≤ 1 / (radR m) ^ (m + 1) := by linarith
  have hdiv : g x₀ ≤ (1 / (radR m) ^ (m + 1)) / c_n := (le_div_iff₀ hc_pos).mpr (by linarith)
  simpa [one_div, div_eq_mul_inv, mul_comm] using hdiv

end OMA_mo_297586_aux

theorem OMA.solution : type_of% @OMA.S_mo_297586.main := by
  intro n f hf_cd hf_nonneg hf_int hf_lap
  cases n with
  | zero =>
    have h_zero : ∀ l > 0,
        sSup ((fun x => |f l x|) '' ball (0 : OMA.S_mo_297586.Space 0) (1 / 2)) = 0 := by
      intro l hl
      have h_eq0 : ∀ x ∈ ball (0 : OMA.S_mo_297586.Space 0) 1, f l x = 0 := by
        intro x hx
        have hlap0 : OMA.S_mo_297586.lap (f l) x = 0 := by
          simp [OMA.S_mo_297586.lap]
        have hle : l * f l x ≤ 0 := by linarith [hf_lap l hl x hx]
        have hf0 : f l x ≤ 0 := nonpos_of_mul_nonpos_right hle hl
        exact le_antisymm hf0 (hf_nonneg l hl x hx)
      have hset : (fun x => |f l x|) '' ball (0 : OMA.S_mo_297586.Space 0) (1 / 2) = {0} := by
        ext y
        simp only [mem_image, mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx1 : x ∈ ball (0 : OMA.S_mo_297586.Space 0) 1 :=
            Metric.ball_subset_ball (by norm_num) hx
          rw [h_eq0 x hx1, abs_zero]
        · rintro rfl
          refine ⟨0, Metric.mem_ball_self (by norm_num), ?_⟩
          rw [h_eq0 0 (Metric.mem_ball_self (by norm_num)), abs_zero]
      rw [hset, csSup_singleton]
    have hev : (fun l => sSup ((fun x => |f l x|) ''
        ball (0 : OMA.S_mo_297586.Space 0) (1 / 2))) =ᶠ[atTop] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl
      exact h_zero l hl
    exact tendsto_const_nhds.congr' hev.symm
  | succ m =>
    obtain ⟨M, hM0, hM_bound⟩ := OMA_mo_297586_aux.uniform_bound_subharmonic (m := m)
    let M' := Real.sqrt M
    have hM'0 : 0 ≤ M' := Real.sqrt_nonneg M
    have h_unif_f : ∀ l > 0, ∀ x ∈ ball (0 : OMA.S_mo_297586.Space (m + 1)) (3 / 4),
        f l x ≤ M' := by
      intro l hl x hx
      let g : OMA.S_mo_297586.Space (m + 1) → ℝ := fun y => (f l y) ^ 2
      have hg_cd : ContDiffOn ℝ ∞ g (ball 0 1) := (hf_cd l hl).pow 2
      have hg_nn : ∀ y ∈ ball (0 : OMA.S_mo_297586.Space (m + 1)) 1, 0 ≤ g y :=
        fun y _ => sq_nonneg _
      have hg_eq : (fun y => |f l y| ^ 2) = g := by ext y; simp [g, sq_abs]
      have hg_int : IntegrableOn g (ball 0 1) := by
        rw [← hg_eq]; exact (hf_int l hl).1
      have hg_le : (∫ y in ball 0 1, g y) ≤ 1 := by
        rw [← hg_eq]; exact (hf_int l hl).2
      have hg_lap : ∀ y ∈ ball (0 : OMA.S_mo_297586.Space (m + 1)) 1,
          0 ≤ OMA.S_mo_297586.lap g y := by
        intro y hy
        have hfy_cd : ContDiffAt ℝ 2 (f l) y :=
          OMA_mo_297586_aux.contDiffAt_two_of_infty ((hf_cd l hl).contDiffAt (isOpen_ball.mem_nhds hy))
        have hfy_nn : 0 ≤ f l y := hf_nonneg l hl y hy
        have hfy_lap : 0 ≤ OMA.S_mo_297586.lap (f l) y :=
          le_trans (mul_nonneg hl.le hfy_nn) (hf_lap l hl y hy)
        exact OMA_mo_297586_aux.lap_sq_nonneg hfy_cd hfy_nn hfy_lap
      have hsq : (f l x) ^ 2 ≤ M := hM_bound g hg_cd hg_nn hg_int hg_le hg_lap x hx
      calc f l x ≤ Real.sqrt ((f l x) ^ 2) := Real.le_sqrt_of_sq_le (le_refl _)
        _ ≤ Real.sqrt M := Real.sqrt_le_sqrt hsq
    let r : ℝ := 1 / (4 * Real.sqrt ((m + 1 : ℕ) : ℝ))
    have hr_pos : 0 < r := by positivity
    have h_pointwise : ∀ l > 0, ∀ x₀ ∈ ball (0 : OMA.S_mo_297586.Space (m + 1)) (1 / 2),
        f l x₀ ≤ (M' + 1) / Real.cosh (Real.sqrt (l / (m + 1 : ℕ)) * r) := by
      intro l hl x₀ hx₀
      let k := Real.sqrt (l / ((m + 1 : ℕ) : ℝ))
      have hk_pos : 0 < k := by positivity
      have hk_sq : ((m + 1 : ℕ) : ℝ) * k ^ 2 = l := by
        simp only [k]
        rw [Real.sq_sqrt (by positivity)]
        have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      let u : OMA.S_mo_297586.Space (m + 1) → ℝ :=
        fun y => ∏ i : Fin (m + 1), Real.cosh (k * (y i - x₀ i))
      have hu_cd : ContDiff ℝ ∞ u := by
        apply contDiff_prod
        intro i _
        refine Real.contDiff_cosh.comp (contDiff_const.mul ?_)
        exact (EuclideanSpace.proj i : OMA.S_mo_297586.Space (m + 1) →L[ℝ] ℝ).contDiff.sub
          contDiff_const
      have hu_lap : ∀ y, OMA.S_mo_297586.lap u y = l * u y := by
        intro y
        simp only [OMA.S_mo_297586.lap]
        have h_term : ∀ i : Fin (m + 1),
            OMA.S_mo_297586.partialD i (OMA.S_mo_297586.partialD i u) y = k ^ 2 * u y := by
          intro i
          rw [OMA_mo_297586_aux.partialD_eq_deriv_line i
            (OMA_mo_297586_aux.contDiffAt_two_of_infty hu_cd.contDiffAt)]
          let C : ℝ := ∏ j ∈ Finset.univ.erase i, Real.cosh (k * (y j - x₀ j))
          have h_line_eq : (fun s : ℝ => u (y + s • OMA_mo_297586_aux.eVec i)) =
              fun s => Real.cosh (k * (y i + s - x₀ i)) * C := by
            ext s
            simp only [u, C]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            congr 1
            · simp [OMA_mo_297586_aux.eVec_apply]
            · apply Finset.prod_congr rfl
              intro j hj
              have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
              simp [OMA_mo_297586_aux.eVec_apply, hji]
          rw [h_line_eq]
          have hd1_pt : ∀ s : ℝ, HasDerivAt (fun s' => Real.cosh (k * (y i + s' - x₀ i)) * C)
              (k * Real.sinh (k * (y i + s - x₀ i)) * C) s := by
            intro s
            have h1 : HasDerivAt (fun s' => k * (y i + s' - x₀ i)) k s := by
              have ha : HasDerivAt (fun s' => y i + s' - x₀ i) 1 s :=
                ((hasDerivAt_id s).const_add (y i)).sub_const (x₀ i)
              simpa using ha.const_mul k
            have h2 := ((Real.hasDerivAt_cosh (k * (y i + s - x₀ i))).comp s h1).mul_const C
            refine h2.congr_deriv ?_
            ring
          have hd1 : deriv (fun s => Real.cosh (k * (y i + s - x₀ i)) * C) =
              fun s => k * Real.sinh (k * (y i + s - x₀ i)) * C :=
            funext (fun s => (hd1_pt s).deriv)
          rw [hd1]
          have h1 : HasDerivAt (fun s => k * (y i + s - x₀ i)) k 0 := by
            have ha : HasDerivAt (fun s => y i + s - x₀ i) 1 0 :=
              ((hasDerivAt_id 0).const_add (y i)).sub_const (x₀ i)
            simpa using ha.const_mul k
          have h2 : HasDerivAt (fun s => k * Real.sinh (k * (y i + s - x₀ i)) * C)
              (k * (Real.cosh (k * (y i + 0 - x₀ i)) * k) * C) 0 := by
            have hsinh := ((Real.hasDerivAt_sinh (k * (y i + 0 - x₀ i))).comp 0 h1)
            change HasDerivAt (fun s => Real.sinh (k * (y i + s - x₀ i))) _ 0 at hsinh
            exact (hsinh.const_mul k).mul_const C
          have h3 : k ^ 2 * Real.cosh (k * (y i - x₀ i)) * C = k ^ 2 * u y := by
            have hu_split : u y = Real.cosh (k * (y i - x₀ i)) * C :=
              (Finset.mul_prod_erase Finset.univ (fun j => Real.cosh (k * (y j - x₀ j)))
                (Finset.mem_univ i)).symm
            rw [hu_split]; ring
          rw [← h3, h2.deriv]
          simp only [add_zero]
          ring
        simp_rw [h_term, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, hk_sq]
      let c := (M' + 1) / Real.cosh (k * r)
      let h : OMA.S_mo_297586.Space (m + 1) → ℝ := fun y => f l y - c * u y
      let Q : Set (OMA.S_mo_297586.Space (m + 1)) := {y | ∀ i, |y i - x₀ i| ≤ r}
      have hQ_sub : Q ⊆ ball 0 (3 / 4) := by
        intro y hy
        have hnorm_sq : ‖y - x₀‖ ^ 2 ≤ 1 / 16 := by
          have hle : ∑ i : Fin (m + 1), ((y - x₀) i) ^ 2 ≤ ∑ _i : Fin (m + 1), r ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            have hi : |(y - x₀) i| ≤ r := by simpa using hy i
            rw [← sq_abs ((y - x₀) i)]
            nlinarith [abs_nonneg ((y - x₀) i)]
          have hsum_r : ∑ _i : Fin (m + 1), r ^ 2 = ((m + 1 : ℕ) : ℝ) * r ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
          have hnr : ((m + 1 : ℕ) : ℝ) * r ^ 2 = 1 / 16 := by
            simp only [r, div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m + 1 : ℕ))]
            have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp; norm_num
          calc ‖y - x₀‖ ^ 2 = ∑ i : Fin (m + 1), ((y - x₀) i) ^ 2 :=
                OMA_mo_297586_aux.norm_sq_eq_sum_sq (y - x₀)
            _ ≤ ∑ _i : Fin (m + 1), r ^ 2 := hle
            _ = ((m + 1 : ℕ) : ℝ) * r ^ 2 := hsum_r
            _ = 1 / 16 := hnr
        have hnorm_le : ‖y - x₀‖ ≤ 1 / 4 := by
          nlinarith [norm_nonneg (y - x₀)]
        rw [mem_ball_zero_iff] at hx₀ ⊢
        calc ‖y‖ = ‖(y - x₀) + x₀‖ := by congr 1; abel
          _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ < 1 / 4 + 1 / 2 := by linarith
          _ = 3 / 4 := by norm_num
      have hQ_ball1 : Q ⊆ ball 0 1 := hQ_sub.trans (Metric.ball_subset_ball (by norm_num))
      have hQ_closed : IsClosed Q := by
        have h_eq : Q = ⋂ i : Fin (m + 1), {y : OMA.S_mo_297586.Space (m + 1) | |y i - x₀ i| ≤ r} := by
          ext y; simp [Q]
        rw [h_eq]
        apply isClosed_iInter
        intro i
        have hcont : Continuous (fun y : OMA.S_mo_297586.Space (m + 1) => |y i - x₀ i|) :=
          ((EuclideanSpace.proj i).continuous.sub continuous_const).abs
        exact isClosed_Iic.preimage hcont
      have hQ_sub_cb : Q ⊆ closedBall x₀ (1 / 4) := by
        intro y hy
        rw [mem_closedBall_iff_norm]
        have hnorm_sq : ‖y - x₀‖ ^ 2 ≤ 1 / 16 := by
          have hle : ∑ i : Fin (m + 1), ((y - x₀) i) ^ 2 ≤ ∑ _i : Fin (m + 1), r ^ 2 := by
            apply Finset.sum_le_sum
            intro i _
            have hi : |(y - x₀) i| ≤ r := by simpa using hy i
            rw [← sq_abs ((y - x₀) i)]
            nlinarith [abs_nonneg ((y - x₀) i)]
          have hsum_r : ∑ _i : Fin (m + 1), r ^ 2 = ((m + 1 : ℕ) : ℝ) * r ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
          have hnr : ((m + 1 : ℕ) : ℝ) * r ^ 2 = 1 / 16 := by
            simp only [r, div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m + 1 : ℕ))]
            have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp; norm_num
          calc ‖y - x₀‖ ^ 2 = ∑ i : Fin (m + 1), ((y - x₀) i) ^ 2 :=
                OMA_mo_297586_aux.norm_sq_eq_sum_sq (y - x₀)
            _ ≤ ∑ _i : Fin (m + 1), r ^ 2 := hle
            _ = ((m + 1 : ℕ) : ℝ) * r ^ 2 := hsum_r
            _ = 1 / 16 := hnr
        nlinarith [norm_nonneg (y - x₀)]
      have hQ_compact : IsCompact Q := (isCompact_closedBall x₀ (1 / 4)).of_isClosed_subset hQ_closed hQ_sub_cb
      have hx₀_Q : x₀ ∈ Q := fun i => by simp [hr_pos.le]
      have hh_cont : ContinuousOn h Q :=
        ((hf_cd l hl).continuousOn.mono hQ_ball1).sub (continuousOn_const.mul hu_cd.continuous.continuousOn)
      obtain ⟨y', hy'Q, hy'max⟩ := hQ_compact.exists_isMaxOn ⟨x₀, hx₀_Q⟩ hh_cont
      have hh_nonpos : h x₀ ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hy'_pos : 0 < h y' := lt_of_lt_of_le hpos (hy'max hx₀_Q)
        have hy'_int : ∀ i : Fin (m + 1), |y' i - x₀ i| < r := by
          intro i
          rcases lt_or_eq_of_le (hy'Q i) with hlt | heq
          · exact hlt
          · exfalso
            have hu_ge : Real.cosh (k * r) ≤ u y' := by
              have h_fac_eq : Real.cosh (k * (y' i - x₀ i)) = Real.cosh (k * r) := by
                rcases abs_cases (y' i - x₀ i) with ⟨hval, _⟩ | ⟨hval, _⟩
                · rw [← hval, heq]
                · rw [← Real.cosh_neg (k * (y' i - x₀ i)), ← mul_neg, ← hval, heq]
              have h_rest_ge : 1 ≤ ∏ j ∈ Finset.univ.erase i, Real.cosh (k * (y' j - x₀ j)) :=
                Finset.one_le_prod (fun j _ => Real.one_le_cosh _)
              have hu_split : u y' = Real.cosh (k * (y' i - x₀ i)) *
                  ∏ j ∈ Finset.univ.erase i, Real.cosh (k * (y' j - x₀ j)) :=
                (Finset.mul_prod_erase Finset.univ (fun j => Real.cosh (k * (y' j - x₀ j)))
                  (Finset.mem_univ i)).symm
              rw [hu_split, h_fac_eq]
              exact le_mul_of_one_le_right (Real.cosh_pos _).le h_rest_ge
            have hc_pos : 0 ≤ c := by
              have hcosh_pos : 0 < Real.cosh (k * r) := Real.cosh_pos _
              positivity
            have hcu : M' + 1 ≤ c * u y' := by
              calc M' + 1 = c * Real.cosh (k * r) := by
                    simp only [c]; field_simp [(Real.cosh_pos _).ne']
                _ ≤ c * u y' := mul_le_mul_of_nonneg_left hu_ge hc_pos
            have hf_le : f l y' ≤ M' := h_unif_f l hl y' (hQ_sub hy'Q)
            have hy'_neg : h y' ≤ -1 := by simp only [h]; linarith
            linarith
        have hQ_nhds : Q ∈ 𝓝 y' := by
          have h_open : IsOpen {y : OMA.S_mo_297586.Space (m + 1) | ∀ i, |y i - x₀ i| < r} := by
            have h_eq : {y : OMA.S_mo_297586.Space (m + 1) | ∀ i, |y i - x₀ i| < r} =
                ⋂ i : Fin (m + 1), {y | |y i - x₀ i| < r} := by ext y; simp
            rw [h_eq]
            apply isOpen_iInter_of_finite
            intro i
            exact isOpen_Iio.preimage ((EuclideanSpace.proj i).continuous.sub continuous_const).abs
          have hsub_open : {y : OMA.S_mo_297586.Space (m + 1) | ∀ i, |y i - x₀ i| < r} ⊆ Q :=
            fun y hy i => (hy i).le
          exact mem_of_superset (h_open.mem_nhds hy'_int) hsub_open
        have hlocal : IsLocalMax h y' := by
          filter_upwards [hQ_nhds] with y hy
          exact hy'max hy
        have hh_cd : ContDiffAt ℝ 2 h y' :=
          (OMA_mo_297586_aux.contDiffAt_two_of_infty
            ((hf_cd l hl).contDiffAt (isOpen_ball.mem_nhds (hQ_ball1 hy'Q)))).sub
            (contDiffAt_const.mul (OMA_mo_297586_aux.contDiffAt_two_of_infty hu_cd.contDiffAt))
        have hlap_le : OMA.S_mo_297586.lap h y' ≤ 0 :=
          OMA_mo_297586_aux.lap_nonpos_of_isLocalMax hh_cd hlocal
        have hlap_eq : OMA.S_mo_297586.lap h y' =
            OMA.S_mo_297586.lap (f l) y' - c * OMA.S_mo_297586.lap u y' :=
          OMA_mo_297586_aux.lap_sub_const_mul c
            (OMA_mo_297586_aux.contDiffAt_two_of_infty
              ((hf_cd l hl).contDiffAt (isOpen_ball.mem_nhds (hQ_ball1 hy'Q))))
            (OMA_mo_297586_aux.contDiffAt_two_of_infty hu_cd.contDiffAt)
        have hlap_gt : 0 < OMA.S_mo_297586.lap h y' := by
          rw [hlap_eq, hu_lap y']
          have hfl : l * f l y' ≤ OMA.S_mo_297586.lap (f l) y' := hf_lap l hl y' (hQ_ball1 hy'Q)
          have hlh : 0 < l * h y' := mul_pos hl hy'_pos
          simp only [h] at hlh
          linarith
        linarith
      have hu_x₀ : u x₀ = 1 := by simp [u]
      simp only [h, hu_x₀, mul_one] at hh_nonpos
      linarith
    have h_sup_le : ∀ l > 0,
        0 ≤ sSup ((fun x => |f l x|) '' ball (0 : OMA.S_mo_297586.Space (m + 1)) (1 / 2)) ∧
        sSup ((fun x => |f l x|) '' ball (0 : OMA.S_mo_297586.Space (m + 1)) (1 / 2)) ≤
          (M' + 1) / Real.cosh (Real.sqrt (l / (m + 1 : ℕ)) * r) := by
      intro l hl
      have hne : ((fun x => |f l x|) '' ball (0 : OMA.S_mo_297586.Space (m + 1)) (1 / 2)).Nonempty :=
        ⟨|f l 0|, 0, Metric.mem_ball_self (by norm_num), rfl⟩
      have hbdd : BddAbove ((fun x => |f l x|) '' ball (0 : OMA.S_mo_297586.Space (m + 1)) (1 / 2)) := by
        refine ⟨(M' + 1) / Real.cosh (Real.sqrt (l / (m + 1 : ℕ)) * r), ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        have hx1 : x ∈ ball (0 : OMA.S_mo_297586.Space (m + 1)) 1 :=
          Metric.ball_subset_ball (by norm_num) hx
        rw [abs_of_nonneg (hf_nonneg l hl x hx1)]
        exact h_pointwise l hl x hx
      refine ⟨?_, csSup_le hne ?_⟩
      · exact le_trans (abs_nonneg _) (le_csSup hbdd ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩)
      · rintro _ ⟨x, hx, rfl⟩
        dsimp only
        have hx1 : x ∈ ball (0 : OMA.S_mo_297586.Space (m + 1)) 1 :=
          Metric.ball_subset_ball (by norm_num) hx
        rw [abs_of_nonneg (hf_nonneg l hl x hx1)]
        exact h_pointwise l hl x hx
    have h_tendsto_bound :
        Tendsto (fun l : ℝ => (M' + 1) / Real.cosh (Real.sqrt (l / (m + 1 : ℕ)) * r)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun l : ℝ => Real.sqrt (l / (m + 1 : ℕ)) * r) atTop atTop := by
        have hdiv : Tendsto (fun l : ℝ => l / ((m + 1 : ℕ) : ℝ)) atTop atTop :=
          Tendsto.atTop_div_const (by positivity) tendsto_id
        have hsqrt : Tendsto (fun l : ℝ => Real.sqrt (l / (m + 1 : ℕ))) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp hdiv
        exact hsqrt.atTop_mul_const hr_pos
      have hcosh : Tendsto (fun l : ℝ => Real.cosh (Real.sqrt (l / (m + 1 : ℕ)) * r)) atTop atTop := by
        have h_exp : Tendsto (fun x : ℝ => Real.exp x / 2) atTop atTop :=
          Tendsto.atTop_div_const (by norm_num) Real.tendsto_exp_atTop
        refine tendsto_atTop_mono (fun x => ?_) (h_exp.comp h1)
        dsimp only [Function.comp_apply]
        rw [Real.cosh_eq]
        linarith [Real.exp_pos (-(Real.sqrt (x / ↑(m + 1)) * r))]
      exact tendsto_const_nhds.div_atTop hcosh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tendsto_bound
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl; exact (h_sup_le l hl).1)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with l hl; exact (h_sup_le l hl).2)
