import OMAStatements.S_mo_300604

-- Problem: Almost monochromatic point sets
-- Upstream: formal-conjectures statements/mo-300604.lean:0 (declaration OMA.S_mo_300604.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_300604

noncomputable def colorOf (m a : ℤ) (b : ℕ) : Fin 5 :=
  if m % 2 = 0 then
    if (a * (b : ℤ)) % 4 = 1 then 0 else 1
  else
    if (a * (b : ℤ)) % 4 = 1 then 2 else 3

noncomputable def cRat (q : ℚ) : Fin 5 :=
  if q = 0 then 4
  else
    let m : ℤ := (q.num.natAbs.factorization 2 : ℤ) - (q.den.factorization 2 : ℤ)
    let a : ℤ := q.num.sign * (ordCompl[2] q.num.natAbs : ℤ)
    let b : ℕ := ordCompl[2] q.den
    colorOf m a b

lemma cRat_zero : cRat 0 = 4 := if_pos rfl

lemma not_two_dvd_ordCompl (n : ℕ) (hn : n ≠ 0) : ¬ (2 : ℤ) ∣ (ordCompl[2] n : ℤ) := by
  intro h
  have h2 : 2 ∣ ordCompl[2] n := Int.ofNat_dvd.mp h
  exact Nat.not_dvd_ordCompl Nat.prime_two hn h2

lemma cRat_eq_colorOf_aux {m₁ m₂ a₁ a₂ : ℤ} {b₁ b₂ : ℕ}
    (ha₁ : ¬ (2 : ℤ) ∣ a₁) (hb₁ : ¬ (2 : ℤ) ∣ (b₁ : ℤ)) (hb₁0 : 0 < b₁)
    (ha₂ : ¬ (2 : ℤ) ∣ a₂) (hb₂ : ¬ (2 : ℤ) ∣ (b₂ : ℤ)) (hb₂0 : 0 < b₂)
    (h_le : m₁ ≤ m₂)
    (heq : (2 : ℚ) ^ m₁ * ((a₁ : ℚ) / b₁) = (2 : ℚ) ^ m₂ * ((a₂ : ℚ) / b₂)) :
    colorOf m₁ a₁ b₁ = colorOf m₂ a₂ b₂ := by
  have hb₁q : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁0.ne'
  have hb₂q : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂0.ne'
  have hpow : (2 : ℚ) ^ m₂ = (2 : ℚ) ^ m₁ * (2 : ℚ) ^ (m₂ - m₁) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), add_sub_cancel]
  rw [hpow, mul_assoc] at heq
  have h2m : (2 : ℚ) ^ m₁ ≠ 0 := zpow_ne_zero m₁ (by norm_num)
  have hq' : (a₁ : ℚ) / b₁ = (2 : ℚ) ^ (m₂ - m₁) * ((a₂ : ℚ) / b₂) :=
    mul_left_cancel₀ h2m heq
  have hk_nonneg : 0 ≤ m₂ - m₁ := sub_nonneg.mpr h_le
  set k : ℕ := (m₂ - m₁).toNat
  have hk : (m₂ - m₁) = (k : ℤ) := (Int.toNat_of_nonneg hk_nonneg).symm
  rw [hk, zpow_natCast] at hq'
  have hq'' : (a₁ : ℚ) * (b₂ : ℚ) = (2 : ℚ) ^ k * ((a₂ : ℚ) * (b₁ : ℚ)) := by
    field_simp [hb₁q, hb₂q] at hq' ⊢
    linarith
  have hint : a₁ * (b₂ : ℤ) = (2 : ℤ) ^ k * (a₂ * (b₁ : ℤ)) := by
    exact_mod_cast hq''
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne
    have h2dvd_pow : (2 : ℤ) ∣ (2 : ℤ) ^ k := dvd_pow_self 2 hk_pos.ne'
    have h2dvd_lhs : (2 : ℤ) ∣ a₁ * (b₂ : ℤ) := by
      rw [hint]
      exact dvd_mul_of_dvd_left h2dvd_pow _
    have ha₁_mod : a₁ % 2 = 1 := by omega
    have hb₂_mod : (b₂ : ℤ) % 2 = 1 := by omega
    have hmod_lhs : (a₁ * (b₂ : ℤ)) % 2 = 1 := by simp [Int.mul_emod, ha₁_mod, hb₂_mod]
    have hmod_zero : (a₁ * (b₂ : ℤ)) % 2 = 0 := Int.emod_eq_zero_of_dvd h2dvd_lhs
    omega
  have hm : m₁ = m₂ := by omega
  rw [hk0] at hint
  subst hm
  simp only [pow_zero, one_mul] at hint
  have hmul : (a₁ * (b₁ : ℤ)) * ((b₂ : ℤ) * (b₂ : ℤ)) =
      (a₂ * (b₂ : ℤ)) * ((b₁ : ℤ) * (b₁ : ℤ)) := by
    calc (a₁ * (b₁ : ℤ)) * ((b₂ : ℤ) * (b₂ : ℤ))
        = (a₁ * (b₂ : ℤ)) * (b₁ : ℤ) * (b₂ : ℤ) := by ring
      _ = (a₂ * (b₁ : ℤ)) * (b₁ : ℤ) * (b₂ : ℤ) := by rw [hint]
      _ = (a₂ * (b₂ : ℤ)) * ((b₁ : ℤ) * (b₁ : ℤ)) := by ring
  have hb₁_mod : (b₁ : ℤ) % 2 = 1 := by omega
  have hb₂_mod : (b₂ : ℤ) % 2 = 1 := by omega
  have hb₁_sq : ((b₁ : ℤ) * (b₁ : ℤ)) % 4 = 1 := by
    have : (b₁ : ℤ) % 4 = 1 ∨ (b₁ : ℤ) % 4 = 3 := by omega
    rcases this with h | h <;> simp [Int.mul_emod, h]
  have hb₂_sq : ((b₂ : ℤ) * (b₂ : ℤ)) % 4 = 1 := by
    have : (b₂ : ℤ) % 4 = 1 ∨ (b₂ : ℤ) % 4 = 3 := by omega
    rcases this with h | h <;> simp [Int.mul_emod, h]
  have hmod4 : (a₁ * (b₁ : ℤ)) % 4 = (a₂ * (b₂ : ℤ)) % 4 := by
    have h1 := congrArg (· % 4) hmul
    rw [Int.mul_emod (a₁ * (b₁ : ℤ)), hb₂_sq, mul_one, Int.emod_emod] at h1
    rw [Int.mul_emod (a₂ * (b₂ : ℤ)), hb₁_sq, mul_one, Int.emod_emod] at h1
    exact h1
  simp only [colorOf, hmod4]

lemma colorOf_lt_four (m a : ℤ) (b : ℕ) : colorOf m a b < 4 := by
  unfold colorOf
  split_ifs <;> decide

lemma rat_rep_exact {q : ℚ} (hq : q ≠ 0) :
    ¬ (2 : ℤ) ∣ (q.num.sign * (ordCompl[2] q.num.natAbs : ℤ)) ∧
    ¬ (2 : ℤ) ∣ (ordCompl[2] q.den : ℤ) ∧
    0 < ordCompl[2] q.den ∧
    q = (2 : ℚ) ^ ((q.num.natAbs.factorization 2 : ℤ) - (q.den.factorization 2 : ℤ)) *
      (((q.num.sign * (ordCompl[2] q.num.natAbs : ℤ) : ℤ) : ℚ) / (ordCompl[2] q.den : ℕ)) := by
  have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hnum_abs0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum0
  have hden0 : q.den ≠ 0 := q.den_nz
  refine ⟨?_, not_two_dvd_ordCompl q.den hden0,
    Nat.pos_of_ne_zero (Nat.ordCompl_pos 2 hden0).ne', ?_⟩
  · intro hd
    by_cases hpos : 0 < q.num
    · have hs : q.num.sign = 1 := Int.sign_eq_one_iff_pos.mpr hpos
      rw [hs, one_mul] at hd
      exact not_two_dvd_ordCompl q.num.natAbs hnum_abs0 hd
    · have hneg : q.num < 0 := lt_of_le_of_ne (not_lt.mp hpos) hnum0
      have hs : q.num.sign = -1 := Int.sign_eq_neg_one_iff_neg.mpr hneg
      rw [hs, neg_one_mul, dvd_neg] at hd
      exact not_two_dvd_ordCompl q.num.natAbs hnum_abs0 hd
  · set e₁ : ℕ := q.num.natAbs.factorization 2
    set e₂ : ℕ := q.den.factorization 2
    set o₁ : ℕ := ordCompl[2] q.num.natAbs
    set o₂ : ℕ := ordCompl[2] q.den
    have h1 : q.num.natAbs = 2 ^ e₁ * o₁ := (Nat.ordProj_mul_ordCompl_eq_self q.num.natAbs 2).symm
    have h2 : q.den = 2 ^ e₂ * o₂ := (Nat.ordProj_mul_ordCompl_eq_self q.den 2).symm
    have h1z : (q.num.natAbs : ℤ) = (2 : ℤ) ^ e₁ * (o₁ : ℤ) := by exact_mod_cast h1
    have hnum_z : q.num = q.num.sign * ((2 : ℤ) ^ e₁ * (o₁ : ℤ)) := by
      rw [← h1z, Int.sign_mul_natAbs]
    have hden_z : (q.den : ℤ) = (2 : ℤ) ^ e₂ * (o₂ : ℤ) := by exact_mod_cast h2
    have hnum_q : (q.num : ℚ) = (q.num.sign : ℚ) * ((2 : ℚ) ^ e₁ * (o₁ : ℚ)) := by
      exact_mod_cast hnum_z
    have hden_q : (q.den : ℚ) = (2 : ℚ) ^ e₂ * (o₂ : ℚ) := by exact_mod_cast hden_z
    conv_lhs => rw [← Rat.num_div_den q, hnum_q, hden_q]
    change (q.num.sign : ℚ) * ((2 : ℚ) ^ e₁ * (o₁ : ℚ)) / ((2 : ℚ) ^ e₂ * (o₂ : ℚ)) =
      (2 : ℚ) ^ ((e₁ : ℤ) - (e₂ : ℤ)) * (((q.num.sign * (o₁ : ℤ) : ℤ) : ℚ) / (o₂ : ℚ))
    rw [Int.cast_mul, Int.cast_natCast, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0),
      zpow_natCast, zpow_natCast]
    have ho₂q : (o₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ordCompl_pos 2 hden0).ne'
    have hpow_den : (2 : ℚ) ^ e₂ ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hpow_den, ho₂q]

lemma rat_rep_parts {q : ℚ} (hq : q ≠ 0) :
    ∃ m a : ℤ, ∃ b : ℕ,
      ¬ (2 : ℤ) ∣ a ∧ ¬ (2 : ℤ) ∣ (b : ℤ) ∧ 0 < b ∧ q = (2 : ℚ) ^ m * ((a : ℚ) / b) :=
  ⟨_, _, _, rat_rep_exact hq⟩

lemma cRat_eq_colorOf {q : ℚ} {m a : ℤ} {b : ℕ}
    (ha : ¬ (2 : ℤ) ∣ a) (hb : ¬ (2 : ℤ) ∣ (b : ℤ)) (hb0 : 0 < b)
    (hq : q = (2 : ℚ) ^ m * ((a : ℚ) / b)) :
    cRat q = colorOf m a b := by
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at ha
    exact ha (dvd_zero 2)
  have hq0 : q ≠ 0 := by
    rw [hq]
    refine mul_ne_zero (zpow_ne_zero m (by norm_num)) ?_
    exact div_ne_zero (Int.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hb0.ne')
  simp only [cRat, if_neg hq0]
  obtain ⟨ha₀, hb₀, hb₀0, hq₀⟩ := rat_rep_exact hq0
  rcases le_total ((q.num.natAbs.factorization 2 : ℤ) - (q.den.factorization 2 : ℤ)) m with hm | hm
  · exact cRat_eq_colorOf_aux ha₀ hb₀ hb₀0 ha hb hb0 hm (hq₀.symm.trans hq)
  · exact (cRat_eq_colorOf_aux ha hb hb0 ha₀ hb₀ hb₀0 hm (hq.symm.trans hq₀)).symm

lemma cRat_one : cRat 1 = 0 := by
  have h := cRat_eq_colorOf (q := 1) (m := 0) (a := 1) (b := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa [colorOf] using h

lemma cRat_three_ap {x h : ℚ} (hh : h ≠ 0)
    (h01 : cRat x = cRat (x + h)) (h02 : cRat x = cRat (x + 2 * h)) :
    cRat (x + 3 * h) = cRat x := by
  have hx0 : x ≠ 0 := by
    intro hx
    rw [hx, cRat_zero, zero_add] at h01
    simp only [cRat, if_neg hh] at h01
    have hlt := colorOf_lt_four
      ((h.num.natAbs.factorization 2 : ℤ) - (h.den.factorization 2 : ℤ))
      (h.num.sign * (ordCompl[2] h.num.natAbs : ℤ))
      (ordCompl[2] h.den)
    rw [← h01] at hlt
    exact absurd hlt (by decide)
  have hxh0 : x + h ≠ 0 := by
    intro hxh
    have hx_eq : x = -h := eq_neg_of_add_eq_zero_left hxh
    rw [hxh, hx_eq, cRat_zero] at h01
    have hne : -h ≠ 0 := neg_ne_zero.mpr hh
    simp only [cRat, if_neg hne] at h01
    have hlt := colorOf_lt_four
      (((-h).num.natAbs.factorization 2 : ℤ) - ((-h).den.factorization 2 : ℤ))
      ((-h).num.sign * (ordCompl[2] (-h).num.natAbs : ℤ))
      (ordCompl[2] (-h).den)
    rw [h01] at hlt
    exact absurd hlt (by decide)
  have hx2h0 : x + 2 * h ≠ 0 := by
    intro hx2h
    have hx_eq : x = -(2 * h) := eq_neg_of_add_eq_zero_left hx2h
    rw [hx2h, hx_eq, cRat_zero] at h02
    have hne : -(2 * h) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hh)
    simp only [cRat, if_neg hne] at h02
    have hlt := colorOf_lt_four
      (((-(2 * h)).num.natAbs.factorization 2 : ℤ) - ((-(2 * h)).den.factorization 2 : ℤ))
      ((-(2 * h)).num.sign * (ordCompl[2] (-(2 * h)).num.natAbs : ℤ))
      (ordCompl[2] (-(2 * h)).den)
    rw [h02] at hlt
    exact absurd hlt (by decide)
  obtain ⟨m, a₁, b₁, ha₁, hb₁, hb₁0, hx_rep⟩ := rat_rep_parts hx0
  obtain ⟨k, a₂, b₂, ha₂, hb₂, hb₂0, hh_rep⟩ := rat_rep_parts hh
  have hb₁q : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁0.ne'
  have hb₂q : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂0.ne'
  have hb₁₂ : ¬ (2 : ℤ) ∣ ((b₁ * b₂ : ℕ) : ℤ) := by
    push_cast
    intro hd
    have hb₁' : (b₁ : ℤ) % 2 = 1 := by omega
    have hb₂' : (b₂ : ℤ) % 2 = 1 := by omega
    have hmod1 : ((b₁ : ℤ) * (b₂ : ℤ)) % 2 = 1 := by simp [Int.mul_emod, hb₁', hb₂']
    have hmod0 : ((b₁ : ℤ) * (b₂ : ℤ)) % 2 = 0 := Int.emod_eq_zero_of_dvd hd
    omega
  have hb₁₂0 : 0 < b₁ * b₂ := Nat.mul_pos hb₁0 hb₂0
  have hcx : cRat x = colorOf m a₁ b₁ := cRat_eq_colorOf ha₁ hb₁ hb₁0 hx_rep
  have ha₁b₂_odd : (a₁ * (b₂ : ℤ)) % 2 = 1 := by
    have ha₁' : a₁ % 2 = 1 := by omega
    have hb₂' : (b₂ : ℤ) % 2 = 1 := by omega
    simp [Int.mul_emod, ha₁', hb₂']
  rcases lt_trichotomy m k with hmk | rfl | hkm
  · -- m < k
    by_cases hkm1 : k = m + 1
    · -- k = m + 1: cRat x ≠ cRat (x + h)
      have hnum_odd : ¬ (2 : ℤ) ∣ (a₁ * (b₂ : ℤ) + 2 * (a₂ * (b₁ : ℤ))) := by
        intro hdvd
        have hmod : (a₁ * (b₂ : ℤ) + 2 * (a₂ * (b₁ : ℤ))) % 2 = 0 := Int.emod_eq_zero_of_dvd hdvd
        omega
      have hxh_rep : x + h = (2 : ℚ) ^ m *
          (((a₁ * (b₂ : ℤ) + 2 * (a₂ * (b₁ : ℤ)) : ℤ) : ℚ) / (b₁ * b₂ : ℕ)) := by
        rw [hx_rep, hh_rep, hkm1, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
        push_cast
        field_simp [hb₁q, hb₂q]
      have hcxh : cRat (x + h) = colorOf m (a₁ * (b₂ : ℤ) + 2 * (a₂ * (b₁ : ℤ))) (b₁ * b₂) :=
        cRat_eq_colorOf hnum_odd hb₁₂ hb₁₂0 hxh_rep
      rw [hcx, hcxh] at h01
      exfalso
      have hb₂_sq : ((b₂ : ℤ) * (b₂ : ℤ)) % 4 = 1 := by
        have : (b₂ : ℤ) % 4 = 1 ∨ (b₂ : ℤ) % 4 = 3 := by omega
        rcases this with h | h <;> simp [Int.mul_emod, h]
      have ha₂b₁b₂ : (a₂ * (b₁ : ℤ) * (b₁ : ℤ) * (b₂ : ℤ)) % 2 = 1 := by
        have : a₂ % 2 = 1 := by omega
        have : (b₁ : ℤ) % 2 = 1 := by omega
        have : (b₂ : ℤ) % 2 = 1 := by omega
        simp [Int.mul_emod, *]
      have ha₁b₁_odd : (a₁ * (b₁ : ℤ)) % 2 = 1 := by
        have ha₁' : a₁ % 2 = 1 := by omega
        have hb₁' : (b₁ : ℤ) % 2 = 1 := by omega
        simp [Int.mul_emod, ha₁', hb₁']
      have hmod_plus2 : ((a₁ * (b₂ : ℤ) + 2 * (a₂ * (b₁ : ℤ))) * ((b₁ * b₂ : ℕ) : ℤ)) % 4 =
          ((a₁ * (b₁ : ℤ)) + 2) % 4 := by
        have hexp : (a₁ * (b₂ : ℤ) + 2 * (a₂ * (b₁ : ℤ))) * ((b₁ * b₂ : ℕ) : ℤ) =
            (a₁ * (b₁ : ℤ)) * ((b₂ : ℤ) * (b₂ : ℤ)) +
            2 * (a₂ * (b₁ : ℤ) * (b₁ : ℤ) * (b₂ : ℤ)) := by
          push_cast; ring
        rw [hexp, Int.add_emod, Int.mul_emod (a₁ * (b₁ : ℤ)), hb₂_sq, mul_one, Int.emod_emod]
        have h2mod : (2 * (a₂ * (b₁ : ℤ) * (b₁ : ℤ) * (b₂ : ℤ))) % 4 = 2 := by omega
        rw [h2mod]
        omega
      simp only [colorOf, hmod_plus2] at h01
      split_ifs at h01 <;> omega
    · -- k ≥ m + 2: all 4 have the same color
      have hk2 : 2 ≤ k - m := by omega
      set d : ℕ := (k - m).toNat
      have hd_eq : k - m = (d : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      have hd2 : 2 ≤ d := by omega
      have hpow4 : (4 : ℤ) ∣ (2 : ℤ) ^ d := by
        have : (2 : ℤ) ^ d = 4 * (2 : ℤ) ^ (d - 2) := by
          have : d = 2 + (d - 2) := by omega
          conv_lhs => rw [this, pow_add]
          norm_num
        rw [this]
        exact dvd_mul_right 4 _
      have h4j : ∀ j : ℤ, ¬ (2 : ℤ) ∣ (a₁ * (b₂ : ℤ) + j * (2 : ℤ) ^ d * (a₂ * (b₁ : ℤ))) := by
        intro j hdvd
        have h2d : (2 : ℤ) ∣ (2 : ℤ) ^ d := dvd_pow_self 2 (by omega)
        rcases h2d with ⟨qpow, hqpow⟩
        rw [hqpow] at hdvd
        have hmod : (a₁ * (b₂ : ℤ) + j * (2 * qpow) * (a₂ * (b₁ : ℤ))) % 2 = 0 :=
          Int.emod_eq_zero_of_dvd hdvd
        rw [show a₁ * (b₂ : ℤ) + j * (2 * qpow) * (a₂ * (b₁ : ℤ)) =
            a₁ * (b₂ : ℤ) + 2 * (j * qpow * (a₂ * (b₁ : ℤ))) by ring] at hmod
        omega
      have hx3h_rep : x + 3 * h = (2 : ℚ) ^ m *
          (((a₁ * (b₂ : ℤ) + 3 * (2 : ℤ) ^ d * (a₂ * (b₁ : ℤ)) : ℤ) : ℚ) / (b₁ * b₂ : ℕ)) := by
        rw [hx_rep, hh_rep]
        have hpow_k : (2 : ℚ) ^ k = (2 : ℚ) ^ m * (2 : ℚ) ^ d := by
          rw [← zpow_natCast, ← hd_eq, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), add_sub_cancel]
        rw [hpow_k]
        push_cast
        field_simp [hb₁q, hb₂q]
      rw [hcx, cRat_eq_colorOf (h4j 3) hb₁₂ hb₁₂0 hx3h_rep]
      have hb₂_sq : ((b₂ : ℤ) * (b₂ : ℤ)) % 4 = 1 := by
        have : (b₂ : ℤ) % 4 = 1 ∨ (b₂ : ℤ) % 4 = 3 := by omega
        rcases this with h | h <;> simp [Int.mul_emod, h]
      have hmod_eq : ((a₁ * (b₂ : ℤ) + 3 * (2 : ℤ) ^ d * (a₂ * (b₁ : ℤ))) *
          ((b₁ * b₂ : ℕ) : ℤ)) % 4 = (a₁ * (b₁ : ℤ)) % 4 := by
        have hexp : (a₁ * (b₂ : ℤ) + 3 * (2 : ℤ) ^ d * (a₂ * (b₁ : ℤ))) * ((b₁ * b₂ : ℕ) : ℤ) =
            (a₁ * (b₁ : ℤ)) * ((b₂ : ℤ) * (b₂ : ℤ)) +
            (2 : ℤ) ^ d * (3 * a₂ * (b₁ : ℤ) * (b₁ : ℤ) * (b₂ : ℤ)) := by
          push_cast; ring
        rw [hexp, Int.add_emod]
        have hdiv4 : ((2 : ℤ) ^ d * (3 * a₂ * (b₁ : ℤ) * (b₁ : ℤ) * (b₂ : ℤ))) % 4 = 0 :=
          Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left hpow4 _)
        rw [hdiv4, add_zero, Int.emod_emod, Int.mul_emod, hb₂_sq, mul_one, Int.emod_emod]
      simp only [colorOf, hmod_eq]
  · -- m = k: cRat x ≠ cRat (x + 2 * h)
    have hnum_odd : ¬ (2 : ℤ) ∣ (a₁ * (b₂ : ℤ) + 2 * (a₂ * (b₁ : ℤ))) := by
      intro hdvd
      have hmod : (a₁ * (b₂ : ℤ) + 2 * (a₂ * (b₁ : ℤ))) % 2 = 0 := Int.emod_eq_zero_of_dvd hdvd
      omega
    have hx2h_rep : x + 2 * h = (2 : ℚ) ^ m *
        (((a₁ * (b₂ : ℤ) + 2 * (a₂ * (b₁ : ℤ)) : ℤ) : ℚ) / (b₁ * b₂ : ℕ)) := by
      rw [hx_rep, hh_rep]
      push_cast
      field_simp [hb₁q, hb₂q]
    have hcx2h : cRat (x + 2 * h) = colorOf m (a₁ * (b₂ : ℤ) + 2 * (a₂ * (b₁ : ℤ))) (b₁ * b₂) :=
      cRat_eq_colorOf hnum_odd hb₁₂ hb₁₂0 hx2h_rep
    rw [hcx, hcx2h] at h02
    exfalso
    have hb₂_sq : ((b₂ : ℤ) * (b₂ : ℤ)) % 4 = 1 := by
      have : (b₂ : ℤ) % 4 = 1 ∨ (b₂ : ℤ) % 4 = 3 := by omega
      rcases this with h | h <;> simp [Int.mul_emod, h]
    have ha₂b₁b₂ : (a₂ * (b₁ : ℤ) * (b₁ : ℤ) * (b₂ : ℤ)) % 2 = 1 := by
      have : a₂ % 2 = 1 := by omega
      have : (b₁ : ℤ) % 2 = 1 := by omega
      have : (b₂ : ℤ) % 2 = 1 := by omega
      simp [Int.mul_emod, *]
    have ha₁b₁_odd : (a₁ * (b₁ : ℤ)) % 2 = 1 := by
      have ha₁' : a₁ % 2 = 1 := by omega
      have hb₁' : (b₁ : ℤ) % 2 = 1 := by omega
      simp [Int.mul_emod, ha₁', hb₁']
    have hmod_plus2 : ((a₁ * (b₂ : ℤ) + 2 * (a₂ * (b₁ : ℤ))) * ((b₁ * b₂ : ℕ) : ℤ)) % 4 =
        ((a₁ * (b₁ : ℤ)) + 2) % 4 := by
      have hexp : (a₁ * (b₂ : ℤ) + 2 * (a₂ * (b₁ : ℤ))) * ((b₁ * b₂ : ℕ) : ℤ) =
          (a₁ * (b₁ : ℤ)) * ((b₂ : ℤ) * (b₂ : ℤ)) +
          2 * (a₂ * (b₁ : ℤ) * (b₁ : ℤ) * (b₂ : ℤ)) := by
        push_cast; ring
      rw [hexp, Int.add_emod, Int.mul_emod (a₁ * (b₁ : ℤ)), hb₂_sq, mul_one, Int.emod_emod]
      have h2mod : (2 * (a₂ * (b₁ : ℤ) * (b₁ : ℤ) * (b₂ : ℤ))) % 4 = 2 := by omega
      rw [h2mod]
      omega
    simp only [colorOf, hmod_plus2] at h02
    split_ifs at h02 <;> omega
  · -- k < m
    set d : ℕ := (m - k).toNat
    have hd_eq : m - k = (d : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have hd1 : 1 ≤ d := by omega
    have h2d : (2 : ℤ) ∣ (2 : ℤ) ^ d := dvd_pow_self 2 (by omega)
    have ha₂b₁_odd : (a₂ * (b₁ : ℤ)) % 2 = 1 := by
      have ha₂' : a₂ % 2 = 1 := by omega
      have hb₁' : (b₁ : ℤ) % 2 = 1 := by omega
      simp [Int.mul_emod, ha₂', hb₁']
    have hxh_num_odd : ¬ (2 : ℤ) ∣ ((2 : ℤ) ^ d * (a₁ * (b₂ : ℤ)) + a₂ * (b₁ : ℤ)) := by
      rcases h2d with ⟨qpow, hqpow⟩
      rw [hqpow]
      intro hdvd
      have hmod : (2 * qpow * (a₁ * (b₂ : ℤ)) + a₂ * (b₁ : ℤ)) % 2 = 0 :=
        Int.emod_eq_zero_of_dvd hdvd
      rw [Int.add_emod, mul_assoc 2 qpow, Int.mul_emod_right, zero_add, Int.emod_emod] at hmod
      omega
    have hxh_rep : x + h = (2 : ℚ) ^ k *
        ((((2 : ℤ) ^ d * (a₁ * (b₂ : ℤ)) + a₂ * (b₁ : ℤ) : ℤ) : ℚ) / (b₁ * b₂ : ℕ)) := by
      rw [hx_rep, hh_rep]
      have hpow_m : (2 : ℚ) ^ m = (2 : ℚ) ^ k * (2 : ℚ) ^ d := by
        rw [← zpow_natCast, ← hd_eq, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), add_sub_cancel]
      rw [hpow_m]
      push_cast
      field_simp [hb₁q, hb₂q]
    have hcxh : cRat (x + h) =
        colorOf k ((2 : ℤ) ^ d * (a₁ * (b₂ : ℤ)) + a₂ * (b₁ : ℤ)) (b₁ * b₂) :=
      cRat_eq_colorOf hxh_num_odd hb₁₂ hb₁₂0 hxh_rep
    by_cases hd_one : d = 1
    · -- m = k + 1: cRat x ≠ cRat (x + h) since m % 2 ≠ k % 2
      have hm_eq : m = k + 1 := by omega
      rw [hcx, hcxh, hm_eq] at h01
      exfalso
      simp only [colorOf] at h01
      split_ifs at h01 with h1 h2 h3 h4 h5 <;> omega
    · -- d ≥ 2: cRat (x + h) ≠ cRat (x + 2 * h) since k % 2 ≠ (k + 1) % 2
      have hd2 : 2 ≤ d := by omega
      have h2d1 : (2 : ℤ) ∣ (2 : ℤ) ^ (d - 1) := dvd_pow_self 2 (by omega)
      have hx2h_num_odd : ¬ (2 : ℤ) ∣ ((2 : ℤ) ^ (d - 1) * (a₁ * (b₂ : ℤ)) + a₂ * (b₁ : ℤ)) := by
        rcases h2d1 with ⟨qpow, hqpow⟩
        rw [hqpow]
        intro hdvd
        have hmod : (2 * qpow * (a₁ * (b₂ : ℤ)) + a₂ * (b₁ : ℤ)) % 2 = 0 :=
          Int.emod_eq_zero_of_dvd hdvd
        rw [Int.add_emod, mul_assoc 2 qpow, Int.mul_emod_right, zero_add, Int.emod_emod] at hmod
        omega
      have hx2h_rep : x + 2 * h = (2 : ℚ) ^ (k + 1) *
          ((((2 : ℤ) ^ (d - 1) * (a₁ * (b₂ : ℤ)) + a₂ * (b₁ : ℤ) : ℤ) : ℚ) / (b₁ * b₂ : ℕ)) := by
        rw [hx_rep, hh_rep]
        have hpow_m : (2 : ℚ) ^ m = (2 : ℚ) ^ (k + 1) * (2 : ℚ) ^ (d - 1) := by
          have : m = (k + 1) + ((d - 1 : ℕ) : ℤ) := by omega
          conv_lhs => rw [this, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
        have hpow_k1 : (2 : ℚ) ^ (k + 1) = (2 : ℚ) ^ k * 2 := by
          rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
        rw [hpow_m, hpow_k1]
        push_cast
        field_simp [hb₁q, hb₂q]
      have hcx2h : cRat (x + 2 * h) =
          colorOf (k + 1) ((2 : ℤ) ^ (d - 1) * (a₁ * (b₂ : ℤ)) + a₂ * (b₁ : ℤ)) (b₁ * b₂) :=
        cRat_eq_colorOf hx2h_num_odd hb₁₂ hb₁₂0 hx2h_rep
      have h12 : cRat (x + h) = cRat (x + 2 * h) := h01.symm.trans h02
      rw [hcxh, hcx2h] at h12
      exfalso
      simp only [colorOf] at h12
      split_ifs at h12 with h1 h2 h3 h4 h5 <;> omega

lemma q_proj_exists : ∃ π : ℝ →ₗ[ℚ] ℚ, π 1 = 1 := by
  let p : Submodule ℚ ℝ := Submodule.span ℚ {(1 : ℝ)}
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
  let e : ℚ ≃ₗ[ℚ] p := LinearEquiv.toSpanNonzeroSingleton ℚ ℝ 1 one_ne_zero
  let π : ℝ →ₗ[ℚ] ℚ := e.symm.toLinearMap.comp (Submodule.projectionOnto p q hq)
  refine ⟨π, ?_⟩
  change e.symm (Submodule.projectionOnto p q hq 1) = 1
  have h1 : (1 : ℝ) ∈ p := Submodule.subset_span (Set.mem_singleton 1)
  have hproj : Submodule.projectionOnto p q hq 1 = ⟨1, h1⟩ :=
    Submodule.projectionOnto_apply_left hq ⟨1, h1⟩
  rw [hproj]
  exact e.symm_apply_eq.mpr (Subtype.ext (one_smul ℚ (1 : ℝ)).symm)

lemma isometry_midpoint_vec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v w : E} (huv : dist u v = 1) (hvw : dist v w = 1) (huw : dist u w = 2) :
    w - v = v - u := by
  have h1 : ‖w - v‖ = 1 := by rw [← dist_eq_norm, dist_comm, hvw]
  have h2 : ‖v - u‖ = 1 := by rw [← dist_eq_norm, dist_comm, huv]
  have h3 : ‖(w - v) + (v - u)‖ = 2 := by
    have : (w - v) + (v - u) = w - u := by abel
    rw [this, ← dist_eq_norm, dist_comm, huw]
  have hpara := parallelogram_law_with_norm ℝ (w - v) (v - u)
  rw [h1, h2, h3] at hpara
  have hsub : ‖(w - v) - (v - u)‖ ^ 2 = 0 := by linarith
  have hsub0 : ‖(w - v) - (v - u)‖ = 0 := sq_eq_zero_iff.mp hsub
  exact sub_eq_zero.mp (norm_eq_zero.mp hsub0)

end OMA.P_mo_300604

theorem OMA.solution : type_of% @OMA.S_mo_300604.main := by
  intro d hd hall
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  have he₀_apply : e₀ i₀ = 1 := by
    simp [e₀]
  obtain ⟨π, hπ⟩ := OMA.P_mo_300604.q_proj_exists
  let c : EuclideanSpace ℝ (Fin d) → Fin 5 := fun x => OMA.P_mo_300604.cRat (π (x i₀))
  have hc_nonconst : ∃ x y, c x ≠ c y := by
    refine ⟨0, e₀, ?_⟩
    simp only [c, PiLp.zero_apply, map_zero, he₀_apply, hπ,
      OMA.P_mo_300604.cRat_zero, OMA.P_mo_300604.cRat_one]
    decide
  let s₁ : EuclideanSpace ℝ (Fin d) := e₀
  let s₂ : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • e₀
  let s₀ : EuclideanSpace ℝ (Fin d) := (3 : ℝ) • e₀
  let S : Finset (EuclideanSpace ℝ (Fin d)) := {0, s₁, s₂}
  have hs₀_not : s₀ ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
    have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | x i₀ ≤ 2} := by
      intro x hx y hy a b ha hb hab
      change (a • x + b • y) i₀ ≤ 2
      change x i₀ ≤ 2 at hx
      change y i₀ ≤ 2 at hy
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
    have hsub : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {x | x i₀ ≤ 2} := by
      intro x hx
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · simp [PiLp.zero_apply]
      · simp [s₁, he₀_apply]
      · simp [s₂, PiLp.smul_apply, smul_eq_mul, he₀_apply]
    have hull_sub := convexHull_min hsub hconv
    intro hs₀
    have hs₀' : s₀ i₀ ≤ 2 := hull_sub hs₀
    simp only [s₀, PiLp.smul_apply, smul_eq_mul, he₀_apply] at hs₀'
    linarith
  obtain ⟨f, hf_type, hf_mono, hf_diff⟩ := hall 5 c hc_nonconst S s₀ hs₀_not
  have h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S := by simp [S]
  have h1S : s₁ ∈ S := by simp [S]
  have h2S : s₂ ∈ S := by simp [S]
  have h01 : c (f 0) = c (f s₁) := hf_mono 0 h0S s₁ h1S
  have h02 : c (f 0) = c (f s₂) := hf_mono 0 h0S s₂ h2S
  have h03 : c (f s₀) ≠ c (f 0) := hf_diff 0 h0S
  have hline : ∃ x h : ℚ,
      π ((f 0) i₀) = x ∧
      π ((f s₁) i₀) = x + h ∧
      π ((f s₂) i₀) = x + 2 * h ∧
      π ((f s₀) i₀) = x + 3 * h := by
    rcases hf_type with ⟨a, _, b, hfb⟩ | hf_iso
    · refine ⟨π (b i₀), π a, ?_, ?_, ?_, ?_⟩
      · simp [hfb 0]
      · simp [hfb s₁, s₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀_apply, add_comm]
      · simp only [hfb s₂, s₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀_apply,
          mul_one, map_add]
        rw [show a * 2 = (2 : ℕ) • a by rw [nsmul_eq_mul]; norm_num; ring, map_nsmul]
        norm_num
        ring
      · simp only [hfb s₀, s₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he₀_apply,
          mul_one, map_add]
        rw [show a * 3 = (3 : ℕ) • a by rw [nsmul_eq_mul]; norm_num; ring, map_nsmul]
        norm_num
        ring
    · have hd01 : dist (0 : EuclideanSpace ℝ (Fin d)) s₁ = 1 := by
        rw [dist_zero_left]
        exact he₀_norm
      have hd12 : dist s₁ s₂ = 1 := by
        rw [dist_eq_norm]
        have : s₁ - s₂ = -e₀ := by
          ext i
          simp [s₁, s₂, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [this, norm_neg]
        exact he₀_norm
      have hd02 : dist (0 : EuclideanSpace ℝ (Fin d)) s₂ = 2 := by
        rw [dist_zero_left]
        simp [s₂, norm_smul, he₀_norm]
      have hd23 : dist s₂ s₀ = 1 := by
        rw [dist_eq_norm]
        have : s₂ - s₀ = -e₀ := by
          ext i
          simp [s₂, s₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [this, norm_neg]
        exact he₀_norm
      have hd13 : dist s₁ s₀ = 2 := by
        rw [dist_eq_norm]
        have : s₁ - s₀ = -(2 : ℝ) • e₀ := by
          ext i
          simp [s₁, s₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num), he₀_norm]
        norm_num
      have hm1 := OMA.P_mo_300604.isometry_midpoint_vec
        ((hf_iso.dist_eq 0 s₁).trans hd01)
        ((hf_iso.dist_eq s₁ s₂).trans hd12)
        ((hf_iso.dist_eq 0 s₂).trans hd02)
      have hm2 := OMA.P_mo_300604.isometry_midpoint_vec
        ((hf_iso.dist_eq s₁ s₂).trans hd12)
        ((hf_iso.dist_eq s₂ s₀).trans hd23)
        ((hf_iso.dist_eq s₁ s₀).trans hd13)
      have hf2 : (f s₂) i₀ = 2 • (f s₁) i₀ - (f 0) i₀ := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i₀) hm1
        simp only [PiLp.sub_apply] at h
        rw [nsmul_eq_mul]
        norm_num
        linarith
      have hf3 : (f s₀) i₀ = 3 • (f s₁) i₀ - 2 • (f 0) i₀ := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i₀) hm2
        simp only [PiLp.sub_apply] at h
        rw [hf2, nsmul_eq_mul] at h
        rw [nsmul_eq_mul, nsmul_eq_mul]
        norm_num at h ⊢
        linarith
      refine ⟨π ((f 0) i₀), π ((f s₁) i₀) - π ((f 0) i₀), rfl, by ring, ?_, ?_⟩
      · rw [hf2, map_sub, map_nsmul]
        norm_num
        ring
      · rw [hf3, map_sub, map_nsmul, map_nsmul]
        norm_num
        ring
  obtain ⟨x, h, hx0, hx1, hx2, hx3⟩ := hline
  simp only [c, hx0, hx1, hx2, hx3] at h01 h02 h03
  by_cases hh : h = 0
  · exact h03 (by simp [hh])
  · exact h03 (OMA.P_mo_300604.cRat_three_ap hh h01 h02)
