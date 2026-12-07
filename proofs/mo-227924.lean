import OMAStatements.S_mo_227924

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227924.main) := by
  rintro ⟨C, hC⟩
  let N : ℕ := max 2 (Nat.ceil (max C 0) + 2)
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N ^ 2)
  have h2N : 2 ≤ N := le_max_left _ _
  have hp4 : 4 ≤ p := by
    calc
      4 = 2 ^ 2 := rfl
      _ ≤ N ^ 2 := Nat.pow_le_pow_left h2N 2
      _ ≤ p := hpN
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hcard : (Finset.univ : Finset (ZMod p)ˣ).card = p - 1 := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hsymm : ∃ K : ZMod p, ∀ u ∈ (Finset.univ : Finset (ZMod p)ˣ),
      IsUnit (K - (u : ZMod p)) → ∃ q ∈ (Finset.univ : Finset (ZMod p)ˣ), (q : ZMod p) = K - u :=
    ⟨0, fun u _ hu => ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩⟩
  have hsqrt_le : Real.sqrt (p : ℝ) ≤ ((Finset.univ : Finset (ZMod p)ˣ).card : ℝ) := by
    rw [hcard]
    have hnat : p ≤ (p - 1) ^ 2 := by
      rcases p with _ | _ | _ | _ | k
      · simp at hp4
      · simp at hp4
      · simp at hp4
      · simp at hp4
      · simp only [Nat.add_sub_cancel]
        nlinarith
    have hreal : (p : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
    exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hreal⟩
  have h_bound := hC p (by omega) 0 0 Finset.univ hsymm hsqrt_le
  have he0 : OMA.S_mo_227924.e p 0 = 1 := by
    simp [OMA.S_mo_227924.e]
  have hKl : OMA.S_mo_227924.Kl p 0 0 Finset.univ = ((p - 1 : ℕ) : ℂ) := by
    simp [OMA.S_mo_227924.Kl, he0, hcard]
  have hnorm : ‖OMA.S_mo_227924.Kl p 0 0 Finset.univ‖ = ((p - 1 : ℕ) : ℝ) := by
    simp [hKl]
  rw [hnorm] at h_bound
  have hs_sq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hN_le_s : (N : ℝ) ≤ Real.sqrt (p : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hpN
  have hC_le : C + 2 ≤ (N : ℝ) := by
    have h1 : C ≤ (Nat.ceil (max C 0) : ℝ) := le_trans (le_max_left C 0) (Nat.le_ceil _)
    have h2 : Nat.ceil (max C 0) + 2 ≤ N := le_max_right _ _
    have h3 : (Nat.ceil (max C 0) : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast h2
    linarith
  have h2_le_N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2N
  have hp_sub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hp_sub] at h_bound
  nlinarith [Real.sqrt_nonneg (p : ℝ)]
