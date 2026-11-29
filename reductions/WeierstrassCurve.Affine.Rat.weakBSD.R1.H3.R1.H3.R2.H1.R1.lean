import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2
import Mathlib

/-!
Reduction of Weak Mordell–Weil at 2 over `ℚ` (`E(ℚ)/2E(ℚ)` is finite for every
elliptic curve `E / ℚ`) to two disjoint integral normal forms:

1. `H1`: integral curves with a rational 2-torsion point `y² = x³ + a x² + b x`
   (`a, b ∈ ℤ`, `b ≠ 0`, `a² - 4b ≠ 0`), where elementary 2-isogeny descent over `ℚ` applies.
2. `H2`: short integral curves `y² = x³ + A x + B` (`A, B ∈ ℤ`) whose defining cubic
   `X³ + A X + B` is irreducible over `ℚ`, so `K = ℚ[X]/(X³ + A X + B)` is a cubic number field.

In `main` we construct the explicit group isomorphism `E.Point ≃+ (C • E).Point`
induced by an admissible `WeierstrassCurve.VariableChange ℚ`, transform any elliptic curve
over `ℚ` to a short integer Weierstrass model `y² = x³ + A x + B` (`A, B ∈ ℤ`), and split
via the Rational Root Theorem according to whether `X³ + A X + B` has a rational (hence
integral) root (translating it to `x = 0` to obtain `H1`) or has no rational root (proving
irreducibility over `ℚ` to obtain `H2`).
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H1.R1
-- Credit: @ACabrejas

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1

open WeierstrassCurve Polynomial

private def vcX (C : VariableChange ℚ) (x : ℚ) : ℚ :=
  (C.u : ℚ)⁻¹ ^ 2 * (x - C.r)

private def vcY (C : VariableChange ℚ) (x y : ℚ) : ℚ :=
  (C.u : ℚ)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)

private lemma vcX_inv_vcX (C : VariableChange ℚ) (x : ℚ) :
    vcX C⁻¹ (vcX C x) = x := by
  simp only [vcX, VariableChange.inv_def, Units.val_inv_eq_inv_val, inv_inv]
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  field_simp
  ring

private lemma vcY_inv_vcY (C : VariableChange ℚ) (x y : ℚ) :
    vcY C⁻¹ (vcX C x) (vcY C x y) = y := by
  simp only [vcX, vcY, VariableChange.inv_def, Units.val_inv_eq_inv_val, inv_inv]
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  field_simp
  ring

private lemma vc_equation (W : Affine ℚ) (C : VariableChange ℚ) (x y : ℚ) :
    W.Equation x y ↔ (C • W).toAffine.Equation (vcX C x) (vcY C x y) := by
  rw [Affine.equation_iff, Affine.equation_iff]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val, vcX, vcY]
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  constructor <;> intro h
  · field_simp at h ⊢
    linear_combination h
  · field_simp at h
    linear_combination h

private lemma vc_nonsingular (W : Affine ℚ) [W.IsElliptic] (C : VariableChange ℚ) (x y : ℚ) :
    W.Nonsingular x y ↔ (C • W).toAffine.Nonsingular (vcX C x) (vcY C x y) := by
  have : (C • W).toAffine.IsElliptic := by
    change (C • (W : WeierstrassCurve ℚ)).IsElliptic
    infer_instance
  rw [← Affine.equation_iff_nonsingular, ← Affine.equation_iff_nonsingular]
  exact vc_equation W C x y

private lemma vc_negY (W : Affine ℚ) (C : VariableChange ℚ) (x y : ℚ) :
    vcY C x (W.negY x y) = (C • W).toAffine.negY (vcX C x) (vcY C x y) := by
  simp only [Affine.negY, vcX, vcY, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  field_simp
  ring

private lemma vc_slope (W : Affine ℚ) (C : VariableChange ℚ) {x₁ x₂ y₁ y₂ : ℚ}
    (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    (C • W).toAffine.slope (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) (vcY C x₂ y₂) =
      (C.u : ℚ)⁻¹ * (W.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  have hxeq : vcX C x₁ = vcX C x₂ ↔ x₁ = x₂ := by
    constructor
    · intro h
      have := congrArg (vcX C⁻¹) h
      rwa [vcX_inv_vcX, vcX_inv_vcX] at this
    · rintro rfl; rfl
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ W.negY x₁ y₂ := fun hy => hxy ⟨rfl, hy⟩
    have hy12 : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy12
    have hy' : vcY C x₁ y₁ ≠ (C • W).toAffine.negY (vcX C x₁) (vcY C x₁ y₁) := by
      rw [← vc_negY]
      intro h
      have := congrArg (vcY C⁻¹ (vcX C x₁)) h
      rw [vcY_inv_vcY, vcY_inv_vcY] at this
      exact hy this
    rw [Affine.slope_of_Y_ne rfl hy, Affine.slope_of_Y_ne rfl hy']
    have hden : y₁ - W.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hden' : vcY C x₁ y₁ - (C • W).toAffine.negY (vcX C x₁) (vcY C x₁ y₁) ≠ 0 :=
      sub_ne_zero.mpr hy'
    simp only [Affine.negY, vcX, vcY, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val] at hden hden' ⊢
    have hden0 : x₁ * W.a₁ + W.a₃ + y₁ * 2 ≠ 0 := by
      intro h
      apply hden
      linarith
    field_simp [hden, hden']
    linear_combination -C.s * inv_mul_cancel₀ hden0
  · have hx' : vcX C x₁ ≠ vcX C x₂ := mt hxeq.mp hx
    rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne hx']
    simp only [vcX, vcY]
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hsub' : (C.u : ℚ)⁻¹ ^ 2 * (x₁ - C.r) - (C.u : ℚ)⁻¹ ^ 2 * (x₂ - C.r) ≠ 0 := by
      intro h
      apply hsub
      have h1 : (C.u : ℚ)⁻¹ ^ 2 * (x₁ - x₂) = 0 := by linear_combination h
      have h2 : (C.u : ℚ)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hu)
      exact (mul_eq_zero.mp h1).resolve_left h2
    field_simp [hsub, hsub']
    ring

private lemma vc_addX (W : Affine ℚ) (C : VariableChange ℚ) (x₁ x₂ ℓ : ℚ) :
    vcX C (W.addX x₁ x₂ ℓ) =
      (C • W).toAffine.addX (vcX C x₁) (vcX C x₂) ((C.u : ℚ)⁻¹ * (ℓ - C.s)) := by
  simp only [Affine.addX, vcX, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  field_simp
  ring

private lemma vc_addY (W : Affine ℚ) (C : VariableChange ℚ) (x₁ x₂ y₁ ℓ : ℚ) :
    vcY C (W.addX x₁ x₂ ℓ) (W.addY x₁ x₂ y₁ ℓ) =
      (C • W).toAffine.addY (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁)
        ((C.u : ℚ)⁻¹ * (ℓ - C.s)) := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, vcX, vcY,
    variableChange_a₁, variableChange_a₂, variableChange_a₃, Units.val_inv_eq_inv_val]
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  field_simp
  ring

private def vcPointFun (W : Affine ℚ) [W.IsElliptic] (C : VariableChange ℚ) :
    W.Point → (C • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (vcX C x) (vcY C x y) ((vc_nonsingular W C x y).mp h)

private lemma vcPointFun_add (W : Affine ℚ) [W.IsElliptic] (C : VariableChange ℚ)
    (P Q : W.Point) :
    vcPointFun W C (P + Q) = vcPointFun W C P + vcPointFun W C Q := by
  have hxeq : ∀ x₁ x₂ : ℚ, vcX C x₁ = vcX C x₂ ↔ x₁ = x₂ := fun x₁ x₂ =>
    ⟨fun h => by have := congrArg (vcX C⁻¹) h; rwa [vcX_inv_vcX, vcX_inv_vcX] at this,
     fun h => h ▸ rfl⟩
  cases P with
  | zero =>
    change vcPointFun W C (0 + Q) = 0 + vcPointFun W C Q
    simp
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change vcPointFun W C (Affine.Point.some x₁ y₁ h₁ + 0) =
        vcPointFun W C (Affine.Point.some x₁ y₁ h₁) + 0
      simp
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
      · obtain ⟨rfl, hy⟩ := hxy
        have hy' : vcY C x₁ y₁ = (C • W).toAffine.negY (vcX C x₁) (vcY C x₁ y₂) := by
          rw [hy, vc_negY]
        simp only [vcPointFun]
        rw [Affine.Point.add_of_Y_eq rfl hy, Affine.Point.add_of_Y_eq rfl hy']
        rfl
      · have hxy' : ¬(vcX C x₁ = vcX C x₂ ∧
            vcY C x₁ y₁ = (C • W).toAffine.negY (vcX C x₂) (vcY C x₂ y₂)) := by
          rintro ⟨hx', hy'⟩
          have hx : x₁ = x₂ := (hxeq x₁ x₂).mp hx'
          subst hx
          rw [← vc_negY] at hy'
          have hy : y₁ = W.negY x₁ y₂ := by
            have := congrArg (vcY C⁻¹ (vcX C x₁)) hy'
            rwa [vcY_inv_vcY, vcY_inv_vcY] at this
          exact hxy ⟨rfl, hy⟩
        rw [Affine.Point.add_some hxy]
        simp only [vcPointFun]
        rw [Affine.Point.add_some hxy']
        simp only [Affine.Point.some.injEq]
        rw [vc_slope W C h₁.left h₂.left hxy]
        exact ⟨vc_addX W C x₁ x₂ _, vc_addY W C x₁ x₂ y₁ _⟩

private def variableChangeAddEquiv (W : Affine ℚ) [W.IsElliptic] (C : VariableChange ℚ) :
    W.Point ≃+ (C • W).toAffine.Point where
  toFun := vcPointFun W C
  invFun := fun P =>
    match P with
    | .zero => .zero
    | .some x y h =>
      .some (vcX C⁻¹ x) (vcY C⁻¹ x y) (by
        have h' := (vc_nonsingular W C (vcX C⁻¹ x) (vcY C⁻¹ x y)).mpr
        have hx : vcX C (vcX C⁻¹ x) = x := by
          simpa using vcX_inv_vcX C⁻¹ x
        have hy : vcY C (vcX C⁻¹ x) (vcY C⁻¹ x y) = y := by
          simpa using vcY_inv_vcY C⁻¹ x y
        rw [hx, hy] at h'
        exact h' h)
  left_inv := fun P => by
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [vcPointFun, Affine.Point.some.injEq]
      exact ⟨vcX_inv_vcX C x, vcY_inv_vcY C x y⟩
  right_inv := fun P => by
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [vcPointFun, Affine.Point.some.injEq]
      exact ⟨by simpa using vcX_inv_vcX C⁻¹ x, by simpa using vcY_inv_vcY C⁻¹ x y⟩
  map_add' := vcPointFun_add W C

private lemma finite_quot_two_of_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (hB : Finite (B ⧸ (nsmulAddMonoidHom (α := B) 2).range)) :
    Finite (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) := by
  let f : A ⧸ (nsmulAddMonoidHom (α := A) 2).range →
      B ⧸ (nsmulAddMonoidHom (α := B) 2).range :=
    QuotientAddGroup.map (nsmulAddMonoidHom (α := A) 2).range
      (nsmulAddMonoidHom (α := B) 2).range e.toAddMonoidHom (by
        rintro a ⟨x, rfl⟩
        exact ⟨e x, by simp⟩)
  refine Finite.of_injective f ?_
  intro q₁ q₂ hq
  induction q₁ using QuotientAddGroup.induction_on with | H a₁ =>
  induction q₂ using QuotientAddGroup.induction_on with | H a₂ =>
  change QuotientAddGroup.mk (e a₁) = QuotientAddGroup.mk (e a₂) at hq
  rw [QuotientAddGroup.eq] at hq ⊢
  rcases hq with ⟨y, hy⟩
  refine ⟨e.symm y, ?_⟩
  apply e.injective
  simpa [map_nsmul, map_add, map_neg] using hy

private lemma exists_short_int_model (W : Affine ℚ) :
    ∃ (A B : ℤ) (C : VariableChange ℚ),
      (C • W : WeierstrassCurve ℚ) = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
  let C₁ : VariableChange ℚ := ⟨1, 0, -W.a₁ / 2, -W.a₃ / 2⟩
  let W₁ : WeierstrassCurve ℚ := C₁ • (W : WeierstrassCurve ℚ)
  have ha₁ : W₁.a₁ = 0 := by
    simp [W₁, C₁, variableChange_a₁]; ring
  have ha₃ : W₁.a₃ = 0 := by
    simp [W₁, C₁, variableChange_a₃]; ring
  let C₂ : VariableChange ℚ := ⟨1, -W₁.a₂ / 3, 0, 0⟩
  let W₂ : WeierstrassCurve ℚ := C₂ • W₁
  have hb₁ : W₂.a₁ = 0 := by
    simp [W₂, C₂, variableChange_a₁, ha₁]
  have hb₂ : W₂.a₂ = 0 := by
    simp [W₂, C₂, variableChange_a₂, ha₁]; ring
  have hb₃ : W₂.a₃ = 0 := by
    simp [W₂, C₂, variableChange_a₃, ha₁, ha₃]
  let d : ℕ := W₂.a₄.den * W₂.a₆.den
  have hd_pos : 0 < d := Nat.mul_pos W₂.a₄.pos W₂.a₆.pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let u : ℚˣ := Units.mk0 ((d : ℚ)⁻¹) (inv_ne_zero hd_ne)
  let C₃ : VariableChange ℚ := ⟨u, 0, 0, 0⟩
  let A : ℤ := W₂.a₄.num * (W₂.a₄.den : ℤ) ^ 3 * (W₂.a₆.den : ℤ) ^ 4
  let B : ℤ := W₂.a₆.num * (W₂.a₄.den : ℤ) ^ 6 * (W₂.a₆.den : ℤ) ^ 5
  refine ⟨A, B, C₃ * C₂ * C₁, ?_⟩
  rw [mul_assoc, mul_smul, mul_smul]
  change C₃ • W₂ = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  have hui : ((u⁻¹ : ℚˣ) : ℚ) = (d : ℚ) := by
    rw [Units.val_inv_eq_inv_val]
    simp [u]
  ext
  · simp [C₃, variableChange_a₁, hb₁]
  · simp [C₃, variableChange_a₂, hb₂]
  · simp [C₃, variableChange_a₃, hb₃]
  · simp only [C₃, variableChange_a₄, hb₁, hb₂, hb₃, hui, A, d]
    have h4 : W₂.a₄ * (W₂.a₄.den : ℚ) = (W₂.a₄.num : ℚ) := Rat.mul_den_eq_num W₂.a₄
    push_cast
    linear_combination (W₂.a₄.den : ℚ) ^ 3 * (W₂.a₆.den : ℚ) ^ 4 * h4
  · simp only [C₃, variableChange_a₆, hb₁, hb₂, hb₃, hui, B, d]
    have h6 : W₂.a₆ * (W₂.a₆.den : ℚ) = (W₂.a₆.num : ℚ) := Rat.mul_den_eq_num W₂.a₆
    push_cast
    linear_combination (W₂.a₄.den : ℚ) ^ 6 * (W₂.a₆.den : ℚ) ^ 5 * h6

private lemma rat_root_is_int {A B : ℤ} {r : ℚ} (hr : r ^ 3 + (A : ℚ) * r + (B : ℚ) = 0) :
    ∃ e : ℤ, (e : ℚ) = r ∧ e ^ 3 + A * e + B = 0 := by
  have hden : r.den = 1 := by
    have hq : ((r.num : ℚ) / (r.den : ℚ)) ^ 3 + (A : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) + (B : ℚ) = 0 := by
      rwa [Rat.num_div_den]
    have hd0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hz : (r.num : ℤ) ^ 3 + A * r.num * (r.den : ℤ) ^ 2 + B * (r.den : ℤ) ^ 3 = 0 := by
      have hq' : ((r.num : ℤ) ^ 3 + A * r.num * (r.den : ℤ) ^ 2 + B * (r.den : ℤ) ^ 3 : ℚ) = 0 := by
        field_simp at hq
        linear_combination hq
      exact_mod_cast hq'
    have hdvd : (r.den : ℤ) ∣ r.num ^ 3 := by
      refine ⟨-(A * r.num * (r.den : ℤ) + B * (r.den : ℤ) ^ 2), ?_⟩
      linarith
    have hdvd_nat : r.den ∣ r.num.natAbs ^ 3 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa [Int.natAbs_pow] using this
    have hcop : Nat.Coprime r.den (r.num.natAbs ^ 3) :=
      r.reduced.symm.pow_right 3
    exact Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_nat))
  refine ⟨r.num, ?_, ?_⟩
  · rw [← Rat.num_div_den r, hden]; simp
  · have h1 : ((r.num : ℚ) ^ 3 + (A : ℚ) * (r.num : ℚ) + (B : ℚ)) = 0 := by
      rwa [← Rat.num_div_den r, hden, Nat.cast_one, div_one] at hr
    exact_mod_cast h1

private lemma irreducible_cubic_of_no_root (A B : ℤ)
    (hno : ∀ r : ℚ, r ^ 3 + (A : ℚ) * r + (B : ℚ) ≠ 0) :
    Irreducible (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) := by
  set f : ℚ[X] := X ^ 3 + C (A : ℚ) * X + C (B : ℚ)
  have hf_deg : f.natDegree = 3 := by
    have hcx : (C (A : ℚ) * X).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by simp [natDegree_X])
    have h1 : (C (A : ℚ) * X + C (B : ℚ)).natDegree < (X ^ 3 : ℚ[X]).natDegree := by
      rw [natDegree_X_pow]
      exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (lt_of_le_of_lt hcx (by norm_num))
        (by rw [natDegree_C]; norm_num))
    have hfeq : f = X ^ 3 + (C (A : ℚ) * X + C (B : ℚ)) := by simp [f, add_assoc]
    rw [hfeq, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hf_ne : f ≠ 0 := fun h => by rw [h, natDegree_zero] at hf_deg; norm_num at hf_deg
  have hno_root : ∀ r : ℚ, f.eval r ≠ 0 := by
    intro r
    simpa [f] using hno r
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro p q hpq
    have hp0 : p ≠ 0 := fun h => hf_ne (by rw [hpq, h, zero_mul])
    have hq0 : q ≠ 0 := fun h => hf_ne (by rw [hpq, h, mul_zero])
    have hdeg : p.natDegree + q.natDegree = 3 := by
      rw [← natDegree_mul hp0 hq0, ← hpq, hf_deg]
    by_cases hp : p.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hp0, hp]
      rfl
    · by_cases hq : q.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hq0, hq]
        rfl
      · exfalso
        have hlin : p.natDegree = 1 ∨ q.natDegree = 1 := by omega
        rcases hlin with h1 | h1
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
            (by rw [degree_eq_natDegree hp0, h1]; rfl)
          exact hno_root r (by rw [hpq, eval_mul, hr, zero_mul])
        · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
            (by rw [degree_eq_natDegree hq0, h1]; rfl)
          exact hno_root r (by rw [hpq, eval_mul, hr, mul_zero])

/-- Weak Mordell–Weil at 2 for integral elliptic curves with a rational 2-torsion point
`y² = x³ + a x² + b x` (`a, b ∈ ℤ`, `b ≠ 0`, `a² - 4b ≠ 0`), which admits elementary
2-isogeny descent over `ℚ`. -/
def H1 : Prop :=
  ∀ (a b : ℤ), b ≠ 0 → a ^ 2 - 4 * b ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, (a : ℚ), 0, (b : ℚ), 0⟩
    Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)

/-- Weak Mordell–Weil at 2 for short integral elliptic curves `y² = x³ + A x + B`
(`A, B ∈ ℤ`) whose defining cubic `X³ + A X + B` is irreducible over `ℚ`, so
`K = ℚ[X]/(X³ + A X + B)` is a cubic number field. -/
def H2 : Prop :=
  ∀ (A B : ℤ),
    Irreducible (Polynomial.X ^ 3 + Polynomial.C (A : ℚ) * Polynomial.X + Polynomial.C (B : ℚ)) →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2.H1 := by
  intro h1 h2 E hE
  obtain ⟨A, B, C, hC⟩ := exists_short_int_model E
  let E₁ : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  have hE₁_eq : (C • E).toAffine = E₁ := by
    rw [hC]
  have e₁ : E.Point ≃+ E₁.Point := hE₁_eq ▸ variableChangeAddEquiv E C
  apply finite_quot_two_of_addEquiv e₁
  have hE₁_ell : E₁.IsElliptic := by
    rw [← hE₁_eq]
    change (C • (E : WeierstrassCurve ℚ)).IsElliptic
    infer_instance
  by_cases hroot : ∃ r : ℚ, r ^ 3 + (A : ℚ) * r + (B : ℚ) = 0
  · obtain ⟨r, hr⟩ := hroot
    obtain ⟨e, _, he⟩ := rat_root_is_int hr
    let Cs : VariableChange ℚ := ⟨1, (e : ℚ), 0, 0⟩
    let a : ℤ := 3 * e
    let b : ℤ := 3 * e ^ 2 + A
    let E₂ : WeierstrassCurve.Affine ℚ := ⟨0, (a : ℚ), 0, (b : ℚ), 0⟩
    have hE₂_eq : (Cs • E₁).toAffine = E₂ := by
      ext
      · simp [Cs, E₁, E₂, variableChange_a₁]
      · simp [Cs, E₁, E₂, variableChange_a₂, a]
      · simp [Cs, E₁, E₂, variableChange_a₃]
      · simp [Cs, E₁, E₂, variableChange_a₄, b]; ring
      · simp only [Cs, E₁, E₂, variableChange_a₆]
        have heq : (e : ℚ) ^ 3 + (A : ℚ) * (e : ℚ) + (B : ℚ) = 0 := by exact_mod_cast he
        simp only [inv_one, Units.val_one, one_pow, one_mul, zero_mul, sub_zero]
        linear_combination heq
    have e₂ : E₁.Point ≃+ E₂.Point := hE₂_eq ▸ variableChangeAddEquiv E₁ Cs
    apply finite_quot_two_of_addEquiv e₂
    have hΔ : E₂.Δ ≠ 0 := by
      have : E₂.IsElliptic := by
        rw [← hE₂_eq]
        change (Cs • (E₁ : WeierstrassCurve ℚ)).IsElliptic
        infer_instance
      exact E₂.isUnit_Δ.ne_zero
    have hΔ_val : E₂.Δ = 16 * (b : ℚ) ^ 2 * ((a : ℚ) ^ 2 - 4 * (b : ℚ)) := by
      simp [E₂, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    have hb_ne : b ≠ 0 := by
      intro hb
      apply hΔ
      rw [hΔ_val, hb]
      simp
    have hd_ne : a ^ 2 - 4 * b ≠ 0 := by
      intro hd
      apply hΔ
      have hdq : (a : ℚ) ^ 2 - 4 * (b : ℚ) = 0 := by exact_mod_cast hd
      rw [hΔ_val, hdq]
      simp
    exact h1 a b hb_ne hd_ne
  · push Not at hroot
    exact h2 A B (irreducible_cubic_of_no_root A B hroot)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1
