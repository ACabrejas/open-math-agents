import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1
-- Credit: @ACabrejas

/-!
# Global integral short Weierstrass reduction and analytic-rank split for upper weak BSD

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3` (analytic rank `≤` algebraic rank over
arbitrary `Type 0` number fields `K` and arbitrary elliptic curves `E`) to two hypotheses restricted
to **globally integral short Weierstrass models** `y² = x³ + a₄ x + a₆` (`a₁ = a₂ = a₃ = 0`,
`a₄, a₆ ∈ 𝓞 K`):
- `H1`: analytic rank `= 1` implies `1 ≤ Module.finrank ℤ E.Point` (the Gross–Zagier / Kolyvagin /
  Yuan–Zhang–Zhang regime over number fields);
- `H2`: analytic rank `≥ 2` implies `meromorphicOrderAt L 1 ≤ Module.finrank ℤ E.Point` (the open
  higher-rank upper BSD bound over number fields).

`main` proves:
1. **Variable-change invariance of the Mordell–Weil group**: an explicit `AddEquiv`
   `E.Point ≃+ (C • E).Point` for every elliptic curve `E` over a field `F` and every
   `C : WeierstrassCurve.VariableChange F`, preserving `Module.finrank ℤ E.Point`;
2. **Variable-change invariance of `WeierstrassCurve.LFunction`** over any number field `K`:
   `E.LFunction = (C • E).LFunction` across all finite places `p : HeightOneSpectrum (𝓞 K)`,
   using `localPolynomial_eq_of_isMinimal_variableChange` from `R3`;
3. **Global integral short Weierstrass model**: over any number field `K`, every elliptic curve `E`
   is isomorphic via an explicit `C : VariableChange K` to a short Weierstrass model
   `E' = (C • E).toAffine` with `E'.IsShortNF` and `E'.a₄, E'.a₆ ∈ Set.range (algebraMap (𝓞 K) K)`;
4. **Discharge of analytic rank `≤ 0`**: poles and nonvanishing at `s = 1` automatically satisfy
   `meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.Point : WithTop ℤ)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1

open WeierstrassCurve HasseWeil NumberField IsDedekindDomain

/- ### Part 1: Variable-change isomorphism on `WeierstrassCurve.Affine.Point` -/

private def tx {F : Type*} [Field F] (C : VariableChange F) (x : F) : F :=
  (C.u⁻¹ : F) ^ 2 * (x - C.r)

private def ty {F : Type*} [Field F] (C : VariableChange F) (x y : F) : F :=
  (C.u⁻¹ : F) ^ 3 * (y - C.s * (x - C.r) - C.t)

private lemma tx_inj {F : Type*} [Field F] (C : VariableChange F) {x₁ x₂ : F} :
    tx C x₁ = tx C x₂ ↔ x₁ = x₂ := by
  have hu : ((C.u : F)⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero C.u.ne_zero)
  simp only [tx, mul_eq_mul_left_iff, hu, or_false, sub_left_inj]

private lemma equation_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) (x y : F) (hxy : W.toAffine.Equation x y) :
    (C • W).toAffine.Equation (tx C x) (ty C x y) := by
  rw [Affine.equation_iff'] at hxy ⊢
  simp only [tx, ty, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  have hu0 : (C.u : F) ≠ 0 := C.u.ne_zero
  field_simp [hu0]
  linear_combination hxy

private lemma isElliptic_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    [hW : W.IsElliptic] (C : VariableChange F) : (C • W).IsElliptic := by
  rw [isElliptic_iff, variableChange_Δ]
  exact (C.u⁻¹.isUnit.pow 12).mul (W.isElliptic_iff.mp hW)

private lemma nonsingular_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    [W.IsElliptic] (C : VariableChange F) (x y : F) (hxy : W.toAffine.Nonsingular x y) :
    (C • W).toAffine.Nonsingular (tx C x) (ty C x y) := by
  have _ : (C • W).IsElliptic := isElliptic_variableChange W C
  rw [← Affine.equation_iff_nonsingular] at hxy ⊢
  exact equation_variableChange W C x y hxy

private lemma negY_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) (x y : F) :
    (C • W).toAffine.negY (tx C x) (ty C x y) = ty C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, tx, ty, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  have hu0 : (C.u : F) ≠ 0 := C.u.ne_zero
  field_simp [hu0]
  ring

private lemma slope_variableChange {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (C : VariableChange F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (tx C x₁) (tx C x₂) (ty C x₁ y₁) (ty C x₂ y₂) =
      (C.u⁻¹ : F) * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hu0 : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ W.toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy12
    have hy' : ty C x₁ y₁ ≠ (C • W).toAffine.negY (tx C x₁) (ty C x₁ y₁) := by
      rw [negY_variableChange]
      intro h
      apply hy
      have hu3 : ((C.u : F)⁻¹) ^ 3 ≠ 0 := pow_ne_zero 3 (inv_ne_zero hu0)
      simp only [ty, mul_eq_mul_left_iff, hu3, or_false, sub_left_inj] at h
      exact h
    rw [Affine.slope_of_Y_ne rfl hy, Affine.slope_of_Y_ne rfl hy']
    have hd : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hd1 : x₁ * W.a₁ + W.a₃ + y₁ * 2 ≠ 0 := by
      intro h0; apply hd; simp only [Affine.negY]; linear_combination h0
    have hd' : ty C x₁ y₁ - (C • W).toAffine.negY (tx C x₁) (ty C x₁ y₁) ≠ 0 := sub_ne_zero.mpr hy'
    simp only [Affine.negY, tx, ty, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val] at hd hd' ⊢
    field_simp [hu0, hd, hd', hd1]
    linear_combination -C.s * mul_inv_cancel₀ hd1
  · have hx' : tx C x₁ ≠ tx C x₂ := mt (tx_inj C).mp hx
    rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne hx']
    have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hdx' : tx C x₁ - tx C x₂ ≠ 0 := sub_ne_zero.mpr hx'
    simp only [tx, ty] at hdx' ⊢
    field_simp [hu0, hdx, hdx']
    ring

private lemma addX_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) (x₁ x₂ L : F) :
    (C • W).toAffine.addX (tx C x₁) (tx C x₂) ((C.u⁻¹ : F) * (L - C.s)) =
      tx C (W.toAffine.addX x₁ x₂ L) := by
  simp only [Affine.addX, tx, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  have hu0 : (C.u : F) ≠ 0 := C.u.ne_zero
  field_simp [hu0]
  ring

private lemma negAddY_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) (x₁ x₂ y₁ L : F) :
    (C • W).toAffine.negAddY (tx C x₁) (tx C x₂) (ty C x₁ y₁) ((C.u⁻¹ : F) * (L - C.s)) =
      ty C (W.toAffine.addX x₁ x₂ L) (W.toAffine.negAddY x₁ x₂ y₁ L) := by
  simp only [Affine.negAddY, addX_variableChange]
  simp only [tx, ty]
  have hu0 : (C.u : F) ≠ 0 := C.u.ne_zero
  field_simp [hu0]
  ring

private lemma addY_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) (x₁ x₂ y₁ L : F) :
    (C • W).toAffine.addY (tx C x₁) (tx C x₂) (ty C x₁ y₁) ((C.u⁻¹ : F) * (L - C.s)) =
      ty C (W.toAffine.addX x₁ x₂ L) (W.toAffine.addY x₁ x₂ y₁ L) := by
  rw [Affine.addY, Affine.addY, addX_variableChange, negAddY_variableChange, negY_variableChange]

private def pointVariableChangeFun {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) : W.toAffine.Point → (C • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (tx C x) (ty C x y) (nonsingular_variableChange W C x y h)

private lemma pointVariableChangeFun_add {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) (P Q : W.toAffine.Point) :
    pointVariableChangeFun W C (P + Q) =
      pointVariableChangeFun W C P + pointVariableChangeFun W C Q := by
  cases P with
  | zero =>
    change pointVariableChangeFun W C (0 + Q) = 0 + pointVariableChangeFun W C Q
    rw [zero_add, zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change pointVariableChangeFun W C (Affine.Point.some x₁ y₁ h₁ + 0) =
        pointVariableChangeFun W C (Affine.Point.some x₁ y₁ h₁) + 0
      rw [add_zero, add_zero]
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
      · have hxy' : tx C x₁ = tx C x₂ ∧
            ty C x₁ y₁ = (C • W).toAffine.negY (tx C x₂) (ty C x₂ y₂) := by
          refine ⟨by rw [hxy.1], ?_⟩
          rw [hxy.1, negY_variableChange, hxy.2]
        rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        simp only [pointVariableChangeFun]
        rw [Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
        rfl
      · have hxy' : ¬(tx C x₁ = tx C x₂ ∧
            ty C x₁ y₁ = (C • W).toAffine.negY (tx C x₂) (ty C x₂ y₂)) := by
          rintro ⟨hx', hy'⟩
          have hx : x₁ = x₂ := (tx_inj C).mp hx'
          subst hx
          rw [negY_variableChange] at hy'
          have hu3 : ((C.u : F)⁻¹) ^ 3 ≠ 0 := pow_ne_zero 3 (inv_ne_zero C.u.ne_zero)
          simp only [ty, mul_eq_mul_left_iff, hu3, or_false, sub_left_inj] at hy'
          exact hxy ⟨rfl, hy'⟩
        rw [Affine.Point.add_some hxy]
        simp only [pointVariableChangeFun]
        rw [Affine.Point.add_some hxy', Affine.Point.some.injEq]
        rw [slope_variableChange W C h₁.1 h₂.1 hxy]
        exact ⟨(addX_variableChange W C x₁ x₂ _).symm, (addY_variableChange W C x₁ x₂ y₁ _).symm⟩

private noncomputable def pointVariableChangeAddEquiv {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    W.toAffine.Point ≃+ (C • W).toAffine.Point := by
  have _ : (C • W).IsElliptic := isElliptic_variableChange W C
  have hu0 : (C.u : F) ≠ 0 := C.u.ne_zero
  refine
    { toFun := pointVariableChangeFun W C
      invFun := fun P ↦ match P with
        | .zero => .zero
        | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
            ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) (by
              have h1 := nonsingular_variableChange (C • W) C⁻¹ x y h
              have hc : C⁻¹ • (C • W) = W := inv_smul_smul C W
              have hx : tx C⁻¹ x = (C.u : F) ^ 2 * x + C.r := by
                simp only [tx, VariableChange.inv_def, inv_inv, Units.val_inv_eq_inv_val]
                field_simp [hu0]; ring
              have hy : ty C⁻¹ x y = (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t := by
                simp only [ty, VariableChange.inv_def, inv_inv, Units.val_inv_eq_inv_val]
                field_simp [hu0]; ring
              rw [hc, hx, hy] at h1
              exact h1)
      left_inv := fun P ↦ by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [pointVariableChangeFun, Affine.Point.some.injEq, tx, ty]
          constructor <;> (field_simp [hu0]; ring)
      right_inv := fun P ↦ by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [pointVariableChangeFun, Affine.Point.some.injEq, tx, ty]
          constructor <;> (field_simp [hu0]; ring)
      map_add' := pointVariableChangeFun_add W C }

private lemma finrank_point_variableChange {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    Module.finrank ℤ W.toAffine.Point = Module.finrank ℤ (C • W).toAffine.Point :=
  (pointVariableChangeAddEquiv W C).toIntLinearEquiv.finrank_eq

/- ### Part 2: Variable-change invariance of `WeierstrassCurve.LFunction` -/

open Classical in
private lemma localPolynomial_expr_congr {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {W₁ W₂ : WeierstrassCurve K} [IsMinimal R W₁] [IsMinimal R W₂] (h : W₁ = W₂) :
    (letI q : ℤ := Nat.card (IsLocalRing.ResidueField R)
     letI a : ℤ := q + 1 - (Nat.card (W₁.reduction R).toAffine.Point)
     if W₁.HasGoodReduction R then 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
     else if W₁.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
     else if W₁.HasMultiplicativeReduction R then 1 + Polynomial.X
     else 1) =
    (letI q : ℤ := Nat.card (IsLocalRing.ResidueField R)
     letI a : ℤ := q + 1 - (Nat.card (W₂.reduction R).toAffine.Point)
     if W₂.HasGoodReduction R then 1 - Polynomial.C a * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2
     else if W₂.HasSplitMultiplicativeReduction R then 1 - Polynomial.X
     else if W₂.HasMultiplicativeReduction R then 1 + Polynomial.X
     else 1) := by
  subst h; rfl

private lemma localPolynomial_variableChange {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    W.localPolynomial R = (C • W).localPolynomial R := by
  let C₁ : VariableChange K := (W.exists_isMinimal R).choose
  let C₂ : VariableChange K := ((C • W).exists_isMinimal R).choose
  have h1 : W.minimal R = C₁ • W := rfl
  have h2 : (C • W).minimal R = C₂ • (C • W) := rfl
  let C₀ : VariableChange K := C₂ * C * C₁⁻¹
  have hC₀ : C₀ • (W.minimal R) = (C • W).minimal R := by
    rw [h1, h2]
    simp only [C₀, mul_smul, inv_smul_smul]
  have _ : (W.minimal R).IsElliptic := by rw [h1]; exact isElliptic_variableChange W C₁
  have _ : IsMinimal R (C₀ • W.minimal R) := by rw [hC₀]; infer_instance
  have hpoly :=
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.localPolynomial_eq_of_isMinimal_variableChange
      (R := R) (W.minimal R) C₀
  exact hpoly.trans (localPolynomial_expr_congr hC₀)

private lemma baseChange_variableChange {K L : Type*} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) (C : VariableChange K) :
    (C • W).baseChange L = (C.map (algebraMap K L)) • (W.baseChange L) :=
  (WeierstrassCurve.map_variableChange W C (algebraMap K L)).symm

private lemma LFunction_variableChange {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [hW : W.IsElliptic] (C : VariableChange K) :
    W.LFunction = (C • W).LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [baseChange_variableChange W C]
  have _ : (W.baseChange (p.adicCompletion K)).IsElliptic := by
    rw [isElliptic_iff, baseChange, map_Δ]
    exact (W.isElliptic_iff.mp hW).map _
  rw [localPolynomial_variableChange (R := p.adicCompletionIntegers K)
    (W.baseChange (p.adicCompletion K)) (C.map (algebraMap K (p.adicCompletion K)))]

/- ### Part 3: Global integral short Weierstrass model over a number field -/

private lemma exists_integral_shortNF {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) :
    ∃ C : VariableChange K, (C • W).IsShortNF ∧
      (C • W).a₄ ∈ Set.range (algebraMap (𝓞 K) K) ∧
      (C • W).a₆ ∈ Set.range (algebraMap (𝓞 K) K) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  let _ : Invertible (3 : K) := invertibleOfNonzero (by norm_num)
  obtain ⟨C₁, hS₁⟩ := W.exists_variableChange_isShortNF
  obtain ⟨a₄, d₄, hd₄, h₄⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (C₁ • W).a₄
  obtain ⟨a₆, d₆, hd₆, h₆⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (C₁ • W).a₆
  let d : 𝓞 K := d₄ * d₆
  have hd : d ∈ nonZeroDivisors (𝓞 K) := Submonoid.mul_mem _ hd₄ hd₆
  have hdK : algebraMap (𝓞 K) K d ≠ 0 := by
    intro h0
    have hzero : d = 0 := IsFractionRing.injective (𝓞 K) K (h0.trans (map_zero _).symm)
    exact nonZeroDivisors.ne_zero hd hzero
  have hd₄K : algebraMap (𝓞 K) K d₄ ≠ 0 := by
    intro h0
    have hzero : d₄ = 0 := IsFractionRing.injective (𝓞 K) K (h0.trans (map_zero _).symm)
    exact nonZeroDivisors.ne_zero hd₄ hzero
  have hd₆K : algebraMap (𝓞 K) K d₆ ≠ 0 := by
    intro h0
    have hzero : d₆ = 0 := IsFractionRing.injective (𝓞 K) K (h0.trans (map_zero _).symm)
    exact nonZeroDivisors.ne_zero hd₆ hzero
  let u : Kˣ := Units.mk0 (algebraMap (𝓞 K) K d)⁻¹ (inv_ne_zero hdK)
  let C₂ : VariableChange K := ⟨u, 0, 0, 0⟩
  refine ⟨C₂ * C₁, ?_, ?_, ?_⟩
  · rw [mul_smul]
    refine ⟨?_, ?_, ?_⟩
    · simp [C₂, variableChange_a₁]
    · simp [C₂, variableChange_a₂]
    · simp [C₂, variableChange_a₃]
  · rw [mul_smul]
    refine ⟨d ^ 3 * d₆ * a₄, ?_⟩
    rw [variableChange_a₄]
    simp only [C₂, hS₁.a₁, hS₁.a₂, hS₁.a₃, mul_zero, add_zero, sub_zero,
      zero_pow (by norm_num : 2 ≠ 0), Units.val_inv_eq_inv_val, u, Units.val_mk0, inv_inv]
    rw [← h₄]
    simp only [d, map_mul, map_pow]
    field_simp [hd₄K]
  · rw [mul_smul]
    refine ⟨d ^ 5 * d₄ * a₆, ?_⟩
    rw [variableChange_a₆]
    simp only [C₂, hS₁.a₁, hS₁.a₂, hS₁.a₃, mul_zero, zero_mul, add_zero, sub_zero,
      zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      Units.val_inv_eq_inv_val, u, Units.val_mk0, inv_inv]
    rw [← h₆]
    simp only [d, map_mul, map_pow]
    field_simp [hd₆K]

/- ### Hypotheses -/

/-- Analytic rank `= 1` implies positive algebraic rank for globally integral short Weierstrass
elliptic curves over `Type 0` number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] [E.IsShortNF]
    (_ : E.a₄ ∈ Set.range (algebraMap (𝓞 K) K))
    (_ : E.a₆ ∈ Set.range (algebraMap (𝓞 K) K))
    (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (1 : ℤ) →
    1 ≤ Module.finrank ℤ E.Point

/-- Analytic rank `≥ 2` is at most algebraic rank for globally integral short Weierstrass
elliptic curves over `Type 0` number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] [E.IsShortNF]
    (_ : E.a₄ ∈ Set.range (algebraMap (𝓞 K) K))
    (_ : E.a₆ ∈ Set.range (algebraMap (𝓞 K) K))
    (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (2 : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
    meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.Point : WithTop ℤ)

/- ### Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H3 := by
  intro h1 h2 K _ _ _ E hE L hL
  by_cases hle0 : meromorphicOrderAt L 1 ≤ (0 : WithTop ℤ)
  · refine hle0.trans ?_
    exact WithTop.coe_le_coe.mpr (Int.natCast_nonneg _)
  · obtain ⟨C, hShort, ha₄, ha₆⟩ := exists_integral_shortNF E
    let E' : WeierstrassCurve.Affine K := (C • E).toAffine
    have _ : E'.IsElliptic := isElliptic_variableChange E C
    have _ : E'.IsShortNF := hShort
    have hL' : HasseWeil.HasMeromorphicContinuation E' L := by
      refine ⟨hL.1, fun s hs ↦ ?_⟩
      rw [hL.2 s hs]
      unfold WeierstrassCurve.LSeries
      rw [LFunction_variableChange E C]
    have hrk : Module.finrank ℤ E.Point = Module.finrank ℤ E'.Point :=
      finrank_point_variableChange E C
    rw [hrk]
    cases hord : meromorphicOrderAt L 1 with
    | top =>
      have hge2 : (2 : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by rw [hord]; exact le_top
      rw [← hord]
      exact h2 K E' ha₄ ha₆ L hL' hge2
    | coe n =>
      have hn_pos : (0 : ℤ) < n := by
        rw [hord] at hle0
        exact not_le.mp (fun h ↦ hle0 (WithTop.coe_le_coe.mpr h))
      by_cases hn1 : n = 1
      · subst hn1
        have hpos : 1 ≤ Module.finrank ℤ E'.Point := h1 K E' ha₄ ha₆ L hL' hord
        exact WithTop.coe_le_coe.mpr (by exact_mod_cast hpos)
      · have hn2 : (2 : ℤ) ≤ n := by omega
        have hge2 : (2 : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by
          rw [hord]; exact WithTop.coe_le_coe.mpr hn2
        rw [← hord]
        exact h2 K E' ha₄ ha₆ L hL' hge2

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1
