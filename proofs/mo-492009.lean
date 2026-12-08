import OMAStatements.S_mo_492009
import Mathlib.ModelTheory.Satisfiability

namespace OMA.P_mo_492009

open FirstOrder Language OMA.S_mo_492009

/-! ## Finite rank models of `V_{N+1}` via Ackermann encoding -/

def vBound : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ vBound n

lemma vBound_strictMono_step (n : ℕ) : vBound n < vBound (n + 1) := by
  dsimp [vBound]
  exact Nat.lt_two_pow_self

lemma vBound_strictMono : StrictMono vBound :=
  strictMono_nat_of_lt_succ vBound_strictMono_step

lemma two_pow_sub_one_lt_vBound {n N : ℕ} (hn : n ≤ N) :
    2 ^ vBound n - 1 < vBound (N + 1) := by
  have h1 : 2 ^ vBound n - 1 < 2 ^ vBound n :=
    Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  have h2 : vBound (n + 1) ≤ vBound (N + 1) :=
    vBound_strictMono.monotone (Nat.succ_le_succ hn)
  exact lt_of_lt_of_le h1 h2

lemma testBit_eq_true_iff_div_mod (n i : ℕ) :
    n.testBit i = true ↔ (n / 2 ^ i) % 2 = 1 := by
  induction i generalizing n with
  | zero =>
    rw [Nat.pow_zero, Nat.div_one, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  | succ i ih =>
    rw [Nat.testBit_succ, ih (n / 2), Nat.pow_succ', Nat.div_div_eq_div_mul, Nat.mul_comm]

lemma testBit_lt_two_pow {n k i : ℕ} (hn : n < 2 ^ k) (hi : k ≤ i) :
    n.testBit i = false := by
  have hlt : n < 2 ^ i := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hi)
  have hnot : ¬ (n.testBit i = true) := by
    rw [testBit_eq_true_iff_div_mod, Nat.div_eq_of_lt hlt]
    omega
  exact Bool.eq_false_iff.mpr hnot

lemma testBit_two_pow_sub_one (k i : ℕ) :
    (2 ^ k - 1).testBit i = true ↔ i < k := by
  induction k generalizing i with
  | zero =>
    simp
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have heq : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [Nat.pow_succ']
      omega
    rw [heq]
    cases i with
    | zero =>
      simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ]
      have hdiv : (2 * (2 ^ k - 1) + 1) / 2 = 2 ^ k - 1 := by omega
      rw [hdiv, ih i]
      omega

def ackSum (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ
  | 0 => 0
  | k + 1 => ackSum P k + if P k then 2 ^ k else 0

lemma ackSum_lt (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    ackSum P k < 2 ^ k := by
  induction k with
  | zero =>
    simp [ackSum]
  | succ k ih =>
    dsimp [ackSum]
    split_ifs <;> rw [Nat.pow_succ'] <;> omega

lemma testBit_ackSum (P : ℕ → Prop) [DecidablePred P] (k i : ℕ) :
    (ackSum P k).testBit i = true ↔ i < k ∧ P i := by
  induction k generalizing i with
  | zero =>
    simp [ackSum]
  | succ k ih =>
    dsimp [ackSum]
    split_ifs with hk
    · rw [testBit_eq_true_iff_div_mod]
      rcases lt_trichotomy i k with hik | rfl | hki
      · have hdiv : (ackSum P k + 2 ^ k) / 2 ^ i =
            ackSum P k / 2 ^ i + 2 * 2 ^ (k - i - 1) := by
          have hkpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
            rw [mul_left_comm, ← Nat.pow_add, ← Nat.pow_succ']
            congr 1
            omega
          rw [hkpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
        rw [hdiv, Nat.add_mul_mod_self_left, ← testBit_eq_true_iff_div_mod, ih i]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨lt_trans h1 (Nat.lt_succ_self k), h2⟩
        · rintro ⟨_, h2⟩
          exact ⟨hik, h2⟩
      · have hlt : ackSum P i < 2 ^ i := ackSum_lt P i
        have hdiv : (ackSum P i + 2 ^ i) / 2 ^ i = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt]
        rw [hdiv]
        simp [hk]
      · have hlt : ackSum P k + 2 ^ k < 2 ^ (k + 1) := by
          have := ackSum_lt P k
          rw [Nat.pow_succ']
          omega
        have hlti : ackSum P k + 2 ^ k < 2 ^ i :=
          lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hki)
        rw [Nat.div_eq_of_lt hlti]
        simp only [Nat.zero_mod, zero_ne_one, false_iff, not_and]
        intro h1
        omega
    · rw [add_zero, ih i]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨lt_trans h1 (Nat.lt_succ_self k), h2⟩
      · rintro ⟨h1, h2⟩
        have hne : i ≠ k := fun heq => hk (heq ▸ h2)
        exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) hne, h2⟩

def EFin (N : ℕ) (a b : Fin (vBound (N + 1))) : Prop :=
  b.val.testBit a.val = true

lemma EFin_ext (N : ℕ) (a b : Fin (vBound (N + 1)))
    (h : ∀ z : Fin (vBound (N + 1)), EFin N z a ↔ EFin N z b) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < vBound (N + 1)
  · have hz := h ⟨k, hk⟩
    dsimp [EFin] at hz
    cases ha : a.val.testBit k <;> cases hb : b.val.testBit k <;> simp_all
  · have hge : vBound (N + 1) ≤ k := le_of_not_gt hk
    have ha : a.val < 2 ^ vBound (N + 1) :=
      lt_trans a.isLt (vBound_strictMono_step (N + 1))
    have hb : b.val < 2 ^ vBound (N + 1) :=
      lt_trans b.isLt (vBound_strictMono_step (N + 1))
    rw [testBit_lt_two_pow ha hge, testBit_lt_two_pow hb hge]

lemma EFin_atLevel (N n : ℕ) (hn : n ≤ N) :
    let x : Fin (vBound (N + 1)) := ⟨2 ^ vBound n - 1, two_pow_sub_one_lt_vBound hn⟩
    atLevel (EFin N) n x ∧ ∀ y : Fin (vBound (N + 1)), EFin N y x ↔ y.val < vBound n := by
  induction n with
  | zero =>
    intro x
    have hx : x.val = 0 := by simp [x, vBound]
    refine ⟨?_, ?_⟩
    · intro y
      simp [EFin, hx]
    · intro y
      simp [EFin, hx, vBound]
  | succ n ih =>
    intro x
    obtain ⟨ihLevel, ihMem⟩ := ih (Nat.le_of_succ_le hn)
    have hMem : ∀ y : Fin (vBound (N + 1)), EFin N y x ↔ y.val < vBound (n + 1) := by
      intro y
      dsimp [EFin, x]
      exact testBit_two_pow_sub_one (vBound (n + 1)) y.val
    refine ⟨?_, hMem⟩
    refine ⟨⟨2 ^ vBound n - 1, two_pow_sub_one_lt_vBound (Nat.le_of_succ_le hn)⟩, ihLevel, ?_⟩
    intro y
    rw [hMem y]
    change y.val < 2 ^ vBound n ↔ ∀ t : Fin (vBound (N + 1)), EFin N t y → EFin N t _
    constructor
    · intro hy t ht
      rw [ihMem t]
      by_contra hnot
      have hge : vBound n ≤ t.val := le_of_not_gt hnot
      have hf := testBit_lt_two_pow hy hge
      dsimp [EFin] at ht
      rw [hf] at ht
      exact Bool.false_ne_true ht
    · intro hsub
      by_contra hy_ge
      have hex : ∃ k, vBound n ≤ k ∧ y.val.testBit k = true := by
        by_contra hnone
        push Not at hnone
        have hlt : y.val < 2 ^ vBound n := by
          have htest : ∀ k, vBound n ≤ k → y.val.testBit k = false := fun k hk =>
            Bool.eq_false_iff.mpr (hnone k hk)
          have heq : y.val = y.val % 2 ^ vBound n := by
            apply Nat.eq_of_testBit_eq
            intro k
            rw [Nat.testBit_mod_two_pow]
            by_cases hk : k < vBound n
            · simp [hk]
            · simp [hk, htest k (le_of_not_gt hk)]
          rw [heq]
          exact Nat.mod_lt _ (Nat.two_pow_pos _)
        exact hy_ge hlt
      obtain ⟨k, hk_ge, hk_bit⟩ := hex
      have hk_lt : k < vBound (N + 1) := by
        by_contra hk_not
        have hge2 : vBound (N + 1) ≤ k := le_of_not_gt hk_not
        have hy_lt2 : y.val < 2 ^ vBound (N + 1) :=
          lt_trans y.isLt (vBound_strictMono_step (N + 1))
        rw [testBit_lt_two_pow hy_lt2 hge2] at hk_bit
        exact Bool.false_ne_true hk_bit
      have ht_mem := hsub ⟨k, hk_lt⟩ hk_bit
      rw [ihMem ⟨k, hk_lt⟩] at ht_mem
      dsimp at ht_mem
      omega

lemma EFin_sep (N n : ℕ) (hn : n ≤ N) (P : Fin (vBound (N + 1)) → Prop) :
    let x : Fin (vBound (N + 1)) := ⟨2 ^ vBound n - 1, two_pow_sub_one_lt_vBound hn⟩
    ∃ s : Fin (vBound (N + 1)),
      atLevel (EFin N) n x ∧ ∀ y : Fin (vBound (N + 1)), EFin N y s ↔ EFin N y x ∧ P y := by
  classical
  obtain ⟨hx_lvl, hx_mem⟩ := EFin_atLevel N n hn
  let x : Fin (vBound (N + 1)) := ⟨2 ^ vBound n - 1, two_pow_sub_one_lt_vBound hn⟩
  let P' : ℕ → Prop := fun i => ∃ h : i < vBound (N + 1), P ⟨i, h⟩
  have hs_lt : ackSum P' (vBound n) < vBound (N + 1) := by
    have h1 := ackSum_lt P' (vBound n)
    have h2 : vBound (n + 1) ≤ vBound (N + 1) :=
      vBound_strictMono.monotone (Nat.succ_le_succ hn)
    exact lt_of_lt_of_le h1 h2
  refine ⟨⟨ackSum P' (vBound n), hs_lt⟩, hx_lvl, fun y => ?_⟩
  rw [hx_mem y]
  dsimp [EFin]
  rw [testBit_ackSum P' (vBound n) y.val]
  constructor
  · rintro ⟨hy_lt, _, hy_P⟩
    exact ⟨hy_lt, hy_P⟩
  · rintro ⟨hy_lt, hy_P⟩
    exact ⟨hy_lt, y.isLt, hy_P⟩

lemma finite_empty_of_serial_strictOrder {M : Type} [Finite M]
    (P : M → Prop) (R : M → M → Prop)
    (hirr : ∀ a, ¬ R a a)
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hser : ∀ a, P a → ∃ b, P b ∧ R a b) :
    ∀ a, ¬ P a := by
  intro a0 ha0
  classical
  let step : {a : M // P a} → {a : M // P a} := fun ⟨a, ha⟩ =>
    let h := hser a ha
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  let seq : ℕ → {a : M // P a} := Nat.rec ⟨a0, ha0⟩ (fun _ cur => step cur)
  have hstep : ∀ k, R (seq k).1 (seq (k + 1)).1 := fun k =>
    (Classical.choose_spec (hser (seq k).1 (seq k).2)).2
  have hchain : ∀ i d, R (seq i).1 (seq (i + d + 1)).1 := by
    intro i d
    induction d with
    | zero => exact hstep i
    | succ d ih => exact htrans _ _ _ ih (hstep (i + d + 1))
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (seq k).1)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hd : i + (j - i - 1) + 1 = j := by omega
    have hr := hchain i (j - i - 1)
    rw [hd, hij] at hr
    exact hirr _ hr
  · exact hne rfl
  · have hd : j + (i - j - 1) + 1 = i := by omega
    have hr := hchain j (i - j - 1)
    rw [hd, hij] at hr
    exact hirr _ hr

/-! ## First-order formalization of the axioms -/

lemma structure_eq_membershipStructure {M : Type} (S : lang.Structure M) :
    membershipStructure (fun a b => S.RelMap MemRel.mem ![a, b]) = S := by
  rcases S with ⟨fm, rm⟩
  dsimp [membershipStructure]
  congr 1
  · funext n f
    exact Empty.elim f
  · funext n r t
    cases r
    have ht : t = ![t 0, t 1] := by
      ext i
      fin_cases i <;> rfl
    conv_rhs => rw [ht]

lemma mem_varFinsetLeft_of_mem_varFinset {α β : Type} [DecidableEq α] [DecidableEq β]
    {t : lang.Term (α ⊕ β)} {i : α} (h : Sum.inl i ∈ t.varFinset) :
    i ∈ t.varFinsetLeft := by
  induction t with
  | var a =>
    cases a with
    | inl j => simpa using h
    | inr k => simp at h
  | func f _ =>
    exact Empty.elim f

lemma term_realize_eq_of_eqOn {α : Type} [DecidableEq α] {M : Type} [lang.Structure M]
    (t : lang.Term α) {u₁ u₂ : α → M} (h : ∀ i ∈ t.varFinset, u₁ i = u₂ i) :
    t.realize u₁ = t.realize u₂ := by
  induction t with
  | var i =>
    exact h i (by simp)
  | func f _ =>
    exact Empty.elim f

lemma boundedFormula_realize_eq_of_eqOn {α : Type} [DecidableEq α] {M : Type} [lang.Structure M]
    {n : ℕ} (φ : lang.BoundedFormula α n) {u₁ u₂ : α → M}
    (h : ∀ i ∈ φ.freeVarFinset, u₁ i = u₂ i) (xs : Fin n → M) :
    φ.Realize u₁ xs ↔ φ.Realize u₂ xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.Realize]
    have ht₁ : t₁.realize (Sum.elim u₁ xs) = t₁.realize (Sum.elim u₂ xs) := by
      apply term_realize_eq_of_eqOn
      intro a ha
      cases a with
      | inl i => exact h i (Finset.mem_union_left _ (mem_varFinsetLeft_of_mem_varFinset ha))
      | inr j => rfl
    have ht₂ : t₂.realize (Sum.elim u₁ xs) = t₂.realize (Sum.elim u₂ xs) := by
      apply term_realize_eq_of_eqOn
      intro a ha
      cases a with
      | inl i => exact h i (Finset.mem_union_right _ (mem_varFinsetLeft_of_mem_varFinset ha))
      | inr j => rfl
    rw [ht₁, ht₂]
  | rel R ts =>
    simp only [BoundedFormula.Realize]
    congr! 2 with i
    apply term_realize_eq_of_eqOn
    intro a ha
    cases a with
    | inl j =>
      exact h j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        mem_varFinsetLeft_of_mem_varFinset ha⟩)
    | inr k => rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.Realize]
    rw [ih₁ (fun i hi => h i (Finset.mem_union_left _ hi)),
        ih₂ (fun i hi => h i (Finset.mem_union_right _ hi))]
  | all φ ih =>
    simp only [BoundedFormula.Realize]
    refine forall_congr' (fun x => ih h _)

lemma formula_realize_eq_of_eqOn {α : Type} [DecidableEq α] {M : Type} [lang.Structure M]
    (φ : lang.Formula α) {u₁ u₂ : α → M} (h : ∀ i ∈ φ.freeVarFinset, u₁ i = u₂ i) :
    φ.Realize u₁ ↔ φ.Realize u₂ :=
  boundedFormula_realize_eq_of_eqOn φ h default

@[simp]
lemma realize_relabel_to_formula {α β : Type} {k : ℕ} {M : Type} [lang.Structure M]
    (φ : lang.Formula α) (g : α → β ⊕ Fin k) (v : β → M) (xs : Fin k → M) :
    (BoundedFormula.relabel g φ).Realize v xs ↔
      φ.Realize (Sum.elim v xs ∘ g) := by
  rw [BoundedFormula.realize_relabel, Formula.Realize]
  simp only [Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  rw [Subsingleton.elim (xs ∘ _) default]

def memBF {α : Type} {k : ℕ} (t₁ t₂ : lang.Term (α ⊕ Fin k)) : lang.BoundedFormula α k :=
  BoundedFormula.rel MemRel.mem ![t₁, t₂]

@[simp]
lemma realize_memBF {α : Type} {k : ℕ} {M : Type} (E : M → M → Prop)
    (t₁ t₂ : lang.Term (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) :
    letI : lang.Structure M := membershipStructure E
    (memBF t₁ t₂).Realize v xs ↔
      E (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  letI : lang.Structure M := membershipStructure E
  dsimp [memBF, BoundedFormula.Realize, membershipStructure]
  rfl

def bvar {α : Type} {k : ℕ} (i : Fin k) : lang.Term (α ⊕ Fin k) :=
  Term.var (Sum.inr i)

def fvar {α : Type} {k : ℕ} (a : α) : lang.Term (α ⊕ Fin k) :=
  Term.var (Sum.inl a)

lemma snoc1_lt {M : Type} {m : ℕ} (xs : Fin m → M) (a : M) (k : ℕ) (hk' : k < m + 1)
    (hk : k < m) : Fin.snoc (α := fun _ => M) xs a ⟨k, hk'⟩ = xs ⟨k, hk⟩ := by
  have h : (⟨k, hk'⟩ : Fin (m + 1)) = Fin.castSucc ⟨k, hk⟩ := rfl
  rw [h, Fin.snoc_castSucc]

lemma snoc1_0 {M : Type} {m : ℕ} (xs : Fin m → M) (a : M) (hk' : m < m + 1) :
    Fin.snoc (α := fun _ => M) xs a ⟨m, hk'⟩ = a := by
  have h : (⟨m, hk'⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [h]
  simp

lemma snoc2_lt {M : Type} {m : ℕ} (xs : Fin m → M) (a b : M) (k : ℕ) (hk' : k < m + 2)
    (hk : k < m) : Fin.snoc (α := fun _ => M) (Fin.snoc xs a) b ⟨k, hk'⟩ = xs ⟨k, hk⟩ := by
  rw [snoc1_lt _ _ k hk' (by omega), snoc1_lt _ _ k _ hk]

lemma snoc2_0 {M : Type} {m : ℕ} (xs : Fin m → M) (a b : M) (hk' : m < m + 2) :
    Fin.snoc (α := fun _ => M) (Fin.snoc xs a) b ⟨m, hk'⟩ = a := by
  rw [snoc1_lt _ _ m hk' (by omega), snoc1_0]

lemma snoc2_1 {M : Type} {m : ℕ} (xs : Fin m → M) (a b : M) (hk' : m + 1 < m + 2) :
    Fin.snoc (α := fun _ => M) (Fin.snoc xs a) b ⟨m + 1, hk'⟩ = b :=
  snoc1_0 _ _ hk'

lemma snoc3_lt {M : Type} {m : ℕ} (xs : Fin m → M) (a b c : M) (k : ℕ) (hk' : k < m + 3)
    (hk : k < m) :
    Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc xs a) b) c ⟨k, hk'⟩ = xs ⟨k, hk⟩ := by
  rw [snoc1_lt _ _ k hk' (by omega), snoc2_lt _ _ _ k _ hk]

lemma snoc3_0 {M : Type} {m : ℕ} (xs : Fin m → M) (a b c : M) (hk' : m < m + 3) :
    Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc xs a) b) c ⟨m, hk'⟩ = a := by
  rw [snoc1_lt _ _ m hk' (by omega), snoc2_0]

lemma snoc3_1 {M : Type} {m : ℕ} (xs : Fin m → M) (a b c : M) (hk' : m + 1 < m + 3) :
    Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc xs a) b) c ⟨m + 1, hk'⟩ = b := by
  rw [snoc1_lt _ _ (m + 1) hk' (by omega), snoc2_1]

lemma snoc3_2 {M : Type} {m : ℕ} (xs : Fin m → M) (a b c : M) (hk' : m + 2 < m + 3) :
    Fin.snoc (α := fun _ => M) (Fin.snoc (Fin.snoc xs a) b) c ⟨m + 2, hk'⟩ = c :=
  snoc1_0 _ _ hk'

def atLevelFormula : ℕ → lang.Formula (Fin 1)
  | 0 => (memBF (bvar 0) (fvar 0)).not.all
  | n + 1 =>
    let z_at : lang.BoundedFormula (Fin 1) 1 :=
      BoundedFormula.relabel (fun _ => (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)) (atLevelFormula n)
    let y_sub_z : lang.BoundedFormula (Fin 1) 2 :=
      ((memBF (bvar 2) (bvar 1)).imp (memBF (bvar 2) (bvar 0))).all
    let y_iff : lang.BoundedFormula (Fin 1) 1 :=
      ((memBF (bvar 1) (fvar 0)).iff y_sub_z).all
    (z_at ⊓ y_iff).ex

lemma realize_atLevelFormula {M : Type} (E : M → M → Prop) (n : ℕ) (x : M) :
    letI : lang.Structure M := membershipStructure E
    (atLevelFormula n).Realize (fun _ => x) ↔ atLevel E n x := by
  letI : lang.Structure M := membershipStructure E
  induction n generalizing x with
  | zero =>
    simp [atLevelFormula, atLevel, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_not, realize_memBF, bvar, fvar, Term.realize_var, Fin.snoc]
  | succ n ih =>
    simp only [atLevelFormula, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_relabel_to_formula, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, BoundedFormula.realize_imp, realize_memBF,
      bvar, fvar, Term.realize_var]
    refine exists_congr (fun z => and_congr ?_ (forall_congr' (fun y => ?_)))
    · have hsub : (Sum.elim (fun _ : Fin 1 => x) (Fin.snoc default z) ∘
          fun _ : Fin 1 => (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)) = fun _ => z := by
        ext i; simp [Fin.snoc]
      rw [hsub]
      exact ih z
    · simp [Fin.snoc]

def ax1Sentence : lang.Sentence :=
  let extBody : lang.BoundedFormula Empty 2 :=
    ((memBF (bvar 2) (bvar 0)).iff (memBF (bvar 2) (bvar 1))).all.imp
      (BoundedFormula.equal (bvar 0) (bvar 1))
  extBody.all.all

lemma realize_ax1Sentence {M : Type} (E : M → M → Prop) :
    letI : lang.Structure M := membershipStructure E
    M ⊨ ax1Sentence ↔ ∀ x y : M, (∀ z : M, E z x ↔ E z y) → x = y := by
  letI : lang.Structure M := membershipStructure E
  simp [ax1Sentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.Realize,
    realize_memBF, bvar, Term.realize_var, Fin.snoc]

def relabelNatK (m k : ℕ) (hm : m ≤ k) (aVar bVar : Fin k) : ℕ → Empty ⊕ Fin k
  | 0 => Sum.inr aVar
  | 1 => Sum.inr bVar
  | j + 2 => Sum.inr (if hj : j < m then ⟨j, lt_of_lt_of_le hj hm⟩ else aVar)

lemma relabelNatK_eqOn_args {m k : ℕ} (hm : m ≤ k) {aVar bVar : Fin k}
    {M : Type} (xs : Fin m → M) (ys : Fin k → M) (a b : M)
    (hxs : ∀ j (hj : j < m), ys ⟨j, lt_of_lt_of_le hj hm⟩ = xs ⟨j, hj⟩)
    (ha : ys aVar = a) (hb : ys bVar = b)
    (v_empty : Empty → M) (v : ℕ → M)
    (hv : ∀ j (hj : j < m), xs ⟨j, hj⟩ = v j)
    (ψ : lang.Formula ℕ) (hm_sup : ψ.freeVarFinset.sup id ≤ m) :
    ∀ i ∈ ψ.freeVarFinset,
      (Sum.elim v_empty ys ∘ relabelNatK m k hm aVar bVar) i = args a b v i := by
  intro i hi
  have hle : i ≤ m := le_trans (Finset.le_sup (f := id) hi) hm_sup
  rcases i with _ | _ | j
  · simp [relabelNatK, args, ha]
  · simp [relabelNatK, args, hb]
  · have hj : j < m := by omega
    simp [relabelNatK, args, hj, hxs j hj, hv j hj]

def ax2Sentence (n : ℕ) (φ : lang.Formula ℕ) : lang.Sentence :=
  let m := φ.freeVarFinset.sup id
  let xVar : Fin (m + 3) := ⟨m, by omega⟩
  let sVar : Fin (m + 3) := ⟨m + 1, by omega⟩
  let yVar : Fin (m + 3) := ⟨m + 2, by omega⟩
  let xAt : lang.BoundedFormula Empty (m + 2) :=
    BoundedFormula.relabel
      (fun _ => (Sum.inr ⟨m, by omega⟩ : Empty ⊕ Fin (m + 2))) (atLevelFormula n)
  let phiRel : lang.BoundedFormula Empty (m + 3) :=
    BoundedFormula.relabel (relabelNatK m (m + 3) (by omega) yVar xVar) φ
  let sSpec : lang.BoundedFormula Empty (m + 2) :=
    ((memBF (bvar yVar) (bvar sVar)).iff ((memBF (bvar yVar) (bvar xVar)) ⊓ phiRel)).all
  (xAt ⊓ sSpec).ex.ex.alls

lemma realize_ax2Sentence {M : Type} [Nonempty M] (E : M → M → Prop)
    (n : ℕ) (φ : lang.Formula ℕ) :
    letI : lang.Structure M := membershipStructure E
    M ⊨ ax2Sentence n φ ↔
      ∀ v : ℕ → M, ∃ x s : M, atLevel E n x ∧
        (∀ y : M, E y s ↔ E y x ∧ φ.Realize (args y x v)) := by
  letI : lang.Structure M := membershipStructure E
  dsimp [ax2Sentence]
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, realize_relabel_to_formula, realize_memBF,
    bvar, Term.realize_var, Sum.elim_inr]
  set m := (BoundedFormula.freeVarFinset φ).sup id
  constructor
  · intro h v
    obtain ⟨x, s, hx, hs⟩ := h (fun k : Fin m => v k.val)
    refine ⟨x, s, ?_, fun y => ?_⟩
    · have hxs : (Sum.elim (default : Empty → M)
          (Fin.snoc (Fin.snoc (fun k : Fin m => v k.val) x) s) ∘
          fun _ : Fin 1 => (Sum.inr ⟨m, by omega⟩ : Empty ⊕ Fin (m + 2))) =
          (fun _ : Fin 1 => x) := by
        ext i; exact snoc2_0 _ x s _
      rw [hxs] at hx
      exact (realize_atLevelFormula E n x).mp hx
    · have hsy := hs y
      have h_eqOn := relabelNatK_eqOn_args (m := m) (k := m + 3) (by omega)
        (aVar := ⟨m + 2, by omega⟩) (bVar := ⟨m, by omega⟩)
        (fun k : Fin m => v k.val)
        (Fin.snoc (Fin.snoc (Fin.snoc (fun k : Fin m => v k.val) x) s) y) y x
        (fun j hj => snoc3_lt _ x s y j _ hj) (snoc3_2 _ x s y _) (snoc3_0 _ x s y _)
        default v (fun _ _ => rfl) φ le_rfl
      have hphi_iff := formula_realize_eq_of_eqOn φ h_eqOn
      rw [snoc3_2 _ x s y _, snoc3_1 _ x s y _, snoc3_0 _ x s y _, hphi_iff] at hsy
      exact hsy
  · intro h xs
    let v : ℕ → M := fun k => if hk : k < m then xs ⟨k, hk⟩ else Classical.arbitrary M
    obtain ⟨x, s, hx, hs⟩ := h v
    refine ⟨x, s, ?_, fun y => ?_⟩
    · have hx' := (realize_atLevelFormula E n x).mpr hx
      have hxs : (Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc xs x) s) ∘
          fun _ : Fin 1 => (Sum.inr ⟨m, by omega⟩ : Empty ⊕ Fin (m + 2))) =
          (fun _ : Fin 1 => x) := by
        ext i; exact snoc2_0 _ x s _
      rwa [hxs]
    · have h_eqOn := relabelNatK_eqOn_args (m := m) (k := m + 3) (by omega)
        (aVar := ⟨m + 2, by omega⟩) (bVar := ⟨m, by omega⟩)
        xs (Fin.snoc (Fin.snoc (Fin.snoc xs x) s) y) y x
        (fun j hj => snoc3_lt _ x s y j _ hj) (snoc3_2 _ x s y _) (snoc3_0 _ x s y _)
        default v (fun j hj => by simp [v, hj]) φ le_rfl
      have hphi_iff := formula_realize_eq_of_eqOn φ h_eqOn
      rw [snoc3_2 _ x s y _, snoc3_1 _ x s y _, snoc3_0 _ x s y _, hphi_iff]
      exact hs y

def ax3Sentence (φ : lang.Formula (Fin 1)) (ψ : lang.Formula ℕ) : lang.Sentence :=
  let m := ψ.freeVarFinset.sup id
  let a1 : Fin (m + 1) := ⟨m, by omega⟩
  let h1 : lang.BoundedFormula Empty m :=
    (BoundedFormula.relabel (relabelNatK m (m + 1) (by omega) a1 a1) ψ).not.all
  let a3 : Fin (m + 3) := ⟨m, by omega⟩
  let b3 : Fin (m + 3) := ⟨m + 1, by omega⟩
  let c3 : Fin (m + 3) := ⟨m + 2, by omega⟩
  let h2 : lang.BoundedFormula Empty m :=
    ((BoundedFormula.relabel (relabelNatK m (m + 3) (by omega) a3 b3) ψ).imp
      ((BoundedFormula.relabel (relabelNatK m (m + 3) (by omega) b3 c3) ψ).imp
        (BoundedFormula.relabel (relabelNatK m (m + 3) (by omega) a3 c3) ψ))).all.all.all
  let pa : lang.BoundedFormula Empty (m + 1) :=
    BoundedFormula.relabel (fun _ => (Sum.inr ⟨m, by omega⟩ : Empty ⊕ Fin (m + 1))) φ
  let pb : lang.BoundedFormula Empty (m + 2) :=
    BoundedFormula.relabel (fun _ => (Sum.inr ⟨m + 1, by omega⟩ : Empty ⊕ Fin (m + 2))) φ
  let rab : lang.BoundedFormula Empty (m + 2) :=
    BoundedFormula.relabel (relabelNatK m (m + 2) (by omega) ⟨m, by omega⟩ ⟨m + 1, by omega⟩) ψ
  let h3 : lang.BoundedFormula Empty m :=
    (pa.imp (pb ⊓ rab).ex).all
  let x2 : Fin (m + 2) := ⟨m, by omega⟩
  let y2 : Fin (m + 2) := ⟨m + 1, by omega⟩
  let py : lang.BoundedFormula Empty (m + 2) :=
    BoundedFormula.relabel (fun _ => Sum.inr y2) φ
  let concl : lang.BoundedFormula Empty m :=
    ((memBF (bvar y2) (bvar x2)).iff (py ⊓ (BoundedFormula.equal (bvar y2) (bvar x2)).not)).all.ex
  (((h1 ⊓ h2) ⊓ h3).imp concl).alls

lemma realize_ax3Sentence {M : Type} [Nonempty M] (E : M → M → Prop)
    (φ : lang.Formula (Fin 1)) (ψ : lang.Formula ℕ) :
    letI : lang.Structure M := membershipStructure E
    M ⊨ ax3Sentence φ ψ ↔
      ∀ v : ℕ → M,
        let P : M → Prop := fun y => φ.Realize (fun _ => y)
        let R : M → M → Prop := fun a b => ψ.Realize (args a b v)
        (∀ a, ¬ R a a) →
        (∀ a b c, R a b → R b c → R a c) →
        (∀ a, P a → ∃ b, P b ∧ R a b) →
        ∃ x, ∀ y, E y x ↔ P y ∧ y ≠ x := by
  letI : lang.Structure M := membershipStructure E
  dsimp [ax3Sentence]
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    realize_relabel_to_formula, realize_memBF, bvar, Term.realize_var, Sum.elim_inr]
  set m := (BoundedFormula.freeVarFinset ψ).sup id
  have hphi_snoc1 : ∀ (xs : Fin m → M) (a : M),
      (Sum.elim (default : Empty → M) (Fin.snoc xs a) ∘
        fun _ : Fin 1 => (Sum.inr ⟨m, by omega⟩ : Empty ⊕ Fin (m + 1))) = fun _ => a := by
    intro xs a; ext; exact snoc1_0 _ a _
  have hphi_snoc2 : ∀ (xs : Fin m → M) (a b : M),
      (Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc xs a) b) ∘
        fun _ : Fin 1 => (Sum.inr ⟨m + 1, by omega⟩ : Empty ⊕ Fin (m + 2))) = fun _ => b := by
    intro xs a b; ext; exact snoc2_1 _ a b _
  constructor
  · intro h v h1 h2 h3
    let xs : Fin m → M := fun k => v k.val
    have hxs := h xs
    have h1' : ∀ a : M, ¬ ψ.Realize (Sum.elim (default : Empty → M) (Fin.snoc xs a) ∘
        relabelNatK m (m + 1) (by omega) ⟨m, by omega⟩ ⟨m, by omega⟩) := by
      intro a
      rw [formula_realize_eq_of_eqOn ψ (relabelNatK_eqOn_args (by omega) xs (Fin.snoc xs a) a a
        (fun j hj => snoc1_lt _ a j _ hj) (snoc1_0 _ a _) (snoc1_0 _ a _)
        default v (fun _ _ => rfl) ψ le_rfl)]
      exact h1 a
    have h2' : ∀ a b c : M,
        ψ.Realize (Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) ∘
          relabelNatK m (m + 3) (by omega) ⟨m, by omega⟩ ⟨m + 1, by omega⟩) →
        ψ.Realize (Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) ∘
          relabelNatK m (m + 3) (by omega) ⟨m + 1, by omega⟩ ⟨m + 2, by omega⟩) →
        ψ.Realize (Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) ∘
          relabelNatK m (m + 3) (by omega) ⟨m, by omega⟩ ⟨m + 2, by omega⟩) := by
      intro a b c hab hbc
      rw [formula_realize_eq_of_eqOn ψ (relabelNatK_eqOn_args (by omega) xs _ a b
        (fun j hj => snoc3_lt _ a b c j _ hj) (snoc3_0 _ a b c _) (snoc3_1 _ a b c _)
        default v (fun _ _ => rfl) ψ le_rfl)] at hab
      rw [formula_realize_eq_of_eqOn ψ (relabelNatK_eqOn_args (by omega) xs _ b c
        (fun j hj => snoc3_lt _ a b c j _ hj) (snoc3_1 _ a b c _) (snoc3_2 _ a b c _)
        default v (fun _ _ => rfl) ψ le_rfl)] at hbc
      rw [formula_realize_eq_of_eqOn ψ (relabelNatK_eqOn_args (by omega) xs _ a c
        (fun j hj => snoc3_lt _ a b c j _ hj) (snoc3_0 _ a b c _) (snoc3_2 _ a b c _)
        default v (fun _ _ => rfl) ψ le_rfl)]
      exact h2 a b c hab hbc
    have h3' : ∀ a : M,
        φ.Realize (Sum.elim (default : Empty → M) (Fin.snoc xs a) ∘
          fun _ => (Sum.inr ⟨m, by omega⟩ : Empty ⊕ Fin (m + 1))) →
        ∃ b : M,
          φ.Realize (Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc xs a) b) ∘
            fun _ => (Sum.inr ⟨m + 1, by omega⟩ : Empty ⊕ Fin (m + 2))) ∧
          ψ.Realize (Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc xs a) b) ∘
            relabelNatK m (m + 2) (by omega) ⟨m, by omega⟩ ⟨m + 1, by omega⟩) := by
      intro a ha
      rw [hphi_snoc1] at ha
      obtain ⟨b, hb, hrab⟩ := h3 a ha
      refine ⟨b, ?_, ?_⟩
      · rw [hphi_snoc2]; exact hb
      · rw [formula_realize_eq_of_eqOn ψ (relabelNatK_eqOn_args (by omega) xs _ a b
          (fun j hj => snoc2_lt _ a b j _ hj) (snoc2_0 _ a b _) (snoc2_1 _ a b _)
          default v (fun _ _ => rfl) ψ le_rfl)]
        exact hrab
    obtain ⟨x, hx⟩ := hxs ⟨⟨h1', h2'⟩, h3'⟩
    refine ⟨x, fun y => ?_⟩
    have hxy := hx y
    rw [hphi_snoc2] at hxy
    simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr] at hxy
    rw [snoc2_1 _ x y _, snoc2_0 _ x y _] at hxy
    exact hxy
  · intro h xs ⟨⟨h1, h2⟩, h3⟩
    let v : ℕ → M := fun k => if hk : k < m then xs ⟨k, hk⟩ else Classical.arbitrary M
    have hv : ∀ j (hj : j < m), xs ⟨j, hj⟩ = v j := fun j hj => by simp [v, hj]
    have h1' : ∀ a, ¬ ψ.Realize (args a a v) := by
      intro a
      rw [← formula_realize_eq_of_eqOn ψ (relabelNatK_eqOn_args (m := m) (k := m + 1) (by omega)
        (aVar := ⟨m, by omega⟩) (bVar := ⟨m, by omega⟩) xs (Fin.snoc xs a) a a
        (fun j hj => snoc1_lt _ a j _ hj) (snoc1_0 _ a _) (snoc1_0 _ a _) default v hv ψ le_rfl)]
      exact h1 a
    have h2' : ∀ a b c, ψ.Realize (args a b v) → ψ.Realize (args b c v) →
        ψ.Realize (args a c v) := by
      intro a b c hab hbc
      rw [← formula_realize_eq_of_eqOn ψ (relabelNatK_eqOn_args (m := m) (k := m + 3) (by omega)
        (aVar := ⟨m, by omega⟩) (bVar := ⟨m + 1, by omega⟩) xs
        (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) a b
        (fun j hj => snoc3_lt _ a b c j _ hj) (snoc3_0 _ a b c _) (snoc3_1 _ a b c _)
        default v hv ψ le_rfl)] at hab
      rw [← formula_realize_eq_of_eqOn ψ (relabelNatK_eqOn_args (m := m) (k := m + 3) (by omega)
        (aVar := ⟨m + 1, by omega⟩) (bVar := ⟨m + 2, by omega⟩) xs
        (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) b c
        (fun j hj => snoc3_lt _ a b c j _ hj) (snoc3_1 _ a b c _) (snoc3_2 _ a b c _)
        default v hv ψ le_rfl)] at hbc
      rw [← formula_realize_eq_of_eqOn ψ (relabelNatK_eqOn_args (m := m) (k := m + 3) (by omega)
        (aVar := ⟨m, by omega⟩) (bVar := ⟨m + 2, by omega⟩) xs
        (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) a c
        (fun j hj => snoc3_lt _ a b c j _ hj) (snoc3_0 _ a b c _) (snoc3_2 _ a b c _)
        default v hv ψ le_rfl)]
      exact h2 a b c hab hbc
    have h3' : ∀ a, φ.Realize (fun _ => a) →
        ∃ b, φ.Realize (fun _ => b) ∧ ψ.Realize (args a b v) := by
      intro a ha
      rw [← hphi_snoc1 xs a] at ha
      obtain ⟨b, hb, hrab⟩ := h3 a ha
      rw [hphi_snoc2] at hb
      refine ⟨b, hb, ?_⟩
      rw [← formula_realize_eq_of_eqOn ψ (relabelNatK_eqOn_args (m := m) (k := m + 2) (by omega)
        (aVar := ⟨m, by omega⟩) (bVar := ⟨m + 1, by omega⟩) xs
        (Fin.snoc (Fin.snoc xs a) b) a b
        (fun j hj => snoc2_lt _ a b j _ hj) (snoc2_0 _ a b _) (snoc2_1 _ a b _)
        default v hv ψ le_rfl)]
      exact hrab
    obtain ⟨x, hx⟩ := h v h1' h2' h3'
    refine ⟨x, fun y => ?_⟩
    have hxy := hx y
    rw [hphi_snoc2]
    simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr]
    rw [snoc2_1 _ x y _, snoc2_0 _ x y _]
    exact hxy

def constructionTheory : lang.Theory :=
  {s | s = ax1Sentence ∨
    (∃ n φ, s = ax2Sentence n φ) ∨
    (∃ φ ψ, s = ax3Sentence φ ψ)}

lemma finModel_models (N : ℕ) (s : lang.Sentence) (hs : s ∈ constructionTheory)
    (hs_bound : ∀ n φ, s = ax2Sentence n φ → n ≤ N) :
    letI : lang.Structure (Fin (vBound (N + 1))) := membershipStructure (EFin N)
    Fin (vBound (N + 1)) ⊨ s := by
  letI : lang.Structure (Fin (vBound (N + 1))) := membershipStructure (EFin N)
  haveI : Nonempty (Fin (vBound (N + 1))) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  rcases hs with rfl | ⟨n, φ, rfl⟩ | ⟨φ, ψ, rfl⟩
  · rw [realize_ax1Sentence (EFin N)]
    exact EFin_ext N
  · rw [realize_ax2Sentence (EFin N) n φ]
    intro v
    have hn : n ≤ N := hs_bound n φ rfl
    exact ⟨_, EFin_sep N n hn (fun y =>
      φ.Realize (args y ⟨2 ^ vBound n - 1, two_pow_sub_one_lt_vBound hn⟩ v))⟩
  · rw [realize_ax3Sentence (EFin N) φ ψ]
    intro v P R h1 h2 h3
    have h_empty := finite_empty_of_serial_strictOrder P R h1 h2 h3
    refine ⟨⟨0, Nat.two_pow_pos _⟩, fun y => ?_⟩
    simp [EFin, h_empty y]

lemma constructionTheory_isSatisfiable : constructionTheory.IsSatisfiable := by
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro T0 hT0
  classical
  let nOf : lang.Sentence → ℕ := fun s =>
    if h : ∃ n φ, s = ax2Sentence n φ then Classical.choose h else 0
  let N := T0.sup nOf
  letI : lang.Structure (Fin (vBound (N + 1))) := membershipStructure (EFin N)
  haveI : Nonempty (Fin (vBound (N + 1))) := ⟨⟨0, Nat.two_pow_pos _⟩⟩
  have hMod : Fin (vBound (N + 1)) ⊨ (T0 : lang.Theory) := by
    refine ⟨fun s hs => ?_⟩
    have hsT : s ∈ constructionTheory := hT0 hs
    by_cases h2 : ∃ n φ, s = ax2Sentence n φ
    · obtain ⟨φ, hEq⟩ := Classical.choose_spec h2
      have hle : Classical.choose h2 ≤ N := by
        have hmem : nOf s ≤ T0.sup nOf := Finset.le_sup hs
        simpa [nOf, h2] using hmem
      rw [hEq, realize_ax2Sentence (EFin N)]
      intro v
      exact ⟨_, EFin_sep N (Classical.choose h2) hle (fun y =>
        φ.Realize (args y ⟨2 ^ vBound (Classical.choose h2) - 1,
          two_pow_sub_one_lt_vBound hle⟩ v))⟩
    · exact finModel_models N s hsT (fun n φ hEq => absurd ⟨n, φ, hEq⟩ h2)
  exact Theory.Model.isSatisfiable (Fin (vBound (N + 1)))

theorem main_proof : ¬ Inconsistent := by
  intro hInc
  apply hInc
  obtain ⟨M⟩ := constructionTheory_isSatisfiable
  have hne : Nonempty M := inferInstance
  let S : lang.Structure M := M.struc
  let E : M → M → Prop := fun a b => S.RelMap MemRel.mem ![a, b]
  have hS : membershipStructure E = S := structure_eq_membershipStructure S
  refine ⟨M, E, hne, ?_⟩
  have h1 : @Sentence.Realize lang M S ax1Sentence :=
    Theory.realize_sentence_of_mem constructionTheory (Or.inl rfl)
  have h2 : ∀ n φ, @Sentence.Realize lang M S (ax2Sentence n φ) := fun n φ =>
    Theory.realize_sentence_of_mem constructionTheory (Or.inr (Or.inl ⟨n, φ, rfl⟩))
  have h3 : ∀ φ ψ, @Sentence.Realize lang M S (ax3Sentence φ ψ) := fun φ ψ =>
    Theory.realize_sentence_of_mem constructionTheory (Or.inr (Or.inr ⟨φ, ψ, rfl⟩))
  rw [← hS] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · exact (realize_ax1Sentence E).mp h1
  · intro n φ
    exact (realize_ax2Sentence E n φ).mp (h2 n φ)
  · intro φ ψ
    exact (realize_ax3Sentence E φ ψ).mp (h3 φ ψ)

end OMA.P_mo_492009

theorem OMA.solution : type_of% @OMA.S_mo_492009.main :=
  OMA.P_mo_492009.main_proof
