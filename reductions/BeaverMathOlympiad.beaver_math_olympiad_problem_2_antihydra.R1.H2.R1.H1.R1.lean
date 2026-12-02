import OMAReductions.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1

/-!
# Reduction of `H1`: even-parity density vs. mod-8 residue-6 density

Eliminates the universally quantified sequence `a` via `Nat.iterate` and decomposes the
even-parity count over `List.range (n - 2)` into the three disjoint residue classes
`a i % 4 = 0`, `a i % 8 = 2`, and `a i % 8 = 6`:
* `H1`: at least `5 / 12` of the indices `i < n - 2` have `a i` even.
* `H2`: at most `1 / 6` of the indices `i < n - 2` have `a i % 8 = 6`.
Together these give `count(a i % 4 = 0) + count(a i % 8 = 2) ≥ n / 4`.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1_H1_R1

private theorem iterate_succ_right (f : Nat → Nat) (k x : Nat) :
    Nat.iterate f (k + 1) x = f (Nat.iterate f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ m ih => exact ih (f x)

private theorem antihydra_unique {a : Nat → Nat} (a₀ : a 0 = 8)
    (ha : ∀ n : Nat, a (n + 1) = 3 * a n / 2) (i : Nat) :
    a i = Nat.iterate (fun x => 3 * x / 2) i 8 := by
  induction i with
  | zero => exact a₀
  | succ k ih => rw [ha k, ih, iterate_succ_right]

private theorem count_range_succ (p : Nat → Bool) (m : Nat) :
    (List.range (m + 1)).countP p = (List.range m).countP p + (if p m then 1 else 0) := by
  rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]

private theorem countP_mono (p : Nat → Bool) {m n : Nat} (h : m ≤ n) :
    (List.range m).countP p ≤ (List.range n).countP p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, count_range_succ]
    omega

private theorem countP_even_split (f : Nat → Nat) (m : Nat) :
    (List.range m).countP (fun i => f i % 2 == 0) =
      (List.range m).countP (fun i => f i % 4 == 0) +
      (List.range m).countP (fun i => f i % 8 == 2) +
      (List.range m).countP (fun i => f i % 8 == 6) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [count_range_succ, count_range_succ, count_range_succ, count_range_succ, ih]
    simp only [beq_iff_eq]
    by_cases h2 : f k % 2 = 0 <;> by_cases h4 : f k % 4 = 0 <;>
      by_cases h82 : f k % 8 = 2 <;> by_cases h86 : f k % 8 = 6 <;>
      simp [h2, h4, h82, h86] <;> omega

private theorem countP_congr_fun {f g : Nat → Bool} (m : Nat) (h : ∀ i : Nat, f i = g i) :
    (List.range m).countP f = (List.range m).countP g := by
  rw [funext h]

/-- At least `5 / 12` of the first `n - 2` Antihydra terms are even for `n > 100000`. -/
def H1 : Prop :=
  ∀ n : Nat, 100000 < n →
    5 * n ≤ 12 * (List.range (n - 2)).countP
      (fun i => Nat.iterate (fun x => 3 * x / 2) i 8 % 2 == 0)

/-- At most `1 / 6` of the first `n - 2` Antihydra terms satisfy `x % 8 = 6` for `n > 100000`. -/
def H2 : Prop :=
  ∀ n : Nat, 100000 < n →
    6 * (List.range (n - 2)).countP
      (fun i => Nat.iterate (fun x => 3 * x / 2) i 8 % 8 == 6) ≤ n

theorem main :
    H1 → H2 → OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1.H1 := by
  intro hEven hBad a a₀ ha n hn
  have hU : ∀ i : Nat, a i = Nat.iterate (fun x => 3 * x / 2) i 8 := antihydra_unique a₀ ha
  have h1 := hEven n hn
  have h2 := hBad n hn
  have hSplit := countP_even_split (fun i => Nat.iterate (fun x => 3 * x / 2) i 8) (n - 2)
  have hP_eq :
      (List.range (n - 1)).countP (fun i => a i % 4 == 0) =
      (List.range (n - 1)).countP (fun i => Nat.iterate (fun x => 3 * x / 2) i 8 % 4 == 0) :=
    countP_congr_fun (n - 1) (fun i => by rw [hU i])
  have hS_eq :
      (List.range (n - 2)).countP (fun i => a i % 8 == 2) =
      (List.range (n - 2)).countP (fun i => Nat.iterate (fun x => 3 * x / 2) i 8 % 8 == 2) :=
    countP_congr_fun (n - 2) (fun i => by rw [hU i])
  have hMono :
      (List.range (n - 2)).countP (fun i => Nat.iterate (fun x => 3 * x / 2) i 8 % 4 == 0) ≤
      (List.range (n - 1)).countP (fun i => Nat.iterate (fun x => 3 * x / 2) i 8 % 4 == 0) :=
    countP_mono _ (by omega)
  rw [hP_eq, hS_eq]
  omega

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_2_antihydra_R1_H2_R1_H1_R1
