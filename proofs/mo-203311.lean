import OMAStatements.S_mo_203311

-- Problem: Edge-disjoint path-systems in infinite digraphs
-- Upstream: formal-conjectures statements/mo-203311.lean:0 (declaration OMA.S_mo_203311.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Proof_mo_203311

open OMA.S_mo_203311

lemma reflTransGen_last {V : Type*} {r : V → V → Prop} {a b : V}
    (h : Relation.ReflTransGen r a b) (hab : a ≠ b) :
    ∃ y, Relation.ReflTransGen r a y ∧ r y b := by
  induction h with
  | refl => exact False.elim (hab rfl)
  | tail h' hstep _ => exact ⟨_, h', hstep⟩

lemma reflTransGen_cut {V : Type*} {r : V → V → Prop} {a b : V} {S : Set V}
    (h : Relation.ReflTransGen r a b) (ha : a ∉ S) (hb : b ∈ S) :
    ∃ u v, r u v ∧ u ∉ S ∧ v ∈ S := by
  induction h with
  | refl => exact False.elim (ha hb)
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ S
    · exact ih hc
    · exact ⟨c, d, hcd, hc, hb⟩

section Walks

variable {V : Type*}

def edges : List V → List (V × V)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: edges (b :: t)

lemma edges_append_singleton (l : List V) (hne : l ≠ []) (d : V) :
    edges (l ++ [d]) = edges l ++ [(l.getLast hne, d)] := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a t ih =>
    cases t with
    | nil => simp [edges]
    | cons b t' =>
      have hih := ih (List.cons_ne_nil b t')
      rw [List.cons_append] at hih
      simp only [List.cons_append, edges]
      rw [hih]
      simp [List.getLast_cons (List.cons_ne_nil b t')]

lemma edges_length_add_one (l : List V) (hne : l ≠ []) :
    (edges l).length + 1 = l.length := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a t ih =>
    cases t with
    | nil => simp [edges]
    | cons b t' =>
      have h := ih (List.cons_ne_nil b t')
      simp only [edges, List.length_cons] at h ⊢
      omega

lemma reflTransGen_of_edges {r : V → V → Prop} {l : List V} (hne : l ≠ [])
    (hchain : ∀ e ∈ edges l, r e.1 e.2) :
    Relation.ReflTransGen r (l.head hne) (l.getLast hne) := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a t ih =>
    cases t with
    | nil => exact Relation.ReflTransGen.refl
    | cons b t' =>
      have htne : b :: t' ≠ [] := List.cons_ne_nil b t'
      have hab : r a b := hchain (a, b) (by simp [edges])
      have hrest := ih htne (fun e he => hchain e (by simp [edges, he]))
      simp only [List.head_cons, List.getLast_cons htne] at hrest ⊢
      exact Relation.ReflTransGen.head hab hrest

lemma reflTransGen_walk {r : V → V → Prop} {a b : V}
    (h : Relation.ReflTransGen r a b) :
    ∃ l : List V, ∃ hne : l ≠ [], l.head hne = a ∧ l.getLast hne = b ∧
      ∀ e ∈ edges l, r e.1 e.2 := by
  induction h with
  | refl => exact ⟨[a], List.cons_ne_nil a [], rfl, rfl, fun _ hmem => by simp [edges] at hmem⟩
  | @tail c d _ hcd ih =>
    rcases ih with ⟨l, hne, hhead, hlast, hchain⟩
    refine ⟨l ++ [d], List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil d []), ?_, ?_, ?_⟩
    · cases l with
      | nil => exact False.elim (hne rfl)
      | cons x xs => simpa using hhead
    · simp
    · intro e he
      rw [edges_append_singleton l hne d, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hchain e he
      · simpa [hlast] using hcd

def dropUntil [DecidableEq V] (a : V) : List V → List V
  | [] => []
  | x :: xs => if x = a then x :: xs else dropUntil a xs

lemma dropUntil_spec [DecidableEq V] {a : V} {l : List V} (ha : a ∈ l) :
    ∃ p : List V, p ++ dropUntil a l = l ∧
      ∃ hne : dropUntil a l ≠ [], (dropUntil a l).head hne = a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [dropUntil]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      exact ⟨[], rfl, List.cons_ne_nil x xs, rfl⟩
    · simp only [hxa, ↓reduceIte]
      have haxs : a ∈ xs := by
        simpa [Ne.symm hxa] using ha
      rcases ih haxs with ⟨p, hp, hne, hhead⟩
      exact ⟨x :: p, by simp [hp], hne, hhead⟩

lemma edges_append_suffix {p q : List V} (hq : q ≠ []) :
    ∀ e ∈ edges q, e ∈ edges (p ++ q) := by
  induction p with
  | nil => intro e he; exact he
  | cons x xs ih =>
    intro e he
    have hne : xs ++ q ≠ [] := List.append_ne_nil_of_right_ne_nil xs hq
    cases hxq : xs ++ q with
    | nil => exact False.elim (hne hxq)
    | cons y ys =>
      change e ∈ edges (x :: (xs ++ q))
      rw [hxq, edges]
      right
      rw [← hxq]
      exact ih e he

lemma getLast_append_right {p q : List V} (hq : q ≠ []) :
    (p ++ q).getLast (List.append_ne_nil_of_right_ne_nil p hq) = q.getLast hq := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append]
    rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil xs hq)]
    exact ih

lemma dedup_walk [DecidableEq V] {r : V → V → Prop} {l : List V}
    (hne : l ≠ []) (hchain : ∀ e ∈ edges l, r e.1 e.2) :
    ∃ l' : List V, ∃ hne' : l' ≠ [], l'.Nodup ∧
      l'.head hne' = l.head hne ∧ l'.getLast hne' = l.getLast hne ∧
      ∀ e ∈ edges l', r e.1 e.2 := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a t ih =>
    cases t with
    | nil =>
      exact ⟨[a], List.cons_ne_nil a [], List.nodup_singleton a, rfl, rfl,
        fun _ hm => by simp [edges] at hm⟩
    | cons b t' =>
      have htne : b :: t' ≠ [] := List.cons_ne_nil b t'
      have hct : ∀ e ∈ edges (b :: t'), r e.1 e.2 := fun e he => hchain e (by simp [edges, he])
      rcases ih htne hct with ⟨l', hne', hnodup', hhead', hlast', hchain'⟩
      have hab : r a b := hchain (a, b) (by simp [edges])
      by_cases ha : a ∈ l'
      · rcases dropUntil_spec ha with ⟨p, hp, hne_d, hhead_d⟩
        refine ⟨dropUntil a l', hne_d, ?_, ?_, ?_, ?_⟩
        · rw [← hp] at hnodup'
          exact hnodup'.of_append_right
        · simpa using hhead_d
        · have h1 := getLast_append_right (p := p) hne_d
          simp_rw [hp] at h1
          rw [← h1, hlast', List.getLast_cons htne]
        · intro e he
          apply hchain'
          rw [← hp]
          exact edges_append_suffix hne_d e he
      · refine ⟨a :: l', List.cons_ne_nil a l', List.nodup_cons.mpr ⟨ha, hnodup'⟩, rfl, ?_, ?_⟩
        · rw [List.getLast_cons hne', hlast', List.getLast_cons htne]
        · intro e he
          cases hl' : l' with
          | nil => exact False.elim (hne' hl')
          | cons y ys =>
            rw [hl'] at he
            simp only [edges, List.mem_cons] at he
            rcases he with rfl | he
            · have hy : y = b := by
                have := hhead'
                simp only [hl', List.head_cons] at this
                exact this
              simpa [hy] using hab
            · apply hchain'
              simpa [hl'] using he

lemma reflTransGen_nodup_walk [DecidableEq V] {r : V → V → Prop} {a b : V}
    (h : Relation.ReflTransGen r a b) :
    ∃ l : List V, ∃ hne : l ≠ [], l.Nodup ∧ l.head hne = a ∧ l.getLast hne = b ∧
      ∀ e ∈ edges l, r e.1 e.2 := by
  rcases reflTransGen_walk h with ⟨l, hne, hhead, hlast, hchain⟩
  rcases dedup_walk hne hchain with ⟨l', hne', hnodup', hhead', hlast', hchain'⟩
  exact ⟨l', hne', hnodup', hhead'.trans hhead, hlast'.trans hlast, hchain'⟩

lemma edges_mem_fst_snd {l : List V} {e : V × V} (he : e ∈ edges l) :
    e.1 ∈ l ∧ e.2 ∈ l := by
  induction l with
  | nil => simp [edges] at he
  | cons a t ih =>
    cases t with
    | nil => simp [edges] at he
    | cons b t' =>
      simp only [edges, List.mem_cons] at he
      rcases he with rfl | he
      · simp
      · have := ih he
        exact ⟨List.mem_cons_of_mem a this.1, List.mem_cons_of_mem a this.2⟩

lemma edges_nodup {l : List V} (hn : l.Nodup) : (edges l).Nodup := by
  induction l with
  | nil => simp [edges]
  | cons a t ih =>
    cases t with
    | nil => simp [edges]
    | cons b t' =>
      rw [edges, List.nodup_cons]
      rw [List.nodup_cons] at hn
      refine ⟨?_, ih hn.2⟩
      intro hmem
      exact hn.1 (edges_mem_fst_snd hmem).1

lemma edges_fst_ne_getLast {l : List V} (hn : l.Nodup) (hne : l ≠ []) {e : V × V}
    (he : e ∈ edges l) : e.1 ≠ l.getLast hne := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a t ih =>
    cases t with
    | nil => simp [edges] at he
    | cons b t' =>
      rw [List.nodup_cons] at hn
      have htne : b :: t' ≠ [] := List.cons_ne_nil b t'
      rw [List.getLast_cons htne]
      simp only [edges, List.mem_cons] at he
      rcases he with rfl | he
      · intro h
        dsimp only at h
        exact hn.1 (h ▸ List.getLast_mem htne)
      · exact ih hn.2 htne he

def balance [DecidableEq V] (e : V × V) (v : V) : ℤ :=
  (if e.1 = v then 1 else 0) - (if e.2 = v then 1 else 0)

lemma sum_edges_balance [DecidableEq V] (l : List V) (hn : l.Nodup) (hne : l ≠ []) (v : V) :
    ∑ e ∈ (edges l).toFinset, balance e v =
      (if l.head hne = v then (1 : ℤ) else 0) - (if l.getLast hne = v then 1 else 0) := by
  rw [List.sum_toFinset _ (edges_nodup hn)]
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a t ih =>
    cases t with
    | nil => by_cases ha : a = v <;> simp [edges, ha]
    | cons b t' =>
      have htne : b :: t' ≠ [] := List.cons_ne_nil b t'
      rw [List.nodup_cons] at hn
      have hsub := ih hn.2 htne
      simp only [edges, List.map_cons, List.sum_cons]
      rw [hsub]
      simp only [balance]
      have hhead_a : (a :: b :: t').head hne = a := rfl
      have hhead_b : (b :: t').head htne = b := rfl
      have hlast_eq : (a :: b :: t').getLast hne = (b :: t').getLast htne := List.getLast_cons htne
      by_cases ha : a = v <;> by_cases hl : (b :: t').getLast htne = v <;> by_cases hb : b = v <;>
        simp [ha, hl, hhead_a, hhead_b, hlast_eq] <;> simp [hb]

end Walks

section FiniteFlows

variable {V : Type*} {I : Type*} [DecidableEq V] [DecidableEq I]

def ValidFlow (A : Set (V × V)) (s : I → V) (x : V) (F : Finset (V × V)) (J : Finset I) : Prop :=
  (∀ e ∈ F, e ∈ A) ∧
  ∀ v : V, ∑ e ∈ F, balance e v =
    ((J.filter (fun j => s j = v)).card : ℤ) - (if v = x then (J.card : ℤ) else 0)

omit [DecidableEq I] in
lemma validFlow_empty (A : Set (V × V)) (s : I → V) (x : V) :
    ValidFlow A s x ∅ ∅ := by
  refine ⟨fun _ h => by simp at h, fun v => by simp⟩

lemma validFlow_augment [Fintype I] (A : Set (V × V)) (s : I → V) (x : V)
    (hCut : ∀ S : Set V, x ∈ S →
      ∃ g : { i : I // s i ∉ S } → V × V,
        Function.Injective g ∧ ∀ k, g k ∈ A ∧ (g k).1 ∉ S ∧ (g k).2 ∈ S)
    {F : Finset (V × V)} {J : Finset I} (hFJ : ValidFlow A s x F J)
    {i₀ : I} (hi₀ : i₀ ∉ J) :
    ∃ F', ValidFlow A s x F' (insert i₀ J) := by
  classical
  let step_res : V → V → Prop := fun u v => ((u, v) ∈ A ∧ (u, v) ∉ F) ∨ (v, u) ∈ F
  let T : Set V := { v : V | Relation.ReflTransGen step_res (s i₀) v }
  by_cases hxT : x ∈ T
  · rcases reflTransGen_nodup_walk hxT with ⟨l, hne, hnodup, hhead, hlast, hchain⟩
    let E_L : Finset (V × V) := (edges l).toFinset
    let F_fwd : Finset (V × V) := E_L.filter (fun e => e ∈ A ∧ e ∉ F)
    let F_bwd : Finset (V × V) := (E_L.filter (fun e => ¬ (e ∈ A ∧ e ∉ F))).image Prod.swap
    have hF_fwd_disj : Disjoint F_fwd F := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.mem_filter.mp he1).2.2 he2
    have hF_bwd_sub_F : F_bwd ⊆ F := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      have he'E : e' ∈ edges l := List.mem_toFinset.mp (Finset.mem_filter.mp he').1
      rcases hchain e' he'E with ⟨hA, hnotF⟩ | hswap
      · exact False.elim ((Finset.mem_filter.mp he').2 ⟨hA, hnotF⟩)
      · exact hswap
    have hF_fwd_disj_sdiff : Disjoint (F \ F_bwd) F_fwd := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact (Finset.disjoint_left.mp hF_fwd_disj) he2 (Finset.mem_sdiff.mp he1).1
    refine ⟨(F \ F_bwd) ∪ F_fwd, ?_, ?_⟩
    · intro e he
      rw [Finset.mem_union] at he
      rcases he with he | he
      · exact hFJ.1 e (Finset.mem_sdiff.mp he).1
      · exact (Finset.mem_filter.mp he).2.1
    · intro v
      rw [Finset.sum_union hF_fwd_disj_sdiff]
      have hsdiff : ∑ e ∈ F \ F_bwd, balance e v =
          ∑ e ∈ F, balance e v - ∑ e ∈ F_bwd, balance e v :=
        eq_sub_of_add_eq (Finset.sum_sdiff hF_bwd_sub_F)
      rw [hsdiff]
      have hbwd_sum : ∑ e ∈ F_bwd, balance e v =
          - ∑ e ∈ E_L.filter (fun e => ¬ (e ∈ A ∧ e ∉ F)), balance e v := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [balance, Prod.fst_swap, Prod.snd_swap]
          ring
        · intro a _ b _ hab
          exact Prod.swap_inj.mp hab
      rw [hbwd_sum]
      have hE_sum : ∑ e ∈ F_fwd, balance e v +
          ∑ e ∈ E_L.filter (fun e => ¬ (e ∈ A ∧ e ∉ F)), balance e v =
          ∑ e ∈ E_L, balance e v :=
        Finset.sum_filter_add_sum_filter_not E_L (fun e => e ∈ A ∧ e ∉ F) (fun e => balance e v)
      have hbal : ∑ e ∈ F, balance e v - (- ∑ e ∈ E_L.filter (fun e => ¬ (e ∈ A ∧ e ∉ F)), balance e v) +
          ∑ e ∈ F_fwd, balance e v =
          ∑ e ∈ F, balance e v + ∑ e ∈ E_L, balance e v := by
        linarith [hE_sum]
      rw [hbal, hFJ.2 v, sum_edges_balance l hnodup hne v, hhead, hlast]
      have hcard_ins : (insert i₀ J).card = J.card + 1 := Finset.card_insert_of_notMem hi₀
      have hfilt_ins : ((insert i₀ J).filter (fun j => s j = v)).card =
          (J.filter (fun j => s j = v)).card + (if s i₀ = v then 1 else 0) := by
        by_cases hsi : s i₀ = v
        · rw [Finset.filter_insert, if_pos hsi, Finset.card_insert_of_notMem, if_pos hsi]
          intro hmem
          exact hi₀ (Finset.mem_filter.mp hmem).1
        · rw [Finset.filter_insert, if_neg hsi, if_neg hsi, add_zero]
      rw [hcard_ins, hfilt_ins]
      push_cast
      simp only [eq_comm (a := x) (b := v)]
      split_ifs <;> ring
  · exfalso
    let S : Set V := Tᶜ
    have hxS : x ∈ S := hxT
    rcases hCut S hxS with ⟨g, hg_inj, hg_prop⟩
    let E_F : Finset (V × V) := F.filter (fun e => e.1 ∈ T ∧ e.2 ∉ T)
    have hg_in_EF : ∀ k : { i : I // s i ∉ S }, g k ∈ E_F := by
      intro k
      rcases hg_prop k with ⟨hA, h1, h2⟩
      have h1T : (g k).1 ∈ T := by simpa [S] using h1
      have h2T : (g k).2 ∉ T := h2
      have hF : g k ∈ F := by
        by_contra hnotF
        exact h2T (Relation.ReflTransGen.tail h1T (Or.inl ⟨hA, hnotF⟩))
      exact Finset.mem_filter.mpr ⟨hF, h1T, h2T⟩
    let f : { i : I // s i ∉ S } → E_F := fun k => ⟨g k, hg_in_EF k⟩
    have hf : Function.Injective f := fun k1 k2 h => hg_inj (congrArg Subtype.val h)
    have hcard_le : Fintype.card { i : I // s i ∉ S } ≤ E_F.card :=
      (Fintype.card_le_of_injective f hf).trans_eq (Fintype.card_coe E_F)
    let T₀ : Finset V := (F.image Prod.fst ∪ F.image Prod.snd ∪ J.image s).filter (fun v => v ∈ T)
    have hLHS : ∑ v ∈ T₀, ∑ e ∈ F, balance e v = (E_F.card : ℤ) := by
      rw [Finset.sum_comm]
      have hterm : ∀ e ∈ F, ∑ v ∈ T₀, balance e v = if (e.1 ∈ T ∧ e.2 ∉ T) then (1 : ℤ) else 0 := by
        intro e heF
        have h1mem : e.1 ∈ F.image Prod.fst ∪ F.image Prod.snd ∪ J.image s :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst heF))
        have h2mem : e.2 ∈ F.image Prod.fst ∪ F.image Prod.snd ∪ J.image s :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd heF))
        have hsum_v : ∑ v ∈ T₀, balance e v =
            (if e.1 ∈ T₀ then (1 : ℤ) else 0) - (if e.2 ∈ T₀ then 1 else 0) := by
          simp only [balance, Finset.sum_sub_distrib, Finset.sum_ite_eq]
        rw [hsum_v]
        have h1iff : e.1 ∈ T₀ ↔ e.1 ∈ T :=
          ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨h1mem, h⟩⟩
        have h2iff : e.2 ∈ T₀ ↔ e.2 ∈ T :=
          ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨h2mem, h⟩⟩
        simp only [h1iff, h2iff]
        by_cases h1 : e.1 ∈ T <;> by_cases h2 : e.2 ∈ T
        · simp [h1, h2]
        · simp [h1, h2]
        · exfalso
          exact h1 (Relation.ReflTransGen.tail h2 (Or.inr heF))
        · simp [h1, h2]
      rw [Finset.sum_congr rfl hterm, Finset.card_filter, Nat.cast_sum]
      simp
    have hRHS : ∑ v ∈ T₀, (((J.filter (fun j => s j = v)).card : ℤ) -
        (if v = x then (J.card : ℤ) else 0)) =
        ((J.filter (fun j => s j ∈ T)).card : ℤ) := by
      have hxT0 : x ∉ T₀ := fun hx => hxT (Finset.mem_filter.mp hx).2
      have hterm : ∀ v ∈ T₀,
          (((J.filter (fun j => s j = v)).card : ℤ) - (if v = x then (J.card : ℤ) else 0)) =
          ∑ j ∈ J, if s j = v then (1 : ℤ) else 0 := by
        intro v hv
        have hvx : v ≠ x := fun h => hxT0 (h ▸ hv)
        rw [if_neg hvx, sub_zero, Finset.card_filter, Nat.cast_sum]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hjterm : ∀ j ∈ J, ∑ v ∈ T₀, (if s j = v then (1 : ℤ) else 0) =
          if s j ∈ T then 1 else 0 := by
        intro j hjJ
        have hjmem : s j ∈ F.image Prod.fst ∪ F.image Prod.snd ∪ J.image s :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem s hjJ)
        have hjiff : s j ∈ T₀ ↔ s j ∈ T :=
          ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hjmem, h⟩⟩
        simp only [Finset.sum_ite_eq, hjiff]
      rw [Finset.sum_congr rfl hjterm, Finset.card_filter, Nat.cast_sum]
      simp
    have heq : E_F.card = (J.filter (fun j => s j ∈ T)).card := by
      have h1 : ∑ v ∈ T₀, ∑ e ∈ F, balance e v =
          ∑ v ∈ T₀, (((J.filter (fun j => s j = v)).card : ℤ) -
            (if v = x then (J.card : ℤ) else 0)) :=
        Finset.sum_congr rfl fun v _ => hFJ.2 v
      rw [hLHS, hRHS] at h1
      exact Int.ofNat.inj h1
    have hlt : (J.filter (fun j => s j ∈ T)).card < Fintype.card { i : I // s i ∉ S } := by
      have hsub : J.filter (fun j => s j ∈ T) ⊂ Finset.univ.filter (fun i : I => s i ∉ S) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun h => hi₀ (Finset.mem_filter.mp h).1⟩
          simpa [S, T] using (Relation.ReflTransGen.refl : Relation.ReflTransGen step_res (s i₀) (s i₀))
        · intro j hj
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, by simpa [S] using hj.2⟩
      rw [Fintype.card_subtype]
      exact Finset.card_lt_card hsub
    omega

lemma edges_mem_snd_getLast {V : Type*} (a b : V) (t : List V) :
    ∃ e ∈ edges (a :: b :: t), e.2 = (a :: b :: t).getLast (List.cons_ne_nil a (b :: t)) := by
  induction t generalizing a b with
  | nil => exact ⟨(a, b), by simp [edges], by simp⟩
  | cons c t' ih =>
    rcases ih b c with ⟨e, he, he2⟩
    refine ⟨e, List.mem_cons_of_mem (a, b) he, ?_⟩
    simpa [List.getLast_cons (List.cons_ne_nil b (c :: t'))] using he2

omit [DecidableEq I] in
lemma validFlow_out_edge {A : Set (V × V)} {s : I → V} {x : V} {F : Finset (V × V)} {J : Finset I}
    (hFJ : ValidFlow A s x F J) {j₀ : I} (hj₀ : j₀ ∈ J) (_hsx : s j₀ ≠ x)
    {l : List V} (hne : l ≠ []) (hhead : l.head hne = s j₀)
    (hsub : ∀ e ∈ edges l, e ∈ F) (hvx : l.getLast hne ≠ x) :
    ∃ w, (l.getLast hne, w) ∈ F := by
  let v := l.getLast hne
  by_contra hnone
  push Not at hnone
  have hzero : ∑ e ∈ F, (if e.1 = v then (1 : ℤ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e heF
    by_cases he1 : e.1 = v
    · exact False.elim (hnone e.2 (by dsimp only [v] at he1; rwa [← he1]))
    · simp [he1]
  have hsum_le : ∑ e ∈ F, balance e v ≤ 0 := by
    have hbal_eq : ∑ e ∈ F, balance e v =
        (∑ e ∈ F, if e.1 = v then (1 : ℤ) else 0) -
        (∑ e ∈ F, if e.2 = v then (1 : ℤ) else 0) := by
      simp only [balance, Finset.sum_sub_distrib]
    have : 0 ≤ ∑ e ∈ F, if e.2 = v then (1 : ℤ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    linarith
  have hbal_v := hFJ.2 v
  rw [if_neg hvx, sub_zero] at hbal_v
  by_cases hvs : v = s j₀
  · have hjmem : j₀ ∈ J.filter (fun j => s j = v) := Finset.mem_filter.mpr ⟨hj₀, hvs.symm⟩
    have hpos : 0 < (J.filter (fun j => s j = v)).card := Finset.card_pos.mpr ⟨j₀, hjmem⟩
    omega
  · have hne_l2 : ∃ e ∈ edges l, e.2 = v := by
      cases l with
      | nil => exact False.elim (hne rfl)
      | cons a t =>
        cases t with
        | nil =>
          simp only [List.head_cons] at hhead
          dsimp only [v] at hvs
          simp only [List.getLast_singleton] at hvs
          exact False.elim (hvs hhead)
        | cons b t' =>
          exact edges_mem_snd_getLast a b t'
    rcases hne_l2 with ⟨e, heL, he2⟩
    have heF : e ∈ F := hsub e heL
    have hindeg : (1 : ℤ) ≤ ∑ e' ∈ F, if e'.2 = v then (1 : ℤ) else 0 := by
      have := Finset.single_le_sum (f := fun e' => if e'.2 = v then (1 : ℤ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) heF
      simpa [he2] using this
    have hLHS_neg : ∑ e ∈ F, balance e v ≤ -1 := by
      have hbal_eq : ∑ e ∈ F, balance e v =
          (∑ e ∈ F, if e.1 = v then (1 : ℤ) else 0) -
          (∑ e ∈ F, if e.2 = v then (1 : ℤ) else 0) := by
        simp only [balance, Finset.sum_sub_distrib]
      linarith
    have hRHS_nonneg : (0 : ℤ) ≤ (J.filter (fun j => s j = v)).card := Int.natCast_nonneg _
    linarith

lemma cycle_of_mem {F : Finset (V × V)} {l : List V} (hne : l ≠ []) (hnodup : l.Nodup)
    (hsub : ∀ e ∈ edges l, e ∈ F) {w : V} (hwL : w ∈ l) (hwF : (l.getLast hne, w) ∈ F) :
    ∃ C : Finset (V × V), C.Nonempty ∧ C ⊆ F ∧ ∀ u : V, ∑ e ∈ C, balance e u = 0 := by
  rcases dropUntil_spec hwL with ⟨p, hp, hne_d, hhead_d⟩
  let q := dropUntil w l
  have hnodup_q : q.Nodup := by
    have := hnodup
    rw [← hp] at this
    exact this.of_append_right
  have hlast_q : q.getLast hne_d = l.getLast hne := by
    have h1 := getLast_append_right (p := p) hne_d
    simp_rw [hp] at h1
    exact h1.symm
  have hsub_q : ∀ e ∈ edges q, e ∈ F := fun e he => hsub e (by rw [← hp]; exact edges_append_suffix hne_d e he)
  have hnot_mem : (l.getLast hne, w) ∉ (edges q).toFinset := by
    intro hm
    have hm' := List.mem_toFinset.mp hm
    have hne_last := edges_fst_ne_getLast hnodup_q hne_d hm'
    exact hne_last hlast_q.symm
  refine ⟨insert (l.getLast hne, w) (edges q).toFinset, Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro e he
    rw [Finset.mem_insert] at he
    rcases he with rfl | he
    · exact hwF
    · exact hsub_q e (List.mem_toFinset.mp he)
  · intro u
    have h1 : ∑ e ∈ insert (l.getLast hne, w) (edges q).toFinset, balance e u =
        balance (l.getLast hne, w) u + ∑ e ∈ (edges q).toFinset, balance e u :=
      Finset.sum_insert hnot_mem
    have h2 : ∑ e ∈ (edges q).toFinset, balance e u =
        (if q.head hne_d = u then (1 : ℤ) else 0) - (if q.getLast hne_d = u then 1 else 0) :=
      sum_edges_balance q hnodup_q hne_d u
    rw [h1, h2, hhead_d, hlast_q]
    unfold balance
    by_cases ha : l.getLast hne = u <;> by_cases hb : w = u <;> simp [ha, hb]

omit [DecidableEq I] in
lemma step_loop {A : Set (V × V)} {s : I → V} {x : V} {F : Finset (V × V)} {J : Finset I}
    (hFJ : ValidFlow A s x F J) {j₀ : I} (hj₀ : j₀ ∈ J) (hsx : s j₀ ≠ x) :
    ∀ k : ℕ, ∀ l : List V, ∀ hne : l ≠ [],
      l.Nodup → l.head hne = s j₀ → (∀ e ∈ edges l, e ∈ F) →
      F.card + 1 - l.length ≤ k →
      (∃ l' : List V, ∃ hne' : l' ≠ [], l'.Nodup ∧ l'.head hne' = s j₀ ∧
        l'.getLast hne' = x ∧ ∀ e ∈ edges l', e ∈ F) ∨
      (∃ C : Finset (V × V), C.Nonempty ∧ C ⊆ F ∧ ∀ v : V, ∑ e ∈ C, balance e v = 0) := by
  intro k
  induction k with
  | zero =>
    intro l hne hnodup hhead hsub hk
    have hle_len : l.length ≤ F.card + 1 := by
      have hcard_edges : (edges l).toFinset.card ≤ F.card :=
        Finset.card_le_card fun e he => hsub e (List.mem_toFinset.mp he)
      rw [List.toFinset_card_of_nodup (edges_nodup hnodup)] at hcard_edges
      have := edges_length_add_one l hne
      omega
    by_cases hvx : l.getLast hne = x
    · exact Or.inl ⟨l, hne, hnodup, hhead, hvx, hsub⟩
    · rcases validFlow_out_edge hFJ hj₀ hsx hne hhead hsub hvx with ⟨w, hwF⟩
      by_cases hwL : w ∈ l
      · exact Or.inr (cycle_of_mem hne hnodup hsub hwL hwF)
      · exfalso
        have hne_more := List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil w [])
        have hnodup_more : (l ++ [w]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnodup, List.nodup_singleton w, fun a ha b hb => by
            rw [List.mem_singleton] at hb; subst hb; intro hab; exact hwL (hab ▸ ha)⟩
        have hsub_more : ∀ e ∈ edges (l ++ [w]), e ∈ F := by
          intro e he
          rw [edges_append_singleton l hne w, List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact hsub e he
          · exact hwF
        have hcard_edges : (edges (l ++ [w])).toFinset.card ≤ F.card :=
          Finset.card_le_card fun e he => hsub_more e (List.mem_toFinset.mp he)
        rw [List.toFinset_card_of_nodup (edges_nodup hnodup_more)] at hcard_edges
        have := edges_length_add_one (l ++ [w]) hne_more
        simp at this
        omega
  | succ k ih =>
    intro l hne hnodup hhead hsub hk
    by_cases hvx : l.getLast hne = x
    · exact Or.inl ⟨l, hne, hnodup, hhead, hvx, hsub⟩
    · rcases validFlow_out_edge hFJ hj₀ hsx hne hhead hsub hvx with ⟨w, hwF⟩
      by_cases hwL : w ∈ l
      · exact Or.inr (cycle_of_mem hne hnodup hsub hwL hwF)
      · have hne_more := List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil w [])
        have hnodup_more : (l ++ [w]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hnodup, List.nodup_singleton w, fun a ha b hb => by
            rw [List.mem_singleton] at hb; subst hb; intro hab; exact hwL (hab ▸ ha)⟩
        have hhead_more : (l ++ [w]).head hne_more = s j₀ := by
          cases l with
          | nil => exact False.elim (hne rfl)
          | cons a t => simpa using hhead
        have hsub_more : ∀ e ∈ edges (l ++ [w]), e ∈ F := by
          intro e he
          rw [edges_append_singleton l hne w, List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact hsub e he
          · exact hwF
        have hk_more : F.card + 1 - (l ++ [w]).length ≤ k := by
          simp
          omega
        exact ih (l ++ [w]) hne_more hnodup_more hhead_more hsub_more hk_more

lemma validFlow_decompose_aux (A : Set (V × V)) (s : I → V) (x : V) :
    ∀ n : ℕ, ∀ F : Finset (V × V), ∀ J : Finset I,
      F.card + J.card ≤ n →
      ValidFlow A s x F J →
      ∃ R : I → Set (V × V),
        (∀ i ∈ J, R i ⊆ (F : Set (V × V))) ∧
        (∀ i ∈ J, Relation.ReflTransGen (fun u v => (u, v) ∈ R i) (s i) x) ∧
        (∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (R i) (R j)) := by
  intro n
  induction n with
  | zero =>
    intro F J hle _
    have hJ0 : J = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hJ0
    exact ⟨fun _ => ∅, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | succ n ih =>
    intro F J hle hFJ
    by_cases hJ : J = ∅
    · subst hJ
      exact ⟨fun _ => ∅, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
    · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
      by_cases hsx : s j₀ = x
      · have hFJ' : ValidFlow A s x F (J.erase j₀) := by
          refine ⟨hFJ.1, fun v => ?_⟩
          rw [hFJ.2 v]
          have hcard : J.card = (J.erase j₀).card + 1 := (Finset.card_erase_add_one hj₀).symm
          have hfilt : (J.filter (fun j => s j = v)).card =
              ((J.erase j₀).filter (fun j => s j = v)).card + (if x = v then 1 else 0) := by
            by_cases hxv : x = v
            · have hjfilt : j₀ ∈ J.filter (fun j => s j = v) :=
                Finset.mem_filter.mpr ⟨hj₀, hsx.trans hxv⟩
              rw [if_pos hxv, Finset.filter_erase, Finset.card_erase_add_one hjfilt]
            · have hjnot : j₀ ∉ J.filter (fun j => s j = v) := fun h =>
                hxv (hsx.symm.trans (Finset.mem_filter.mp h).2)
              rw [if_neg hxv, Finset.filter_erase, Finset.erase_eq_of_notMem hjnot, add_zero]
          rw [hcard, hfilt]
          push_cast
          simp only [eq_comm (a := x) (b := v)]
          split_ifs <;> ring
        have hle' : F.card + (J.erase j₀).card ≤ n := by
          have := Finset.card_erase_lt_of_mem hj₀
          omega
        rcases ih F (J.erase j₀) hle' hFJ' with ⟨R, hsub, hpath, hdisj⟩
        refine ⟨fun i => if i = j₀ then ∅ else R i, ?_, ?_, ?_⟩
        · intro i hi
          by_cases hij : i = j₀
          · simp [hij]
          · simp only [hij, ↓reduceIte]
            exact hsub i (Finset.mem_erase.mpr ⟨hij, hi⟩)
        · intro i hi
          by_cases hij : i = j₀
          · subst hij; rw [hsx]
          · simp only [hij, ↓reduceIte]
            exact hpath i (Finset.mem_erase.mpr ⟨hij, hi⟩)
        · intro i hi j hj hij
          by_cases hi0 : i = j₀ <;> by_cases hj0 : j = j₀
          · exact False.elim (hij (hi0.trans hj0.symm))
          · simp [hi0, hj0]
          · simp [hi0, hj0]
          · simp only [hi0, hj0, ↓reduceIte]
            exact hdisj i (Finset.mem_erase.mpr ⟨hi0, hi⟩) j (Finset.mem_erase.mpr ⟨hj0, hj⟩) hij
      · have hstep := step_loop hFJ hj₀ hsx F.card [s j₀] (List.cons_ne_nil _ [])
          (List.nodup_singleton _) rfl (fun _ hm => by simp [edges] at hm) (by simp)
        rcases hstep with ⟨l, hne, hnodup, hhead, hlast, hsub⟩ | ⟨C, hCne, hCsub, hCbal⟩
        · let E_L := (edges l).toFinset
          have hE_L_sub : E_L ⊆ F := fun e he => hsub e (List.mem_toFinset.mp he)
          have hFJ' : ValidFlow A s x (F \ E_L) (J.erase j₀) := by
            refine ⟨fun e he => hFJ.1 e (Finset.mem_sdiff.mp he).1, fun v => ?_⟩
            have hsdiff : ∑ e ∈ F \ E_L, balance e v =
                ∑ e ∈ F, balance e v - ∑ e ∈ E_L, balance e v :=
              eq_sub_of_add_eq (Finset.sum_sdiff hE_L_sub)
            rw [hsdiff, hFJ.2 v, sum_edges_balance l hnodup hne v, hhead, hlast]
            have hcard : J.card = (J.erase j₀).card + 1 := (Finset.card_erase_add_one hj₀).symm
            have hfilt : (J.filter (fun j => s j = v)).card =
                ((J.erase j₀).filter (fun j => s j = v)).card + (if s j₀ = v then 1 else 0) := by
              by_cases hsv : s j₀ = v
              · have hjfilt : j₀ ∈ J.filter (fun j => s j = v) := Finset.mem_filter.mpr ⟨hj₀, hsv⟩
                rw [if_pos hsv, Finset.filter_erase, Finset.card_erase_add_one hjfilt]
              · have hjnot : j₀ ∉ J.filter (fun j => s j = v) := fun h =>
                  hsv (Finset.mem_filter.mp h).2
                rw [if_neg hsv, Finset.filter_erase, Finset.erase_eq_of_notMem hjnot, add_zero]
            rw [hcard, hfilt]
            push_cast
            simp only [eq_comm (a := x) (b := v)]
            split_ifs <;> ring
          have hle' : (F \ E_L).card + (J.erase j₀).card ≤ n := by
            have h1 : (F \ E_L).card ≤ F.card := Finset.card_le_card Finset.sdiff_subset
            have h2 := Finset.card_erase_lt_of_mem hj₀
            omega
          rcases ih (F \ E_L) (J.erase j₀) hle' hFJ' with ⟨R, hsubR, hpathR, hdisjR⟩
          refine ⟨fun i => if i = j₀ then (E_L : Set (V × V)) else R i, ?_, ?_, ?_⟩
          · intro i hi
            by_cases hij : i = j₀
            · subst hij
              simp only [↓reduceIte]
              exact hE_L_sub
            · simp only [hij, ↓reduceIte]
              exact Set.Subset.trans (hsubR i (Finset.mem_erase.mpr ⟨hij, hi⟩))
                (Finset.coe_subset.mpr Finset.sdiff_subset)
          · intro i hi
            by_cases hij : i = j₀
            · subst hij
              simp only [↓reduceIte]
              have hr := reflTransGen_of_edges (r := fun u v => (u, v) ∈ (E_L : Set (V × V))) hne
                (fun e he => List.mem_toFinset.mpr he)
              rwa [hhead, hlast] at hr
            · simp only [hij, ↓reduceIte]
              exact hpathR i (Finset.mem_erase.mpr ⟨hij, hi⟩)
          · intro i hi j hj hij
            by_cases hi0 : i = j₀ <;> by_cases hj0 : j = j₀
            · exact False.elim (hij (hi0.trans hj0.symm))
            · subst hi0
              simp only [↓reduceIte, hj0]
              rw [Set.disjoint_left]
              intro e heE heR
              have heS := hsubR j (Finset.mem_erase.mpr ⟨hj0, hj⟩) heR
              exact (Finset.mem_sdiff.mp heS).2 heE
            · subst hj0
              simp only [hi0, ↓reduceIte]
              rw [Set.disjoint_right]
              intro e heE heR
              have heS := hsubR i (Finset.mem_erase.mpr ⟨hi0, hi⟩) heR
              exact (Finset.mem_sdiff.mp heS).2 heE
            · simp only [hi0, hj0, ↓reduceIte]
              exact hdisjR i (Finset.mem_erase.mpr ⟨hi0, hi⟩) j (Finset.mem_erase.mpr ⟨hj0, hj⟩) hij
        · have hFJ' : ValidFlow A s x (F \ C) J := by
            refine ⟨fun e he => hFJ.1 e (Finset.mem_sdiff.mp he).1, fun v => ?_⟩
            have hsdiff : ∑ e ∈ F \ C, balance e v =
                ∑ e ∈ F, balance e v - ∑ e ∈ C, balance e v :=
              eq_sub_of_add_eq (Finset.sum_sdiff hCsub)
            rw [hsdiff, hCbal v, sub_zero, hFJ.2 v]
          have hlt : (F \ C).card < F.card := by
            obtain ⟨e₀, he₀⟩ := hCne
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h ▸ hCsub he₀)).2 he₀⟩)
          have hle' : (F \ C).card + J.card ≤ n := by omega
          rcases ih (F \ C) J hle' hFJ' with ⟨R, hsubR, hpathR, hdisjR⟩
          exact ⟨R, fun i hi => Set.Subset.trans (hsubR i hi) (Finset.coe_subset.mpr Finset.sdiff_subset),
            hpathR, hdisjR⟩

end FiniteFlows

lemma infinite_implies_ray {V : Type*} {I : Type*} (A : Set (V × V)) (s : I → V) (U : Set V)
    (hU : ∀ x ∈ U, PathSystem A s x)
    (hNotU : ∀ x ∉ U, ∃ b : I → V, (∀ i, b i = s i ∨ b i ∈ U) ∧ PathSystem A b x)
    (hNontriv : ∃ a b : V, a ≠ b) (hInf : Infinite I) :
    ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, (f (n + 1), f n) ∈ A := by
  classical
  let Bad : Set V := { v : V | ({ i : I | s i ≠ v }).Finite }
  have hBad_sub : Bad.Subsingleton := by
    intro u hu v hv
    by_contra huv
    have huniv : (Set.univ : Set I) ⊆ { i : I | s i ≠ u } ∪ { i : I | s i ≠ v } := by
      intro i _
      by_cases hiu : s i = u
      · right; intro hiv; exact huv (hiu.symm.trans hiv)
      · left; exact hiu
    have hfin : (Set.univ : Set I).Finite := Set.Finite.subset (hu.union hv) huniv
    exact Set.infinite_univ hfin
  have hBad_fin : Bad.Finite := hBad_sub.finite
  have hx0 : ∃ x₀ : V, x₀ ∉ Bad := by
    rcases hNontriv with ⟨a, b, hab⟩
    by_cases ha : a ∈ Bad
    · exact ⟨b, fun hb => hab (hBad_sub ha hb)⟩
    · exact ⟨a, ha⟩
  rcases hx0 with ⟨x₀, hx₀⟩
  have hIn_inf : ∀ v ∉ Bad, ({ y : V | (y, v) ∈ A }).Infinite := by
    intro v hv
    have hI_inf : ({ i : I | s i ≠ v }).Infinite := hv
    have hsys : ∃ b : I → V, (∀ i, s i ≠ v → b i ≠ v) ∧ PathSystem A b v := by
      by_cases hvU : v ∈ U
      · exact ⟨s, fun _ h => h, hU v hvU⟩
      · rcases hNotU v hvU with ⟨b, hb, hbp⟩
        refine ⟨b, fun i hsi hbv => ?_, hbp⟩
        rcases hb i with hbs | hbU
        · exact hsi (hbs.symm.trans hbv)
        · exact hvU (hbv ▸ hbU)
    rcases hsys with ⟨b, hbne, R, hRA, hRpath, hRdisj⟩
    have hstep : ∀ i : { i : I // s i ≠ v }, ∃ y : V, (y, v) ∈ R i.1 := by
      intro i
      rcases reflTransGen_last (hRpath i.1) (hbne i.1 i.2) with ⟨y, _, hy⟩
      exact ⟨y, hy⟩
    let y : { i : I // s i ≠ v } → V := fun i => Classical.choose (hstep i)
    have hy_mem : ∀ i, (y i, v) ∈ R i.1 := fun i => Classical.choose_spec (hstep i)
    have hy_inj : Function.Injective y := by
      intro i j hij
      by_contra hne
      have hne1 : i.1 ≠ j.1 := fun h => hne (Subtype.ext h)
      have h1 : (y i, v) ∈ R i.1 := hy_mem i
      have h2 : (y i, v) ∈ R j.1 := hij ▸ hy_mem j
      exact (Set.disjoint_left.mp (hRdisj i.1 j.1 hne1)) h1 h2
    have hy_A : ∀ i, y i ∈ { z : V | (z, v) ∈ A } := fun i => hRA i.1 (hy_mem i)
    let g : { i : I // s i ≠ v } → { z : V | (z, v) ∈ A } := fun i => ⟨y i, hy_A i⟩
    have hg_inj : Function.Injective g := fun i j h => hy_inj (congrArg Subtype.val h)
    have _ : Infinite { i : I // s i ≠ v } := hI_inf.to_subtype
    have _ : Infinite { z : V | (z, v) ∈ A } := Infinite.of_injective g hg_inj
    exact Set.infinite_coe_iff.mp inferInstance
  have step : ∀ (seen : Finset V) (v : V), v ∉ Bad →
      { w : V // w ∉ Bad ∧ w ∉ seen ∧ (w, v) ∈ A } := by
    intro seen v hv
    have hdiff : ({ y : V | (y, v) ∈ A } \ (Bad ∪ (seen : Set V))).Infinite :=
      (hIn_inf v hv).sdiff (hBad_fin.union seen.finite_toSet)
    have hne := hdiff.nonempty
    let w := Classical.choose hne
    have hw := Classical.choose_spec hne
    exact ⟨w, fun h => hw.2 (Or.inl h), fun h => hw.2 (Or.inr h), hw.1⟩
  let build : ℕ → { p : V × Finset V // p.1 ∉ Bad ∧ p.1 ∉ p.2 } :=
    Nat.rec ⟨(x₀, ∅), hx₀, Finset.notMem_empty x₀⟩ fun _ prev =>
      let s' := insert prev.1.1 prev.1.2
      let w := step s' prev.1.1 prev.2.1
      ⟨(w.1, s'), w.2.1, w.2.2.1⟩
  let f : ℕ → V := fun n => (build n).1.1
  have hseen : ∀ n m : ℕ, m < n → f m ∈ (build n).1.2 := by
    intro n
    induction n with
    | zero => intro m hm; omega
    | succ n ih =>
      intro m hm
      have hmem : f m ∈ insert (build n).1.1 (build n).1.2 := by
        rw [Finset.mem_insert]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · right; exact ih m hlt
        · left; rfl
      exact hmem
  refine ⟨f, ?_, ?_⟩
  · intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 : f m ∈ (build n).1.2 := hseen n m h
      dsimp only [f] at hmn h1
      rw [hmn] at h1
      exact (build n).2.2 h1
    · have h1 : f n ∈ (build m).1.2 := hseen m n h
      dsimp only [f] at hmn h1
      rw [← hmn] at h1
      exact (build m).2.2 h1
  · intro n
    exact (step (insert (build n).1.1 (build n).1.2) (build n).1.1 (build n).2.1).2.2.2

end OMA.Proof_mo_203311

open OMA.S_mo_203311 OMA.Proof_mo_203311

theorem OMA.solution : type_of% @OMA.S_mo_203311.main := by
  classical
  intro V I A s U hNoRay hU hNotU x
  by_cases hSub : ∀ a b : V, a = b
  · refine ⟨fun _ => ∅, fun _ _ h => False.elim h, fun i => ?_, fun _ _ _ => by simp⟩
    rw [hSub (s i) x]
  · push Not at hSub
    have hFin : Finite I := by
      by_contra hNotFin
      have hInfI : Infinite I := not_finite_iff_infinite.mp hNotFin
      exact hNoRay (infinite_implies_ray A s U hU hNotU hSub hInfI)
    let _ : Fintype I := Fintype.ofFinite I
    have hCut : ∀ S : Set V, x ∈ S →
        ∃ g : { i : I // s i ∉ S } → V × V,
          Function.Injective g ∧ ∀ k, g k ∈ A ∧ (g k).1 ∉ S ∧ (g k).2 ∈ S := by
      intro S hxS
      by_cases hUS : ∃ y ∈ U, y ∈ S
      · rcases hUS with ⟨y, hyU, hyS⟩
        rcases hU y hyU with ⟨R, hRA, hRpath, hRdisj⟩
        have hstep : ∀ k : { i : I // s i ∉ S }, ∃ e ∈ R k.1, e.1 ∉ S ∧ e.2 ∈ S := by
          intro k
          rcases reflTransGen_cut (hRpath k.1) k.2 hyS with ⟨u, v, huv, hu, hv⟩
          exact ⟨(u, v), huv, hu, hv⟩
        let g : { i : I // s i ∉ S } → V × V := fun k => Classical.choose (hstep k)
        have hg_spec : ∀ k, g k ∈ R k.1 ∧ (g k).1 ∉ S ∧ (g k).2 ∈ S :=
          fun k => Classical.choose_spec (hstep k)
        refine ⟨g, fun k1 k2 h => ?_, fun k => ⟨hRA k.1 (hg_spec k).1, (hg_spec k).2⟩⟩
        by_contra hne
        have hne1 : k1.1 ≠ k2.1 := fun h1 => hne (Subtype.ext h1)
        exact (Set.disjoint_left.mp (hRdisj k1.1 k2.1 hne1)) (hg_spec k1).1 (h ▸ (hg_spec k2).1)
      · push Not at hUS
        have hxU : x ∉ U := fun hx => hUS x hx hxS
        rcases hNotU x hxU with ⟨b, hb, R, hRA, hRpath, hRdisj⟩
        have hstep : ∀ k : { i : I // s i ∉ S }, ∃ e ∈ R k.1, e.1 ∉ S ∧ e.2 ∈ S := by
          intro k
          have hbk : b k.1 ∉ S := by
            rcases hb k.1 with h | h
            · exact h ▸ k.2
            · exact hUS (b k.1) h
          rcases reflTransGen_cut (hRpath k.1) hbk hxS with ⟨u, v, huv, hu, hv⟩
          exact ⟨(u, v), huv, hu, hv⟩
        let g : { i : I // s i ∉ S } → V × V := fun k => Classical.choose (hstep k)
        have hg_spec : ∀ k, g k ∈ R k.1 ∧ (g k).1 ∉ S ∧ (g k).2 ∈ S :=
          fun k => Classical.choose_spec (hstep k)
        refine ⟨g, fun k1 k2 h => ?_, fun k => ⟨hRA k.1 (hg_spec k).1, (hg_spec k).2⟩⟩
        by_contra hne
        have hne1 : k1.1 ≠ k2.1 := fun h1 => hne (Subtype.ext h1)
        exact (Set.disjoint_left.mp (hRdisj k1.1 k2.1 hne1)) (hg_spec k1).1 (h ▸ (hg_spec k2).1)
    have hFlow : ∀ J : Finset I, ∃ F : Finset (V × V), ValidFlow A s x F J := by
      intro J
      induction J using Finset.induction_on with
      | empty => exact ⟨∅, validFlow_empty A s x⟩
      | @insert i₀ J hi₀ ih =>
        rcases ih with ⟨F, hFJ⟩
        exact validFlow_augment A s x hCut hFJ hi₀
    rcases hFlow Finset.univ with ⟨F, hF⟩
    rcases validFlow_decompose_aux A s x (F.card + (Finset.univ : Finset I).card) F Finset.univ
      le_rfl hF with ⟨R, hsub, hpath, hdisj⟩
    exact ⟨R, fun i => Set.Subset.trans (hsub i (Finset.mem_univ i)) hF.1,
      fun i => hpath i (Finset.mem_univ i),
      fun i j hij => hdisj i (Finset.mem_univ i) j (Finset.mem_univ j) hij⟩
