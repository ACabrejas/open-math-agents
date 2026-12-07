import OMAStatements.S_mo_369270

open CategoryTheory

namespace OMA.S_mo_369270

universe u

private inductive Two : Type u
  | zero
  | one

private instance : PartialOrder Two.{u} where
  le a b := match a, b with
    | .zero, _ => True
    | .one, .one => True
    | .one, .zero => False
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all

private structure DiscreteTwo : Type u where
  val : Two.{u}

private instance : PartialOrder DiscreteTwo.{u} where
  le a b := a.val = b.val
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm a b h _ := by cases a; cases b; simp_all

private inductive EmptyObj : Type u

private instance : PartialOrder EmptyObj.{u} where
  le a _ := nomatch a
  le_refl a := nomatch a
  le_trans a _ _ := nomatch a
  le_antisymm a _ := nomatch a

private inductive UnitObj : Type u
  | star

private instance : PartialOrder UnitObj.{u} where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  le_antisymm a b _ _ := by cases a; cases b; rfl

private inductive FactObj (A B : Type u) : Type u
  | inl : A → FactObj A B
  | inr : B → FactObj A B

private instance {A B : Type u} [PartialOrder A] : PartialOrder (FactObj A B) where
  le x y := match x, y with
    | .inl a₁, .inl a₂ => a₁ ≤ a₂
    | .inr b₁, .inr b₂ => b₁ = b₂
    | _, _ => False
  le_refl x := by cases x with | inl a => exact le_refl a | inr b => rfl
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp_all
    · exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp_all
    · exact le_antisymm hxy hyx

private lemma unique_lift {A B X Y : PartOrd.{u}} {e : A ⟶ B} {m : X ⟶ Y}
    (he : surjections e) (hm : orderEmbeddings m)
    {f : A ⟶ X} {g : B ⟶ Y} (sq : CommSq f e m g) :
    ∃! d : B ⟶ X, e ≫ d = f ∧ d ≫ m = g := by
  have m_inj : Function.Injective m := fun x y h =>
    le_antisymm (hm (le_of_eq h)) (hm (le_of_eq h.symm))
  let d_fun : B → X := fun b => f (he b).choose
  have hmd : ∀ b, m (d_fun b) = g b := fun b => by
    have h1 := ConcreteCategory.congr_hom sq.w (he b).choose
    simp only [PartOrd.comp_apply] at h1
    change m (f (he b).choose) = g (e (he b).choose) at h1
    rw [h1, (he b).choose_spec]
  have d_mono : Monotone d_fun := fun b₁ b₂ hb => by
    apply hm
    rw [hmd b₁, hmd b₂]
    exact g.hom.monotone hb
  let d : B ⟶ X := PartOrd.ofHom ⟨d_fun, d_mono⟩
  refine ⟨d, ⟨?_, ?_⟩, ?_⟩
  · ext a
    apply m_inj
    change m (d_fun (e a)) = m (f a)
    rw [hmd (e a)]
    have h1 := ConcreteCategory.congr_hom sq.w a
    simp only [PartOrd.comp_apply] at h1
    exact h1.symm
  · ext b
    exact hmd b
  · intro d' ⟨hd'l, _⟩
    ext b
    obtain ⟨a, rfl⟩ := he b
    have h1 := ConcreteCategory.congr_hom hd'l a
    have h2 : m (d_fun (e a)) = m (f a) := by
      rw [hmd (e a)]
      have h3 := ConcreteCategory.congr_hom sq.w a
      simp only [PartOrd.comp_apply] at h3
      exact h3.symm
    have h4 : d_fun (e a) = f a := m_inj h2
    simp only [PartOrd.comp_apply] at h1
    change d' (e a) = d_fun (e a)
    rw [h1, h4]

private lemma lifting_surj_emb {A B X Y : PartOrd.{u}} {e : A ⟶ B} {m : X ⟶ Y}
    (he : surjections e) (hm : orderEmbeddings m) :
    HasLiftingProperty e m := by
  constructor
  intro f g sq
  obtain ⟨d, ⟨hdl, hdr⟩, _⟩ := unique_lift he hm sq
  exact ⟨⟨d, hdl, hdr⟩⟩

private lemma surjections_rlp_eq : surjections.{u}.rlp = orderEmbeddings.{u} := by
  ext X Y m
  constructor
  · intro hm x y hxy
    let e : PartOrd.of DiscreteTwo.{u} ⟶ PartOrd.of Two.{u} :=
      PartOrd.ofHom ⟨DiscreteTwo.val, fun a b h => by
        change a.val = b.val at h
        rw [h]⟩
    have he : surjections e := fun b => ⟨⟨b⟩, rfl⟩
    let f : PartOrd.of DiscreteTwo.{u} ⟶ X :=
      PartOrd.ofHom ⟨fun t => match t.val with | .zero => x | .one => y,
        fun a b h => by
          change a.val = b.val at h
          dsimp only
          rw [h]⟩
    let g : PartOrd.of Two.{u} ⟶ Y :=
      PartOrd.ofHom ⟨fun t => match t with | .zero => m x | .one => m y,
        fun a b h => by
          cases a <;> cases b
          · exact le_refl _
          · exact hxy
          · cases h
          · exact le_refl _⟩
    have sq : CommSq f e m g := ⟨by
      ext t
      cases t with
      | mk v => cases v <;> rfl⟩
    have hl : HasLiftingProperty e m := hm e he
    obtain ⟨⟨d, hdl, _⟩⟩ := hl.sq_hasLift sq
    have hmono : d Two.zero ≤ d Two.one :=
      d.hom.monotone (show (Two.zero : Two.{u}) ≤ Two.one by trivial)
    have h0 := ConcreteCategory.congr_hom hdl ⟨Two.zero⟩
    have h1 := ConcreteCategory.congr_hom hdl ⟨Two.one⟩
    change d Two.zero = x at h0
    change d Two.one = y at h1
    rw [← h0, ← h1]
    exact hmono
  · intro hm A B e he
    exact lifting_surj_emb he hm

private lemma orderEmbeddings_llp_eq : orderEmbeddings.{u}.llp = surjections.{u} := by
  ext A B e
  constructor
  · intro he b
    let p : A ⟶ PartOrd.of (Set.range e) :=
      PartOrd.ofHom ⟨fun a => ⟨e a, a, rfl⟩, fun _ _ h => e.hom.monotone h⟩
    let i : PartOrd.of (Set.range e) ⟶ B :=
      PartOrd.ofHom ⟨Subtype.val, fun _ _ h => h⟩
    have hi : orderEmbeddings i := fun _ _ h => h
    have sq : CommSq p e i (𝟙 B) := ⟨by ext a; rfl⟩
    have hl : HasLiftingProperty e i := he i hi
    obtain ⟨⟨d, _, hdr⟩⟩ := hl.sq_hasLift sq
    have hdr' := ConcreteCategory.congr_hom hdr b
    simp only [PartOrd.comp_apply, PartOrd.id_apply] at hdr'
    obtain ⟨a, ha⟩ := (d b).2
    refine ⟨a, ?_⟩
    change (d b).1 = b at hdr'
    rw [← hdr']
    exact ha
  · intro he X Y m hm
    exact lifting_surj_emb he hm

private lemma wfs_surj_emb :
    MorphismProperty.IsWeakFactorizationSystem surjections.{u} orderEmbeddings.{u} where
  rlp := surjections_rlp_eq
  llp := orderEmbeddings_llp_eq
  hasFactorization := ⟨fun f =>
    ⟨{ Z := PartOrd.of (Set.range f)
       i := PartOrd.ofHom ⟨fun a => ⟨f a, a, rfl⟩, fun _ _ h => f.hom.monotone h⟩
       p := PartOrd.ofHom ⟨Subtype.val, fun _ _ h => h⟩
       hi := fun ⟨_, a, rfl⟩ => ⟨a, rfl⟩
       hp := fun _ _ h => h
       fac := by ext a; rfl }⟩⟩

private lemma surj_llp_rlp_eq : surjections.{u}.llp.rlp = surjections.{u} := by
  ext X Y m
  constructor
  · intro hm y
    let e₀ : PartOrd.of EmptyObj.{u} ⟶ PartOrd.of UnitObj.{u} :=
      PartOrd.ofHom ⟨(fun a => nomatch a), fun a _ _ => nomatch a⟩
    have he₀ : surjections.{u}.llp e₀ := by
      intro A B p hp
      constructor
      intro f g sq
      obtain ⟨a, ha⟩ := hp (g UnitObj.star)
      refine ⟨⟨PartOrd.ofHom ⟨fun _ => a, fun _ _ _ => le_refl a⟩, ?_, ?_⟩⟩
      · ext x; cases x
      · ext u; cases u; exact ha
    let f : PartOrd.of EmptyObj.{u} ⟶ X :=
      PartOrd.ofHom ⟨(fun a => nomatch a), fun a _ _ => nomatch a⟩
    let g : PartOrd.of UnitObj.{u} ⟶ Y :=
      PartOrd.ofHom ⟨fun _ => y, fun _ _ _ => le_refl y⟩
    have sq : CommSq f e₀ m g := ⟨by ext a; exact nomatch a⟩
    have hl : HasLiftingProperty e₀ m := hm e₀ he₀
    obtain ⟨⟨d, _, hdr⟩⟩ := hl.sq_hasLift sq
    refine ⟨d UnitObj.star, ?_⟩
    have hdr' := ConcreteCategory.congr_hom hdr UnitObj.star
    change m (d UnitObj.star) = y at hdr'
    exact hdr'
  · intro hm A B e he
    exact he m hm

private lemma wfs_llp_surj :
    MorphismProperty.IsWeakFactorizationSystem surjections.{u}.llp surjections.{u} where
  rlp := surj_llp_rlp_eq
  llp := rfl
  hasFactorization := ⟨fun {A B} f =>
    ⟨{ Z := PartOrd.of (FactObj A B)
       i := PartOrd.ofHom ⟨FactObj.inl, fun _ _ h => h⟩
       p := PartOrd.ofHom ⟨fun x => match x with | .inl a => f a | .inr b => b,
         fun x y h => by
           cases x <;> cases y
           · exact f.hom.monotone h
           · cases h
           · cases h
           · change _ = _ at h; rw [h]⟩
       hi := by
         intro X Y p hp
         constructor
         intro u v sq
         let d_fun : FactObj A B → X := fun x => match x with
           | .inl a => u a
           | .inr b => (hp (v (.inr b))).choose
         have d_mono : Monotone d_fun := fun x y h => by
           cases x <;> cases y
           · exact u.hom.monotone h
           · cases h
           · cases h
           · change _ = _ at h; rw [h]
         let d : PartOrd.of (FactObj A B) ⟶ X := PartOrd.ofHom ⟨d_fun, d_mono⟩
         refine ⟨⟨d, ?_, ?_⟩⟩
         · ext a; rfl
         · ext x
           cases x with
           | inl a =>
             have h1 := ConcreteCategory.congr_hom sq.w a
             simp only [PartOrd.comp_apply] at h1
             exact h1
           | inr b =>
             change p (d_fun (.inr b)) = v (.inr b)
             exact (hp (v (.inr b))).choose_spec
       hp := fun b => ⟨FactObj.inr b, rfl⟩
       fac := by ext a; rfl }⟩⟩

end OMA.S_mo_369270

theorem OMA.solution : type_of% @OMA.S_mo_369270.main :=
  ⟨OMA.S_mo_369270.wfs_llp_surj, OMA.S_mo_369270.wfs_surj_emb,
    fun he hm _ _ sq => OMA.S_mo_369270.unique_lift he hm sq⟩
