import Solutions.LaarakkerOttenVanDenBerg2026.ProductUniversal

/-! # Uniqueness of a small type with a given dependent elimination rule

A constructor is a context map. If two small types have constructors over
the same context of data and admit small dependent elimination with strict
computation, their equivalence follows by eliminating three times, first
into the types, then into paths and finally into paths between paths.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory.CoreTheory
open InternalEquivalence
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {T : CoreTheory C}

def Small (T : CoreTheory C) (X : C.Ty Γ) : Prop := ∃ A, T.univ.el A = X

theorem Small.sub {X : C.Ty Γ} (h : T.Small X) (σ : C.Sub Δ Γ) : T.Small (C.tySub X σ) := by
  obtain ⟨A, rfl⟩ := h
  exact ⟨_, (T.univ.el_sub A σ).symm⟩

theorem Small.path {X : C.Ty Γ} (h : T.Small X) (a b : C.Tm Γ X) :
    T.Small (T.identities.id X a b) := by
  obtain ⟨A, rfl⟩ := h
  exact ⟨_, T.small.el_id A a b⟩

def Extends (T : CoreTheory C) (i : C.Sub Δ Γ) : Prop :=
  ∀ ⦃M : C.Ty Γ⦄, T.Small M → ∀ {N : C.Ty Δ}, C.tySub M i = N →
    ∀ b : C.Tm Δ N, ∃ t : C.Tm Γ M, Pull i t b

namespace Extends

theorem comp {i : C.Sub Δ Γ} {j : C.Sub Θ Δ} (h : T.Extends i) (k : T.Extends j) :
    T.Extends (C.comp i j) := by
  intro M hm N e b
  obtain ⟨a, ha⟩ := k (hm.sub i) ((C.tySub_comp M i j).trans e) b
  obtain ⟨t, ht⟩ := h hm rfl a
  exact ⟨t, ht.comp ha⟩

theorem of_iso {i : C.Sub Δ Γ} (j : C.Sub Γ Δ) (e : C.comp j i = C.id)
    (k : C.comp i j = C.id) :
    T.Extends i := by
  intro M _ N he b
  subst N
  have eq : C.tySub (C.tySub M i) j = M := by
    rw [C.tySub_comp, k, C.tySub_id]
  exact ⟨_, ((Pull.sub b j).unComp e (Pull.ident b)).castL eq⟩

theorem existential (A : T.univ.Code (C.ext Γ (T.size.type Γ))) :
    T.Extends (T.ex.pairSub A) := by
  rintro _ ⟨M, rfl⟩ _ rfl b
  exact ⟨T.ex.elim A M b, rfl, heq_of_eq (T.ex.beta A M b)⟩

variable {X Y : C.Ty Γ} {σ : C.Sub Δ Γ}
    {x : C.Tm Δ (C.tySub X σ)} {y : C.Tm Δ (C.tySub Y σ)}
    {f : C.Tm Γ (T.functions.arr X Y)} {g : C.Tm Γ (T.functions.arr Y X)}

theorem arrow (h : T.Extends (C.pair σ x)) (sy : T.Small Y) (y : C.Tm Δ (C.tySub Y σ)) :
    ∃ f : C.Tm Γ (T.functions.arr X Y), T.functions.app (T.functions.sub f σ) x = y := by
  obtain ⟨b, hb⟩ := h (sy.sub C.fst) (C.tySub_fst_pair X Y σ x) y
  exact ⟨T.functions.lam b, eq_of_heq ((T.functions.beta_sub b σ x).trans hb.tm)⟩

theorem hom (h : T.Extends (C.pair σ x)) (sx : T.Small X)
    (hf : T.functions.app (T.functions.sub f σ) x = y)
    (hg : T.functions.app (T.functions.sub g σ) y = x) :
    ∃ η : C.Tm Γ (homotopyType T.functions T.products T.identities f g),
      Pull (C.pair σ x) (T.products.unlam η) (T.identities.refl x) := by
  have e := homotopyBody_sub T.functions T.identities f g σ x
  rw [hf, hg] at e
  obtain ⟨b, hb⟩ := h ((sx.sub C.fst).path _ _) e (T.identities.refl x)
  exact ⟨T.products.lam b, by erw [T.products.beta]; exact hb⟩

theorem equiv (h : T.Extends (C.pair σ x)) (k : T.Extends (C.pair σ y))
    (sx : T.Small X) (sy : T.Small Y) : T.HasTypeEquivalence X Y := by
  obtain ⟨f, hf⟩ := h.arrow sy y
  obtain ⟨g, hg⟩ := k.arrow sx x
  obtain ⟨η, hη⟩ := h.hom sx hf hg
  obtain ⟨ε, hε⟩ := k.hom sy hg hf
  let a := T.functions.app (T.functions.sub f C.fst) (@C.snd Γ X)
  have pf := (Pull.fn f C.fst).unComp (C.pair_fst σ x) (Pull.fn f σ)
  have pg := (Pull.fn g C.fst).unComp (C.pair_fst σ x) (Pull.fn g σ)
  have ex := C.tySub_fst_pair X X σ x
  have ey := C.tySub_fst_pair X Y σ x
  have px := Pull.var σ x
  have py : Pull (C.pair σ x) a y := hf ▸ pf.app px ey
  have pgx : Pull (C.pair σ x) (T.functions.app (T.functions.sub g C.fst) a) x := by
    have u := pg.app py ex
    rw [hg] at u
    exact u
  have pl := Pull.ap_natural T.identitySubstitution pf pgx px ey hη
  rw [InternalPath.ap_refl, hf] at pl
  have eq : C.comp (C.pair C.fst a) (C.pair σ x) = C.pair σ y := by
    apply C.pair_unique
    · rw [← C.assoc, C.pair_fst, C.pair_fst]
    · exact ((Pull.var _ _).comp py).tm
  have pr := ((Pull.sub _ _).unComp eq hε).castL
    (homotopyBody_sub T.functions T.identities g f C.fst a)
  have sm := (sy.sub (@C.fst Γ X)).path
    (T.functions.app (T.functions.sub f C.fst) (T.functions.app (T.functions.sub g C.fst) a)) a
  obtain ⟨c, _⟩ := h (sm.path _ _) (Pull.idTy T.identities pl pr)
    (T.identities.refl (T.identities.refl y))
  exact ⟨assemble T.products T.sums T.identitySubstitution f g η ε (T.products.lam c)⟩

/-- The two constructor maps need only agree after projecting to the base. -/
theorem sameBase {i : C.Sub Δ (C.ext Γ X)} {j : C.Sub Δ (C.ext Γ Y)}
    (h : T.Extends i) (k : T.Extends j) (e : C.comp C.fst i = C.comp C.fst j)
    (sx : T.Small X) (sy : T.Small Y) : T.HasTypeEquivalence X Y := by
  let ρ := C.comp C.fst i
  have ey : C.tySub (C.tySub Y C.fst) j = C.tySub Y ρ :=
    (C.tySub_comp _ _ _).trans (congrArg (C.tySub Y) e.symm)
  rw [C.pair_unique ρ (C.castTm (C.tySub_comp X C.fst i) (C.tmSub C.snd i)) i
    rfl (C.castTm_heq _ _).symm] at h
  rw [C.pair_unique ρ (C.castTm ey (C.tmSub C.snd j)) j e.symm (C.castTm_heq _ _).symm] at k
  exact h.equiv k sx sy

end Extends
end LaarakkerOttenVanDenBerg2026.V2.Theory.CoreTheory
