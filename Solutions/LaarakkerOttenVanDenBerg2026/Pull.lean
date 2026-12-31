import Definitions.Def_LaarakkerOttenVanDenBerg2026_TheoryRevision2

/-! # Substitution of terms with explicit type transport

This relation records both equations needed to compare a substituted term
with a term in the new context. No injectivity of the term family is used.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx}

structure Pull (σ : C.Sub Δ Γ) {A : C.Ty Γ} {A' : C.Ty Δ}
    (a : C.Tm Γ A) (a' : C.Tm Δ A') : Prop where
  ty : C.tySub A σ = A'
  tm : HEq (C.tmSub a σ) a'

namespace Pull
variable {σ : C.Sub Δ Γ} {τ : C.Sub Θ Δ}
    {A B : C.Ty Γ} {A' B' : C.Ty Δ} {A'' : C.Ty Θ}
    {a b : C.Tm Γ A} {a' b' : C.Tm Δ A'} {a'' : C.Tm Θ A''}

theorem sub (a : C.Tm Γ A) (σ : C.Sub Δ Γ) : Pull σ a (C.tmSub a σ) :=
  ⟨rfl, HEq.rfl⟩

theorem ident (a : C.Tm Γ A) : Pull C.id a a := ⟨C.tySub_id _, C.tmSub_id _⟩

theorem comp (h : Pull σ a a') (k : Pull τ a' a'') :
    Pull (C.comp σ τ) a a'' :=
  ⟨(C.tySub_comp _ _ _).symm.trans ((congrArg (fun X ↦ C.tySub X τ) h.ty).trans k.ty),
    (C.tmSub_comp _ _ _).symm.trans ((C.tmSub_heq h.ty h.tm τ).trans k.tm)⟩

theorem unComp {ρ : C.Sub Θ Γ} (h : Pull σ a a') (e : C.comp σ τ = ρ)
    (k : Pull ρ a a'') : Pull τ a' a'' := by
  subst ρ
  exact ⟨(congrArg (fun X ↦ C.tySub X τ) h.ty.symm).trans
    ((C.tySub_comp _ _ _).trans k.ty),
    (C.tmSub_heq h.ty.symm h.tm.symm τ).trans ((C.tmSub_comp _ _ _).trans k.tm)⟩

theorem castL (h : Pull σ a a') (e : A = B) : Pull σ (C.castTm e a) a' := by
  cases e
  exact h

theorem castR (h : Pull σ a a') (e : A' = B') : Pull σ a (C.castTm e a') := by
  cases e
  exact h

theorem unique {y : C.Tm Δ A'} (h : Pull σ a a') (k : Pull σ a y) : a' = y :=
  eq_of_heq (h.tm.symm.trans k.tm)

theorem var (σ : C.Sub Δ Γ) (a : C.Tm Δ (C.tySub A σ)) :
    Pull (C.pair σ a) C.snd a :=
  ⟨C.tySub_fst_pair A A σ a, C.pair_snd σ a⟩

theorem over {x : C.Tm Δ (C.tySub B σ)} (h : Pull σ a a') :
    Pull (C.pair σ x) (C.tmSub a C.fst) a' :=
  (sub a _).unComp (C.pair_fst _ _) h

theorem varAt (a : C.Tm Γ A) : Pull (C.termSub a) C.snd a :=
  ⟨C.tySub_fst_termSub _ _, C.termSub_snd _⟩

theorem idTy (I : IdentityTypes C) (h : Pull σ a a') (k : Pull σ b b') :
    C.tySub (I.id A a b) σ = I.id A' a' b' :=
  (I.id_sub _ _ _).trans (I.id_congr h.ty h.tm k.tm)

theorem refl (I : IdentityTypes C) (h : Pull σ a a') :
    Pull σ (I.refl a) (I.refl a') := by
  obtain ⟨e, he⟩ := h
  subst A'
  cases he
  exact ⟨I.id_sub _ _ _, I.refl_sub _ _⟩

variable {F : FunctionTypes C} {P : DependentProducts C} {I : IdentityTypes C}
    {f : C.Tm Γ (F.arr A B)} {g : C.Tm Γ (F.arr B A)}
    {f' : C.Tm Δ (F.arr A' B')} {g' : C.Tm Δ (F.arr B' A')}

theorem fn (f : C.Tm Γ (F.arr A B)) (σ : C.Sub Δ Γ) : Pull σ f (F.sub f σ) :=
  ⟨F.arr_sub _ _ _, (F.sub_heq _ _).symm⟩

theorem app (hf : Pull σ f f') (ha : Pull σ a a') (e : C.tySub B σ = B') :
    Pull σ (F.app f a) (F.app f' a') :=
  ⟨e, (heq_of_eq (F.app_sub _ _ _)).trans
    (F.app_congr ha.ty e ((F.sub_heq _ _).trans hf.tm) ha.tm)⟩

theorem piTerm {D : C.Ty (C.ext Γ A)} (p : C.Tm Γ (P.pi A D)) (σ : C.Sub Δ Γ) :
    Pull σ p (P.sub p σ) := ⟨P.pi_sub _ _ _, (P.sub_heq _ _).symm⟩

theorem eval {D : C.Ty (C.ext Γ A)} {D' : C.Ty (C.ext Δ A')}
    {p : C.Tm Γ (P.pi A D)} {q : C.Tm Δ (P.pi A' D')}
    (h : Pull σ p q) (e : C.tySub A σ = A')
    (k : C.tySub D (C.liftAs σ A A' e) = D') :
    Pull (C.liftAs σ A A' e) (P.unlam p) (P.unlam q) := by
  subst A' D'
  exact ⟨rfl, heq_of_eq ((P.unlam_sub p σ).symm.trans
    (congrArg P.unlam (eq_of_heq ((P.sub_heq p σ).trans h.tm))))⟩

theorem liftVar (e : C.tySub A σ = A') :
    Pull (C.liftAs σ A A' e) C.snd C.snd :=
  ⟨(C.tySub_comp _ _ _).trans ((congrArg (C.tySub A) (C.liftAs_fst _ _ _ _)).trans
    ((C.tySub_comp _ _ _).symm.trans (congrArg (fun X ↦ C.tySub X C.fst) e))),
    C.liftAs_snd _ _ _ _⟩

theorem liftFn (h : Pull σ f f')
    {X : C.Ty Γ} {X' : C.Ty Δ} (e : C.tySub X σ = X') :
    Pull (C.liftAs σ X X' e) (F.sub f C.fst) (F.sub f' C.fst) :=
  (fn f _).unComp (C.liftAs_fst _ _ _ _) (h.comp (fn f' _))

theorem lifted {X : C.Ty Γ} {X' : C.Ty Δ} (e : C.tySub X σ = X')
    (ha : C.tySub A σ = A') :
    C.tySub (C.tySub A C.fst) (C.liftAs σ X X' e) = C.tySub A' C.fst := by
  rw [C.tySub_comp, C.liftAs_fst, ← C.tySub_comp, ha]

open InternalEquivalence

theorem homBody (I : IdentityTypes C) (hf : Pull σ f f') (hg : Pull σ g g')
    (ha : C.tySub A σ = A') (hb : C.tySub B σ = B') :
    C.tySub (homotopyBody F I f g) (C.liftAs σ A A' ha) = homotopyBody F I f' g' :=
  idTy I ((hg.liftFn ha).app ((hf.liftFn ha).app (liftVar ha)
    (lifted ha hb)) (lifted ha ha)) (liftVar ha)

theorem homTy (P : DependentProducts C) (I : IdentityTypes C)
    (hf : Pull σ f f') (hg : Pull σ g g')
    (ha : C.tySub A σ = A') (hb : C.tySub B σ = B') :
    C.tySub (homotopyType F P I f g) σ = homotopyType F P I f' g' :=
  (P.pi_sub_as _ _ _ _ ha).trans (congrArg (P.pi A') (homBody I hf hg ha hb))

end Pull
end LaarakkerOttenVanDenBerg2026.V2.Theory
