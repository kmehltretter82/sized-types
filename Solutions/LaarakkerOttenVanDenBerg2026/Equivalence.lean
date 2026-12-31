import Solutions.LaarakkerOttenVanDenBerg2026.PathSubstitution

/-! # Constructing internal half-adjoint equivalences from contextual arrows -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {A B : C.Ty Γ}
    {A' B' : C.Ty Δ} {σ : C.Sub Δ Γ}
    {F : FunctionTypes C} {P : DependentProducts C} {I : IdentityTypes C}
    {J : IdentityElimination C I} {S : DependentSums C}
    {f : C.Tm Γ (F.arr A B)} {g : C.Tm Γ (F.arr B A)}
    {f' : C.Tm Δ (F.arr A' B')} {g' : C.Tm Δ (F.arr B' A')}
    {η : C.Tm Γ (homotopyType F P I f g)} {ε : C.Tm Γ (homotopyType F P I g f)}
    {η' : C.Tm Δ (homotopyType F P I f' g')} {ε' : C.Tm Δ (homotopyType F P I g' f')}

namespace Pull

theorem homAt {ρ : C.Sub Θ Γ} {Θ' : C.Ctx}
    (hf : Pull σ f f') (hg : Pull σ g g')
    (ha : C.tySub A σ = A') (hb : C.tySub B σ = B')
    (hη : Pull σ η η') (δ : C.Sub Θ' Θ)
    {k : C.Sub Θ' Δ} {l : C.Sub Θ' Γ} (e : C.comp σ k = l)
    {x : C.Tm Θ (C.tySub A ρ)} {x' : C.Tm Θ' (C.tySub A' k)}
    (el : C.comp ρ δ = l) (hx : Pull δ x x') :
    Pull δ (homotopyAt F P I f g η ρ x) (homotopyAt F P I f' g' η' k x') := by
  have he : C.comp (C.liftAs σ A A' ha) (C.pair k x') = C.comp (C.pair ρ x) δ := by
    apply C.sub_ext
    · rw [← C.assoc, ← C.assoc, C.liftAs_fst, C.pair_fst, C.assoc, C.pair_fst, e, el]
    · exact ((liftVar ha).comp (var k x')).tm.trans ((var ρ x).comp hx).tm.symm
  exact (((sub (P.unlam η) _).unComp he.symm
    ((hη.eval ha (homBody I hf hg ha hb)).comp (sub _ _))).castL
    (homotopyBody_sub _ _ _ _ _ _)).castR (homotopyBody_sub _ _ _ _ _ _)

theorem coherence (JS : IdentityEliminationSubstitution I J)
    (hf : Pull σ f f') (hg : Pull σ g g')
    (ha : C.tySub A σ = A') (hb : C.tySub B σ = B')
    (hη : Pull σ η η') (hε : Pull σ ε ε') :
    C.tySub (coherenceType F P I J f g η ε) σ = coherenceType F P I J f' g' η' ε' := by
  let δ := C.liftAs σ A A' ha
  have hfx := (hf.liftFn ha).app (liftVar ha) (lifted ha hb)
  have he := hη.eval ha (homBody I hf hg ha hb)
  have hl := ap_natural JS (hf.liftFn ha) ((hg.liftFn ha).app hfx (lifted ha ha))
    (liftVar ha) (lifted ha hb) he
  have hr := homAt hg hf hb ha hε δ (k := C.fst) rfl (C.liftAs_fst σ A A' ha) hfx
  exact (P.pi_sub_as _ _ _ _ ha).trans (congrArg (P.pi A') (idTy I hl hr))

end Pull

namespace InternalEquivalence

def extend (σ : C.Sub Δ Γ) {X : C.Ty Γ} {Y : C.Ty Δ}
    (e : C.tySub X σ = Y) (a : C.Tm Δ Y) : C.Sub Δ (C.ext Γ X) :=
  C.pair σ (C.castTm e.symm a)

theorem newest {X : C.Ty Γ} {Y : C.Ty Δ} (e : C.tySub X σ = Y) (a : C.Tm Δ Y) :
    Pull (extend σ e a) C.snd a :=
  ⟨(C.tySub_fst_pair _ _ _ _).trans e, (C.pair_snd _ _).trans (C.castTm_heq _ _)⟩

def pack (S : DependentSums C) {X : C.Ty Γ} {Y : C.Ty Δ} {D : C.Ty (C.ext Γ X)}
    (e : C.tySub X σ = Y) (a : C.Tm Δ Y)
    (b : C.Tm Δ (C.tySub D (extend σ e a))) :
    C.Tm Δ (C.tySub (S.sigma X D) σ) :=
  C.castTm (S.sigma_sub X D σ).symm
    (S.pair (C.castTm e.symm a)
      (C.castTm ((C.tySub_comp _ _ _).trans
        (congrArg (C.tySub D) (C.lift_termSub σ X (C.castTm e.symm a)))).symm b))

/-- Half-adjoint equivalence data in the new context inhabit the reindexed
equivalence predicate, even if its forward arrow was given generically. -/
def assembleAt (P : DependentProducts C) (S : DependentSums C)
    (JS : IdentityEliminationSubstitution I J)
    (ha : C.tySub A σ = A') (hb : C.tySub B σ = B')
    (hf : Pull σ f f') (g' : C.Tm Δ (F.arr B' A'))
    (l : C.Tm Δ (homotopyType F P I f' g')) (r : C.Tm Δ (homotopyType F P I g' f'))
    (c : C.Tm Δ (coherenceType F P I J f' g' l r)) :
    C.Tm Δ (C.tySub (isEquiv F P I S J f) σ) := by
  let G := F.arr B A
  have eg := (F.arr_sub B A σ).trans (congrArg₂ F.arr hb ha)
  let σ₁ := extend σ eg g'
  have hf₁ := (Pull.fn f (@C.fst Γ G)).unComp (C.pair_fst _ (C.castTm eg.symm g')) hf
  have hg₁ := (newest eg g').castL (F.arr_sub B A C.fst)
  have ha₁ := (C.tySub_fst_pair _ A σ (C.castTm eg.symm g')).trans ha
  have hb₁ := (C.tySub_fst_pair _ B σ (C.castTm eg.symm g')).trans hb
  have el := Pull.homTy P I hf₁ hg₁ ha₁ hb₁
  refine pack S eg g' (pack S el l ?_)
  let xl := C.castTm el.symm l
  let σ₂ := C.pair σ₁ xl
  have hf₂ := (hf₁.over (x := xl)).castL (F.arr_sub _ _ _)
  have hg₂ := (hg₁.over (x := xl)).castL (F.arr_sub _ _ _)
  have ha₂ := (C.tySub_fst_pair _ _ σ₁ xl).trans ha₁
  have hb₂ := (C.tySub_fst_pair _ _ σ₁ xl).trans hb₁
  have hl₂ := (newest el l).castL (homotopyType_sub F P I _ _ C.fst)
  have er := Pull.homTy P I hg₂ hf₂ hb₂ ha₂
  let xr := C.castTm er.symm r
  have hf₃ := (hf₂.over (x := xr)).castL (F.arr_sub _ _ _)
  have hg₃ := (hg₂.over (x := xr)).castL (F.arr_sub _ _ _)
  have ha₃ := (C.tySub_fst_pair _ _ σ₂ xr).trans ha₂
  have hb₃ := (C.tySub_fst_pair _ _ σ₂ xr).trans hb₂
  have hl₃ := (hl₂.over (x := xr)).castL (homotopyType_sub F P I _ _ C.fst)
  have hr₃ := (newest er r).castL (homotopyType_sub F P I _ _ C.fst)
  exact pack S er r (C.castTm (Pull.coherence JS hf₃ hg₃ ha₃ hb₃ hl₃ hr₃).symm c)

def assemble (P : DependentProducts C) (S : DependentSums C)
    (JS : IdentityEliminationSubstitution I J)
    (f : C.Tm Γ (F.arr A B)) (g : C.Tm Γ (F.arr B A))
    (l : C.Tm Γ (homotopyType F P I f g)) (r : C.Tm Γ (homotopyType F P I g f))
    (c : C.Tm Γ (coherenceType F P I J f g l r)) :
    C.Tm Γ (equivalence F P I S J A B) :=
  S.pair f (assembleAt P S JS (C.tySub_fst_termSub A f) (C.tySub_fst_termSub B f)
    ((Pull.varAt f).castL (F.arr_sub A B C.fst)) g l r c)


/-- One of the inverse equations at a generic point, as external equality. -/
def Cancels (F : FunctionTypes C) (f : C.Tm Γ (F.arr A B)) (g : C.Tm Γ (F.arr B A)) :=
  F.app (F.sub g C.fst) (F.app (F.sub f C.fst) C.snd) = C.snd

theorem cancelsTy (I : IdentityTypes C) (h : Cancels F f g) :
    homotopyBody F I f g = I.id (C.tySub A C.fst) C.snd C.snd :=
  congrArg (fun x ↦ I.id _ x C.snd) h

def strictHom (P : DependentProducts C) (I : IdentityTypes C) (h : Cancels F f g) :
    C.Tm Γ (homotopyType F P I f g) :=
  P.lam (C.castTm (cancelsTy I h).symm (I.refl C.snd))

theorem strictBody (P : DependentProducts C) (I : IdentityTypes C) (h : Cancels F f g) :
    HEq (P.unlam (strictHom P I h)) (I.refl (@C.snd Γ A)) :=
  (heq_of_eq (P.beta _)).trans (C.castTm_heq _ _)

theorem strictAt (P : DependentProducts C) (I : IdentityTypes C) (h : Cancels F f g)
    (σ : C.Sub Δ Γ) (a : C.Tm Δ (C.tySub A σ)) :
    HEq (homotopyAt F P I f g (strictHom P I h) σ a) (I.refl a) :=
  (C.castTm_heq _ _).trans
    ((C.tmSub_heq (cancelsTy I h) (strictBody P I h) (C.pair σ a)).trans
      ((Pull.var σ a).refl I).tm)

theorem ap_on_refl (I : IdentityTypes C) (J : IdentityElimination C I)
    (f : C.Tm Γ (F.arr A B)) {a b : C.Tm Γ A} (e : a = b)
    {p : C.Tm Γ (I.id A a b)} (hp : HEq p (I.refl b)) :
    HEq (InternalPath.ap F I J f p) (I.refl (F.app f b)) := by
  subst a
  cases hp
  exact heq_of_eq (InternalPath.ap_refl F I J f b)

/-- A strict pair of inverse arrows determines an internal half-adjoint
equivalence. The coherence is witnessed by reflexivity after computing J. -/
def ofStrict (P : DependentProducts C) (S : DependentSums C)
    (JS : IdentityEliminationSubstitution I J)
    (h : Cancels F f g) (k : Cancels F g f) :
    C.Tm Γ (equivalence F P I S J A B) := by
  have he := (ap_on_refl I J (F.sub f C.fst) h (strictBody P I h)).trans
    (strictAt P I k C.fst (F.app (F.sub f C.fst) C.snd)).symm
  refine assemble P S JS f g (strictHom P I h) (strictHom P I k) (P.lam ?_)
  erw [eq_of_heq he]
  exact I.refl _

end InternalEquivalence
end LaarakkerOttenVanDenBerg2026.V2.Theory
