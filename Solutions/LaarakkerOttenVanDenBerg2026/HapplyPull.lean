import Solutions.LaarakkerOttenVanDenBerg2026.PathSquare
import Solutions.LaarakkerOttenVanDenBerg2026.RetractionLaws
import Solutions.LaarakkerOttenVanDenBerg2026.SumExistential

/-! # Substitution of the canonical map from paths to pointwise paths -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}
open InternalPath
namespace Pull
variable {P : DependentProducts C} {I : IdentityTypes C} {J : IdentityElimination C I}
    {X : C.Ty Γ} {X' : C.Ty Δ} {Y : C.Ty (C.ext Γ X)} {Y' : C.Ty (C.ext Δ X')}
    {f g : C.Tm Γ (P.pi X Y)} {f' g' : C.Tm Δ (P.pi X' Y')}

theorem piTy (P : DependentProducts C) (e : C.tySub X σ = X')
    (k : C.tySub Y (C.liftAs σ X X' e) = Y') :
    C.tySub (P.pi X Y) σ = P.pi X' Y' :=
  (P.pi_sub_as _ _ _ _ e).trans (congrArg (P.pi X') k)

theorem ht (I : IdentityTypes C) (e : C.tySub X σ = X')
    (k : C.tySub Y (C.liftAs σ X X' e) = Y') (hf : Pull σ f f') (hg : Pull σ g g') :
    C.tySub (P.homotopyType I f g) σ = P.homotopyType I f' g' :=
  piTy P e (idTy I (hf.eval e k) (hg.eval e k))

theorem piLam {a : C.Tm _ Y} {a' : C.Tm _ Y'} (e : C.tySub X σ = X')
    (h : Pull (C.liftAs σ X X' e) a a') : Pull σ (P.lam a) (P.lam a') :=
  ⟨piTy P e h.ty, P.lam_natural σ e h.ty h.tm⟩

theorem overVar {U : C.Ty Γ} {V : C.Ty Δ} {u : C.Tm Γ U} {v : C.Tm Δ V}
    (h : Pull σ u v) (e : C.tySub X σ = X') :
    Pull (C.liftAs σ X X' e) (C.tmSub u C.fst) (C.tmSub v C.fst) :=
  (sub _ _).unComp (C.liftAs_fst _ _ _ _) (h.comp (sub _ _))

theorem familyLift {U : C.Ty Γ} {V : C.Ty Δ} (e : C.tySub X σ = X')
    (k : C.tySub Y (C.liftAs σ X X' e) = Y') (h : C.tySub U σ = V) :
    C.tySub (C.tySub Y (C.lift C.fst X))
      (C.liftAs (C.liftAs σ U V h) _ _ (lifted h e)) =
      C.tySub Y' (C.lift C.fst X') := by
  have he : C.comp (C.lift C.fst X) (C.liftAs (C.liftAs σ U V h) _ _ (lifted h e)) =
      C.comp (C.liftAs σ _ _ e) (C.lift C.fst X') := by
    apply C.sub_ext
    · rw [← C.assoc, ← C.assoc, C.lift_fst, C.liftAs_fst, C.assoc, C.liftAs_fst,
        ← C.assoc, C.liftAs_fst, C.assoc, C.assoc, C.lift_fst]
    · have h₁ := ((liftVar (A := X) (σ := @C.fst Γ U) rfl).comp (liftVar (lifted h e))).tm
      have h₂ := ((liftVar e).comp (liftVar (σ := @C.fst Δ V) rfl)).tm
      exact h₁.trans h₂.symm
  rw [C.tySub_comp, he, ← C.tySub_comp, k]

theorem pathLifted {a : C.Tm Γ X} {a' : C.Tm Δ X'} (I : IdentityTypes C)
    (h : Pull σ a a') :
    C.tySub (I.basedPath a) (C.liftAs σ _ _ h.ty) = I.basedPath a' :=
  idTy I (h.overVar h.ty) (liftVar h.ty)

theorem elimAs (JS : IdentityEliminationSubstitution I J)
    {a b : C.Tm Γ X} {a' b' : C.Tm Δ X'} (ha : Pull σ a a') (hb : Pull σ b b')
    {p : C.Tm Γ (I.id X a b)} {p' : C.Tm Δ (I.id X' a' b')} (hp : Pull σ p p')
    {M : C.Ty (I.pathContext a)} {M' : C.Ty (I.pathContext a')}
    (hM : C.tySub M (C.liftAs _ _ _ (pathLifted I ha)) = M')
    {d : C.Tm Γ (C.tySub M (I.pathSub a a (I.refl a)))}
    {d' : C.Tm Δ (C.tySub M' (I.pathSub a' a' (I.refl a')))}
    (hd : HEq (C.tmSub d σ) d') :
    Pull σ (J.elim a M d b p) (J.elim a' M' d' b' p') := by
  obtain ⟨e, h⟩ := ha
  subst X'
  cases h
  have he := eq_of_heq hb.tm
  subst b'
  have eq : C.liftAs (C.lift σ X) _ _ (I.basedPath_lift a σ) = I.pathLift a σ := by
    apply C.sub_ext
    · erw [C.liftAs_fst, I.pathLift_fst]
    · exact (C.liftAs_snd _ _ _ _).trans (I.pathLift_snd a σ).tm.symm
  exact elim JS hp ((congrArg (C.tySub M) eq).symm.trans hM) hd

theorem happlyTerm_sub (JS : IdentityEliminationSubstitution I J)
    (e : C.tySub X σ = X') (k : C.tySub Y (C.liftAs σ X X' e) = Y')
    (hf : Pull σ f f') (hg : Pull σ g g')
    {p : C.Tm Γ (I.id _ f g)} {p' : C.Tm Δ (I.id _ f' g')} (hp : Pull σ p p') :
    Pull σ (happlyTerm P I J p) (happlyTerm P I J p') := by
  have h₁ := ((hf.overVar hf.ty).castL (P.pi_sub _ _ _)).castR (P.pi_sub _ _ _)
  have h₂ := ((liftVar hf.ty).castL (P.pi_sub _ _ _)).castR (P.pi_sub _ _ _)
  have he := ht I (lifted hf.ty e) (familyLift e k hf.ty) h₁ h₂
  have hm := lifted (pathLifted I hf) he
  have hr := piLam (P := P) e ((hf.eval e k).refl I)
  have hd := (hr.castL (happlyMotive_sub P I f _ (I.refl f)).symm).castR
    (happlyMotive_sub P I f' _ (I.refl f')).symm
  exact ((elimAs JS hf hg hp (M := happlyMotive P I f) (M' := happlyMotive P I f')
    hm hd.tm).castL _).castR _

theorem happly_sub (JS : IdentityEliminationSubstitution I J) (F : FunctionTypes C)
    (e : C.tySub X σ = X') (k : C.tySub Y (C.liftAs σ X X' e) = Y')
    (hf : Pull σ f f') (hg : Pull σ g g') :
    Pull σ (happly P I J F f g) (happly P I J F f' g') := by
  have d := idTy I hf hg
  have u := ((hf.overVar d).castL (P.pi_sub _ _ _)).castR (P.pi_sub _ _ _)
  have v := ((hg.overVar d).castL (P.pi_sub _ _ _)).castR (P.pi_sub _ _ _)
  have l := idTy I (piTerm f (@C.fst _ (I.id _ f g))) (piTerm g C.fst)
  have r := idTy I (piTerm f' (@C.fst _ (I.id _ f' g'))) (piTerm g' C.fst)
  have hp := ((liftVar d).castL l).castR r
  have h := happlyTerm_sub JS (lifted d e) (familyLift e k d) u v hp
  exact lam d (ht I e k hf hg) ((h.castL _).castR _)

theorem homLift {F : FunctionTypes C} {S : C.Ty Γ} {S' : C.Ty Δ}
    {U : C.Ty Γ} {U' : C.Ty Δ}
    {u : C.Tm Γ (F.arr S U)} {v : C.Tm Γ (F.arr U S)}
    {u' : C.Tm Δ (F.arr S' U')} {v' : C.Tm Δ (F.arr U' S')}
    {l : C.Tm Γ (homotopyType F P I u v)} {l' : C.Tm Δ (homotopyType F P I u' v')}
    (h : Pull σ l l') (e : C.tySub X σ = X') :
    Pull (C.liftAs σ _ _ e) (homotopySub F P I l C.fst) (homotopySub F P I l' C.fst) :=
  ((h.overVar e).castL _).castR _

theorem inverse_pull {F : FunctionTypes C} {S : DependentSums C}
    (SS : DependentSumSubstitution S) (JS : IdentityEliminationSubstitution I J)
    {U V : C.Ty Γ} {U' V' : C.Ty Δ} {u : C.Tm Γ (F.arr U V)} {u' : C.Tm Δ (F.arr U' V')}
    (eu : C.tySub U σ = U') (ev : C.tySub V σ = V') (hu : Pull σ u u')
    {r : C.Tm Γ (isEquiv F P I S J u)} {r' : C.Tm Δ (isEquiv F P I S J u')}
    (hr : HEq (C.tmSub r σ) r') : Pull σ (S.fst r) (S.fst r') := by
  have eg := (F.arr_sub V U σ).trans (congrArg₂ F.arr ev eu)
  have f₁ := hu.liftFn eg
  have g₁ := ((liftVar eg).castL (F.arr_sub _ _ _)).castR (F.arr_sub _ _ _)
  have a₁ := lifted eg eu
  have b₁ := lifted eg ev
  have el := homTy P I f₁ g₁ a₁ b₁
  have f₂ := f₁.liftFn el
  have g₂ := g₁.liftFn el
  have a₂ := lifted el a₁
  have b₂ := lifted el b₁
  have l₂ := ((liftVar el).castL (homotopyType_sub F P I _ _ _)).castR (homotopyType_sub F P I _ _ _)
  have er := homTy P I g₂ f₂ b₂ a₂
  have r₃ := ((liftVar er).castL (homotopyType_sub F P I _ _ _)).castR (homotopyType_sub F P I _ _ _)
  have ec := coherence JS (f₂.liftFn er) (g₂.liftFn er) (lifted er a₂) (lifted er b₂)
    (l₂.homLift er) r₃
  have sig {Λ Ξ : C.Ctx} {A : C.Ty Λ} {A' : C.Ty Ξ} {B : C.Ty (C.ext Λ A)}
      {B' : C.Ty (C.ext Ξ A')} {τ : C.Sub Ξ Λ} (e : C.tySub A τ = A')
      (k : C.tySub B (C.liftAs τ _ _ e) = B') :
      C.tySub (S.sigma A B) τ = S.sigma A' B' :=
    (S.sigma_sub_as _ _ _ _ e).trans (congrArg (S.sigma A') k)
  have he := sig el (sig er ec)
  exact (DependentSums.projections SS (p := r) (p' := r') ⟨sig eg he, hr⟩ eg he).1

theorem funext_apply {X : C.Ty Γ} {X' : C.Ty Δ} {Y : C.Ty (C.ext Γ X)} {Y' : C.Ty (C.ext Δ X')}
    {f g : C.Tm Γ (T.products.pi X Y)} {f' g' : C.Tm Δ (T.products.pi X' Y')}
    {p : C.Tm Γ (T.products.homotopyType T.identities f g)}
    {p' : C.Tm Δ (T.products.homotopyType T.identities f' g')}
    (e : C.tySub X σ = X') (k : C.tySub Y (C.liftAs σ X X' e) = Y')
    (hf : Pull σ f f') (hg : Pull σ g g') (hp : Pull σ p p') :
    Pull σ (T.funext.funextApply p) (T.funext.funextApply p') := by
  have he := idTy T.identities hf hg
  have hu := happly_sub T.identitySubstitution T.functions e k hf hg
  have hr : HEq (C.tmSub (T.funext.isEquiv_happly f g) σ) (T.funext.isEquiv_happly f' g') := by
    subst X' Y'
    have h₁ := (piTerm f σ).unique hf
    have h₂ := (piTerm g σ).unique hg
    subst f' g'
    exact T.funextSubstitution.isEquiv_sub f g σ
  exact (inverse_pull T.sumSubstitution T.identitySubstitution he (ht _ e k hf hg) hu hr).app hp he

end Pull
end LaarakkerOttenVanDenBerg2026.V2.Theory
