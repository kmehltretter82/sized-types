import Solutions.LaarakkerOttenVanDenBerg2026.ExistentialAction

/-! # Substitution of existential recursors, pairs and maps -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory.Pull
open ExistentialSizeQuantifier
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ}
    {U : Universe C} {I : IdentityTypes C} {Z : SizeRules C U I}
    {E : ExistentialSizeQuantifier C U I Z} {F : FunctionTypes C}
    {ES : ExistentialSizeSubstitution U I Z E}
    (ET : ExistentialTermSubstitution U I Z E ES)
    {A B : U.Code (C.ext Γ (Z.type Γ))} {A' B' : U.Code (C.ext Δ (Z.type Δ))}

theorem liftElVar {X : U.Code Γ} {X' : U.Code Δ} (e : U.sub X σ = X') :
    Pull (U.liftElAs σ X X' e) C.snd C.snd := by
  rw [U.liftElAs_eq_liftAs]
  exact liftVar _

theorem overLift {X : U.Code Γ} {X' : U.Code Δ} (e : U.sub X σ = X')
    {Y : C.Ty Γ} {Y' : C.Ty Δ} {a : C.Tm Γ Y} {a' : C.Tm Δ Y'} (h : Pull σ a a') :
    Pull (U.liftElAs σ X X' e) (C.tmSub a C.fst) (C.tmSub a' C.fst) :=
  (sub a _).unComp (U.liftElAs_fst _ _ _ _) (h.comp (sub _ _))

theorem exTy (ES : ExistentialSizeSubstitution U I Z E)
    (e : U.sub A (Z.lift σ) = A') : C.tySub (U.el (E.code A)) σ = U.el (E.code A') :=
  Universe.decode ((ES.code_sub A σ).trans (congrArg E.code e))

include ET

theorem ex_pair (e : U.sub A (Z.lift σ) = A') :
    Pull (U.liftElAs (Z.lift σ) A A' e) (E.pair A) (E.pair A') := by
  subst A'
  refine ⟨?_, ET.pair_sub _ _⟩
  rw [C.tySub_comp, C.assoc, U.liftElAs_fst, ← C.assoc, Z.lift_fst, C.assoc,
    ← C.tySub_comp, exTy ES rfl]

theorem ex_elim {M : U.Code (C.ext Γ (U.el (E.code A)))}
    {M' : U.Code (C.ext Δ (U.el (E.code A')))}
    (e : U.sub A (Z.lift σ) = A')
    (m : U.sub M (U.liftElAs σ (E.code A) (E.code A')
      ((ES.code_sub _ _).trans (congrArg E.code e))) = M')
    {b : C.Tm _ (C.tySub (U.el M) (E.pairSub A))}
    {b' : C.Tm _ (C.tySub (U.el M') (E.pairSub A'))}
    (h : HEq (C.tmSub b (U.liftElAs (Z.lift σ) A A' e)) b') :
    Pull (U.liftElAs σ (E.code A) (E.code A') ((ES.code_sub _ _).trans (congrArg E.code e)))
      (E.elim A M b) (E.elim A' M' b') := by
  subst A' M'
  exact ⟨U.el_sub _ _, ET.elim_sub A M b σ b' h⟩

theorem ex_rec {X : U.Code Γ} {X' : U.Code Δ}
    {b : C.Tm _ (C.tySub (U.el X) (base A))}
    {b' : C.Tm _ (C.tySub (U.el X') (base A'))}
    (e : U.sub A (Z.lift σ) = A') (k : U.sub X σ = X')
    (h : Pull (U.liftElAs (Z.lift σ) A A' e) b b') :
    Pull σ (E.recursor F A X b) (E.recursor F A' X' b') := by
  have eh := (ES.code_sub A σ).trans (congrArg E.code e)
  have m : U.sub (U.sub X C.fst) (U.liftElAs σ (E.code A) (E.code A') eh) = U.sub X' C.fst := by
    rw [U.sub_comp, U.liftElAs_fst, ← U.sub_comp, k]
  have baseTy {Λ : C.Ctx} (D : U.Code (C.ext Λ (Z.type Λ))) (Y : U.Code Λ) :
      C.tySub (U.el (U.sub Y C.fst)) (E.pairSub D) = C.tySub (U.el Y) (base D) := by
    erw [← U.el_sub, C.tySub_comp, pairSub, C.pair_fst]
  apply lam (Universe.decode eh) (Universe.decode k)
  rw [← U.liftElAs_eq_liftAs]
  exact ((ex_elim ET e m ((h.castL (baseTy A X).symm).castR (baseTy A' X').symm).tm).castL
    (U.el_sub X C.fst).symm).castR (U.el_sub X' C.fst).symm

theorem ex_pairAt {Λ : C.Ctx} {τ : C.Sub Λ Θ}
    {δ : C.Sub Θ (C.ext Γ (Z.type Γ))} {δ' : C.Sub Λ (C.ext Δ (Z.type Δ))}
    {x : C.Tm Θ (C.tySub (U.el A) δ)} {x' : C.Tm Λ (C.tySub (U.el A') δ')}
    (e : U.sub A (Z.lift σ) = A') (k : C.comp δ τ = C.comp (Z.lift σ) δ')
    (h : Pull τ x x') :
    Pull τ (E.pairAt A δ x) (E.pairAt A' δ' x') := by
  refine (E.pairAt_pull _ _ _).unComp ?_ ((ex_pair ET e).comp (E.pairAt_pull _ _ _))
  apply C.sub_ext
  · rw [← C.assoc, ← C.assoc, C.pair_fst, U.liftElAs_fst, C.assoc, C.pair_fst, k]
  · exact ((var _ _).comp h).tm.trans ((liftElVar e).comp (var _ _)).tm.symm

theorem ex_map {f : SmallHom U F A B} {f' : SmallHom U F A' B'}
    (e : U.sub A (Z.lift σ) = A') (k : U.sub B (Z.lift σ) = B')
    (h : Pull (Z.lift σ) f f') : Pull σ (E.map F A B f) (E.map F A' B' f') := by
  apply ex_rec ET e ((ES.code_sub _ _).trans (congrArg E.code k))
  have hf := (fn f C.fst).unComp (U.liftElAs_fst _ _ _ e) (h.comp (fn f' C.fst))
  have eb : C.tySub (C.tySub (U.el B) C.fst) (U.liftElAs _ _ _ e) =
      C.tySub (U.el B') C.fst := by
    rw [C.tySub_comp, U.liftElAs_fst, ← C.tySub_comp, Universe.decode k]
  exact ex_pairAt ET k (U.liftElAs_fst _ _ _ e) (hf.app (liftElVar e) eb)

end LaarakkerOttenVanDenBerg2026.V2.Theory.Pull
