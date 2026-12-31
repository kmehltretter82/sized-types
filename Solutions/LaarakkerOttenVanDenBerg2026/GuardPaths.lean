import Solutions.LaarakkerOttenVanDenBerg2026.ExtensionalityPaths
import Solutions.LaarakkerOttenVanDenBerg2026.SplitPath

/-! # Turning a bounded family of paths into a path of restrictions -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {X : C.Ty Γ} {G Y : C.Ty (C.ext Γ X)}
    {a b : C.Tm (C.ext Γ X) Y}

def guardPath (u : C.Tm Γ (T.products.pi X (T.functions.arr G (T.identities.id Y a b)))) :
    C.Tm Γ (T.identities.id _ (T.guardFamily X G a) (T.guardFamily X G b)) :=
  T.funext.funextApply (T.products.lam
    (C.castTm (by unfold guardFamily; rw [T.products.beta, T.products.beta])
      (T.underGuard G a b (T.products.unlam u))))

theorem under_refl (U : C.Ty Γ) {V : C.Ty Γ} (x : C.Tm Γ V) :
    Joined T (T.underGuard U x x (T.functions.constFn U (T.identities.refl x)))
      (T.identities.refl (T.functions.constFn U x)) := by
  let f := T.products.lam (A := U) (C.tmSub x C.fst)
  let p := T.products.lam (T.identities.refl (T.products.unlam f))
  have e : HEq (T.functions.constFn U (T.identities.refl x)) p := by
    dsimp only [p, f]
    rw [T.products.beta]
    have aux {M N : C.Ty (C.ext Γ U)} {m : C.Tm _ M} {n : C.Tm _ N}
        (e : M = N) (h : HEq m n) : HEq (T.products.lam m) (T.products.lam n) := by
      cases e; cases h; rfl
    exact (T.functionProducts.lam_eq _).trans (aux (T.identities.id_sub _ _ _)
      (T.identities.refl_sub x _))
  have eq := T.identities.id_congr (T.functionProducts.arr_eq U V).symm
    (T.functionProducts.lam_eq (C.tmSub x C.fst)).symm (T.functionProducts.lam_eq (C.tmSub x C.fst)).symm
  have he : T.underGuard U x x (T.functions.constFn U (T.identities.refl x)) =
      C.castTm eq (T.funext.funextApply (f := f) (g := f) p) := by
    unfold underGuard
    exact congrArg (C.castTm eq) (congrArg (T.functions.app (T.funext.funext f f))
      (eq_of_heq ((C.castTm_heq _ _).trans e)))
  have hr : HEq (T.identities.refl (T.functions.constFn U x)) (T.identities.refl f) := by
    have aux {M N : C.Ty Γ} {m : C.Tm Γ M} {n : C.Tm Γ N}
        (e : M = N) (h : HEq m n) : HEq (T.identities.refl m) (T.identities.refl n) := by
      cases e; cases h; rfl
    exact aux (T.functionProducts.arr_eq _ _) (T.functionProducts.lam_eq _)
  rw [he]
  exact (T.funext_refl f).back (Pull.alignId eq.symm (C.castTm_heq _ _))
    (Pull.alignId eq.symm hr)

theorem guard_refl (X : C.Ty Γ) (G : C.Ty (C.ext Γ X))
    {Y : C.Ty (C.ext Γ X)} (a : C.Tm _ Y) :
    Joined T (T.guardPath (T.guardFamily X G (T.identities.refl a)))
      (T.identities.refl (T.guardFamily X G a)) := by
  refine Joined.trans ?_ (T.funext_refl (T.guardFamily X G a))
  unfold guardPath
  apply Joined.ap (f := T.funext.funext _ _)
  have aux {M : C.Ty (C.ext Γ X)} {s t : C.Tm _ M} (h : Joined T s t) :
      Joined T (T.products.lam s) (T.products.lam t) := by
    apply T.pi_join
    rw [T.products.beta, T.products.beta]; exact h
  apply aux
  have he : T.products.unlam (T.guardFamily X G a) = T.functions.constFn G a := T.products.beta _
  have e := congrArg (fun z ↦ T.identities.id _ z z) he
  have h := T.under_refl G a
  refine Joined.back h (Pull.alignId e ?_) (Pull.alignId e ?_)
  · exact (C.castTm_heq _ _).trans (heq_of_eq
      (congrArg (T.underGuard G a a) (T.products.beta _)))
  · exact (show ∀ {u v : C.Tm _ (T.functions.arr G Y)}, u = v → HEq (T.identities.refl u)
      (T.identities.refl v) from by rintro u _ rfl; rfl) he

end CoreTheory

namespace Pull
variable {X Y : C.Ty Γ} {X' Y' : C.Ty Δ}

theorem underGuard (e : C.tySub X σ = X') {a b : C.Tm Γ Y} {a' b' : C.Tm Δ Y'}
    (ha : Pull σ a a') (hb : Pull σ b b')
    {u : C.Tm Γ (T.functions.arr X (T.identities.id Y a b))}
    {u' : C.Tm Δ (T.functions.arr X' (T.identities.id Y' a' b'))}
    (hu : Pull σ u u') :
    Pull σ (T.underGuard X a b u) (T.underGuard X' a' b' u') := by
  let P := T.products
  let I := T.identities
  have hf := piLam (P := P) e (ha.overVar e)
  have hg := piLam (P := P) e (hb.overVar e)
  have hc {Λ : C.Ctx} (V W : C.Ty Λ) (x y : C.Tm Λ W) :
      T.functions.arr V (I.id W x y) = P.homotopyType I
        (P.lam (A := V) (C.tmSub x C.fst)) (P.lam (C.tmSub y C.fst)) := by
    unfold DependentProducts.homotopyType
    erw [T.functionProducts.arr_eq, I.id_sub, P.beta, P.beta]
  have h := funext_apply (T := T) e (lifted e ha.ty) hf hg
    ((hu.castL (hc X Y a b)).castR (hc X' Y' a' b'))
  exact (h.castL _).castR _

theorem guardPath {G W : C.Ty (C.ext Γ X)} {G' W' : C.Ty (C.ext Δ X')}
    {a b : C.Tm _ W} {a' b' : C.Tm _ W'} (e : C.tySub X σ = X')
    (k : C.tySub G (C.liftAs σ _ _ e) = G')
    (ha : Pull (C.liftAs σ _ _ e) a a') (hb : Pull (C.liftAs σ _ _ e) b b')
    {u : C.Tm Γ (T.products.pi X (T.functions.arr G (T.identities.id W a b)))}
    {u' : C.Tm Δ (T.products.pi X' (T.functions.arr G' (T.identities.id W' a' b')))}
    (hu : Pull σ u u') : Pull σ (T.guardPath u) (T.guardPath u') := by
  have h := hu.eval e (arrTy T k (idTy T.identities ha hb))
  have hp := underGuard (T := T) k ha hb h
  have hf := piLam (P := T.products) e (lam (F := T.functions) k ha.ty (ha.overVar k))
  have hg := piLam (P := T.products) e (lam (F := T.functions) k hb.ty (hb.overVar k))
  unfold CoreTheory.guardPath CoreTheory.guardFamily FunctionTypes.constFn
  exact funext_apply e (arrTy T k ha.ty) hf hg (piLam e ((hp.castL _).castR _))

end Pull
end LaarakkerOttenVanDenBerg2026.V2.Theory
