import Solutions.LaarakkerOttenVanDenBerg2026.HapplyPull
import Solutions.LaarakkerOttenVanDenBerg2026.PathAction

/-! # The two homotopies of dependent function extensionality -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}
open InternalPath
namespace CoreTheory
variable (T : CoreTheory C) {X : C.Ty Γ} {Y : C.Ty (C.ext Γ X)}
    (f g : C.Tm Γ (T.products.pi X Y))

theorem happly_app (p : C.Tm Γ (T.identities.id _ f g)) :
    T.functions.app (happly T.products T.identities T.identityElimination T.functions f g) p =
      happlyTerm T.products T.identities T.identityElimination p := by
  let I := T.identities
  let P := T.products
  let π := @C.fst Γ (I.id _ f g)
  have he := C.tySub_fst_termSub X p
  have hk : C.tySub (C.tySub Y (C.lift π X)) (C.liftAs (C.termSub p) _ _ he) = Y := by
    have e : C.comp (C.lift π X) (C.liftAs (C.termSub p) _ _ he) = C.id :=
      C.liftAs_section (C.termSub_fst p) rfl he
    rw [C.tySub_comp, e, C.tySub_id]
  have h (x : C.Tm Γ (P.pi X Y)) :=
    (Pull.piTerm x π).unComp (C.termSub_fst p) (Pull.ident x)
  have u := Pull.happlyTerm_sub T.identitySubstitution he hk (h f) (h g)
    ((Pull.varAt p).castL (Pull.idTy I (Pull.piTerm f π) (Pull.piTerm g π)))
  exact eq_of_heq ((T.functions.beta _ p).trans (u.castL _).tm)

theorem funext_inverse :
    T.CancelsUpToPath (happly T.products T.identities T.identityElimination T.functions f g)
      (T.funext.funext f g) :=
  T.inverse_sub (T.funext.isEquiv_happly f g) (C.tySub_id _) (C.tySub_id _)
    (Pull.ident _) (Pull.ident _)

theorem funext_refl :
    Joined T (T.funext.funextApply (f := f) (g := f)
      (T.products.lam (T.identities.refl (T.products.unlam f)))) (T.identities.refl f) := by
  have h := (T.funext_inverse f f).1.applyTo (T.identities.refl f)
  rw [T.comp_value, T.id_value, T.happly_app, happlyTerm_refl] at h
  exact h

theorem pointwise_funext (p : C.Tm Γ (T.products.homotopyType T.identities f g)) :
    Joined T (happlyTerm T.products T.identities T.identityElimination (T.funext.funextApply p)) p := by
  have h := (T.funext_inverse f g).2.applyTo p
  rw [T.comp_value, T.id_value, T.happly_app] at h
  exact h

theorem pi_join {f g : C.Tm Γ (T.products.pi X Y)}
    (h : Joined T (T.products.unlam f) (T.products.unlam g)) : Joined T f g :=
  h.elim fun p ↦ ⟨T.funext.funextApply (T.products.lam p)⟩

theorem pi_point {f g : C.Tm Γ (T.products.pi X Y)}
    (h : Joined T f g) : Joined T (T.products.unlam f) (T.products.unlam g) :=
  h.elim fun p ↦ ⟨T.products.unlam (happlyTerm T.products T.identities T.identityElimination p)⟩

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
