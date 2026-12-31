import Solutions.LaarakkerOttenVanDenBerg2026.RetractionLaws

/-! # The internal action on paths preserves identities and composition -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}
open InternalPath
namespace CoreTheory
variable (T : CoreTheory C) {X Y Z : C.Ty Γ} {X' Y' : C.Ty Δ}
    (f : Arr T X Y) (x y : C.Tm Γ X)

abbrev pathImage (p : C.Tm Γ (T.identities.id X x y)) :=
  ap T.functions T.identities T.identityElimination f p

def apArrow : Arr T (T.identities.id X x y)
    (T.identities.id Y (T.functions.app f x) (T.functions.app f y)) :=
  let π := @C.fst Γ (T.identities.id X x y)
  let e := Pull.idTy T.identities
    ((Pull.fn f π).app (Pull.sub x π) rfl) ((Pull.fn f π).app (Pull.sub y π) rfl)
  T.functions.lam (C.castTm e.symm
    (T.pathImage (T.functions.sub f π) _ _ (C.castTm (T.identities.id_sub x y π) C.snd)))

theorem apArrow_pull {f' : Arr T X' Y'} {x' y' : C.Tm Δ X'}
    (hf : Pull σ f f') (hx : Pull σ x x') (hy : Pull σ y y') (ey : C.tySub Y σ = Y') :
    Pull σ (T.apArrow f x y) (T.apArrow f' x' y') := by
  let I := T.identities
  let π := @C.fst Γ (I.id X x y)
  let ρ := @C.fst Δ (I.id X' x' y')
  have e := Pull.idTy I hx hy
  have u := (Pull.sub x π).unComp (C.liftAs_fst _ _ _ e) (hx.comp (Pull.sub x' ρ))
  have v := (Pull.sub y π).unComp (C.liftAs_fst _ _ _ e) (hy.comp (Pull.sub y' ρ))
  have hp := ((Pull.liftVar e).castL (I.id_sub x y π)).castR (I.id_sub x' y' ρ)
  have he := Pull.ap_natural T.identitySubstitution (hf.liftFn e) u v (Pull.lifted e ey) hp
  exact Pull.lam e (Pull.idTy I (hf.app hx ey) (hf.app hy ey)) ((he.castL _).castR _)

theorem apArrow_generic :
    let π := @C.fst Γ (T.identities.id X x y)
    HEq (T.functions.app (T.functions.sub (T.apArrow f x y) π) C.snd)
      (T.pathImage (T.functions.sub f π) _ _ (C.castTm (T.identities.id_sub x y π) C.snd)) :=
  (heq_of_eq (T.functions.generic_beta _)).trans (C.castTm_heq _ _)

theorem apArrow_app (p : C.Tm Γ (T.identities.id X x y)) :
    T.functions.app (T.apArrow f x y) p = T.pathImage f x y p := by
  let π := @C.fst Γ (T.identities.id X x y)
  have hf := (Pull.fn f π).unComp (C.termSub_fst p) (Pull.ident f)
  have h (z : C.Tm Γ X) := (Pull.sub z π).unComp (C.termSub_fst p) (Pull.ident z)
  have hp := (Pull.varAt p).castL (T.identities.id_sub x y π)
  have he := Pull.ap_natural T.identitySubstitution hf (h x) (h y) (C.tySub_fst_termSub Y p) hp
  exact eq_of_heq ((T.functions.beta _ p).trans (he.castL _).tm)



theorem id_value (z : C.Tm Γ X) : T.functions.app (T.functions.identity X) z = z :=
  eq_of_heq ((T.functions.beta _ z).trans (C.termSub_snd z))

theorem comp_value (g : Arr T Y Z) (f : Arr T X Y) (z : C.Tm Γ X) :
    T.functions.app (T.functions.compose g f) z = T.functions.app g (T.functions.app f z) := by
  have pf := (Pull.fn f C.fst).unComp (C.termSub_fst z) (Pull.ident f)
  have pg := (Pull.fn g C.fst).unComp (C.termSub_fst z) (Pull.ident g)
  have h := pg.app (pf.app (Pull.varAt z) (C.tySub_fst_termSub Y z)) (C.tySub_fst_termSub Z z)
  exact eq_of_heq ((T.functions.beta _ z).trans h.tm)

theorem path_id_ty :
    T.identities.id X x y = T.identities.id X
      (T.functions.app (T.functions.identity X) x) (T.functions.app (T.functions.identity X) y) := by
  rw [T.id_value, T.id_value]

theorem ap_id (p : C.Tm Γ (T.identities.id X x y)) :
    Joined T (T.pathImage (T.functions.identity X) x y p) (C.castTm (T.path_id_ty x y) p) := by
  let I := T.identities
  let π := I.proj x
  have aux {z : C.Tm Γ X} (q : C.Tm Γ (I.id X x z)) :
      let δ := I.pathSub x z q
      C.tySub (I.id _
        (T.pathImage (T.functions.identity (C.tySub X π)) _ _ (I.witness x))
        (C.castTm (T.path_id_ty _ _) (I.witness x))) δ =
      I.id _ (T.pathImage (T.functions.identity X) _ _ q) (C.castTm (T.path_id_ty _ _) q) := by
    have hu := I.start_at x q
    have hv := I.endpoint_at x q
    have hp := I.witness_at x q
    exact Pull.idTy I (Pull.ap_natural T.identitySubstitution (Pull.identity _ hu.ty)
      hu hv hu.ty hp) ((hp.castL _).castR _)
  apply T.path_induction p (aux (I.refl x)) (aux p)
  apply Joined.of_eq
  unfold pathImage
  erw [ap_refl]
  exact eq_of_heq ((show HEq (I.refl (T.functions.app (T.functions.identity X) x)) (I.refl x) from by
    rw [T.id_value]).trans (C.castTm_heq _ _).symm)

theorem comp_path_ty (g : Arr T Y Z) :
    T.identities.id _ (T.functions.app g (T.functions.app f x)) (T.functions.app g (T.functions.app f y)) =
    T.identities.id _ (T.functions.app (T.functions.compose g f) x)
      (T.functions.app (T.functions.compose g f) y) := by rw [T.comp_value, T.comp_value]

theorem ap_comp (g : Arr T Y Z) (p : C.Tm Γ (T.identities.id X x y)) :
    Joined T (T.pathImage (T.functions.compose g f) x y p)
      (C.castTm (T.comp_path_ty f x y g) (T.pathImage g _ _ (T.pathImage f x y p))) := by
  let I := T.identities
  let π := I.proj x
  let F := T.functions.sub f π
  let G := T.functions.sub g π
  have aux {z : C.Tm Γ X} (q : C.Tm Γ (I.id X x z)) :
      let δ := I.pathSub x z q
      C.tySub (I.id _ (T.pathImage (T.functions.compose G F) _ _ (I.witness x))
        (C.castTm (T.comp_path_ty F _ _ G)
          (T.pathImage G _ _ (T.pathImage F _ _ (I.witness x))))) δ =
      I.id _ (T.pathImage (T.functions.compose g f) x z q)
        (C.castTm (T.comp_path_ty f x z g) (T.pathImage g _ _ (T.pathImage f x z q))) := by
    have hu := I.start_at x q
    have hv := I.endpoint_at x q
    have hp := I.witness_at x q
    have hf := (Pull.fn f π).unComp (I.proj_at x q) (Pull.ident f)
    have hg := (Pull.fn g π).unComp (I.proj_at x q) (Pull.ident g)
    have e (W : C.Ty Γ) : C.tySub (C.tySub W π) (I.pathSub x z q) = W :=
      (C.tySub_comp _ _ _).trans ((congrArg (C.tySub W) (I.proj_at x q)).trans (C.tySub_id _))
    have l := Pull.ap_natural T.identitySubstitution (hg.compose hf (e X) (e Y) (e Z))
      hu hv (e Z) hp
    have r := Pull.ap_natural T.identitySubstitution hg (hf.app hu (e Y)) (hf.app hv (e Y)) (e Z)
      (Pull.ap_natural T.identitySubstitution hf hu hv (e Y) hp)
    exact Pull.idTy I l ((r.castL _).castR _)
  apply T.path_induction p (aux (I.refl x)) (aux p)
  apply Joined.of_eq
  unfold pathImage
  erw [ap_refl, ap_refl, ap_refl]
  exact eq_of_heq ((show HEq (I.refl (T.functions.app (T.functions.compose g f) x))
      (I.refl (T.functions.app g (T.functions.app f x))) from by rw [T.comp_value]).trans
        (C.castTm_heq _ _).symm)

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
