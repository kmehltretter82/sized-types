import Solutions.LaarakkerOttenVanDenBerg2026.SizedFold

/-! # Naturality of transport and decoding universe paths -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}
open InternalPath
variable {X : C.Ty Γ} {X' : C.Ty Δ} {a b : C.Tm Γ X} {a' b' : C.Tm Δ X'}
    {I : IdentityTypes C} {J : IdentityElimination C I}
    {p : C.Tm Γ (I.id X a b)} {p' : C.Tm Δ (I.id X' a' b')}

namespace Pull

theorem movePath (JS : IdentityEliminationSubstitution I J)
    {B : C.Ty (C.ext Γ X)} {B' : C.Ty (C.ext Δ X')}
    (ha : Pull σ a a') (hb : Pull σ b b') (hp : Pull σ p p')
    (hB : C.tySub B (C.liftAs σ X X' ha.ty) = B')
    {x : C.Tm Γ (C.tySub B (C.termSub a))} {x' : C.Tm Δ (C.tySub B' (C.termSub a'))}
    (hx : Pull σ x x') :
    Pull σ (InternalPath.transport I J B p x) (InternalPath.transport I J B' p' x') := by
  obtain ⟨e, h⟩ := ha
  subst X' B'
  cases h
  have he := eq_of_heq hb.tm
  subst b'
  have hm : C.tySub (transportMotive I B a) (I.pathLift a σ) =
      transportMotive I (C.tySub B (C.lift σ X)) (C.tmSub a σ) := by
    unfold transportMotive
    erw [C.tySub_comp, I.pathLift_fst, C.tySub_comp]
    rfl
  have hd := (hx.castL (transportMotive_sub I B a a (I.refl a)).symm).castR
    (transportMotive_sub I _ (C.tmSub a σ) _ (I.refl _)).symm
  exact ((elim JS hp hm hd.tm).castL (transportMotive_sub _ _ _ _ _)).castR
    (transportMotive_sub _ _ _ _ _)

theorem reverse (JS : IdentityEliminationSubstitution I J)
    (ha : Pull σ a a') (hb : Pull σ b b') (hp : Pull σ p p') :
    Pull σ (InternalPath.symm I J p) (InternalPath.symm I J p') := by
  have he := idTy I (liftVar ha.ty) ((sub a C.fst).unComp
    (C.liftAs_fst _ _ _ ha.ty) (ha.comp (sub _ C.fst)))
  have hu := ((ha.refl I).castL (reverseFamily_sub I a a).symm).castR
    (reverseFamily_sub I a' a').symm
  exact ((movePath JS ha hb hp (B := reverseFamily I a) (B' := reverseFamily I a') he hu).castL
    (reverseFamily_sub I a b)).castR (reverseFamily_sub I a' b')

theorem code {U : Universe C} {A : U.Code Γ} {A' : U.Code Δ} (e : U.sub A σ = A') : Pull σ A A' :=
  ⟨U.type_sub _, (C.castTm_heq _ _).symm.trans (heq_of_eq e)⟩

theorem code_eq {U : Universe C} {A : U.Code Γ} {A' : U.Code Δ} (h : Pull σ A A') :
    U.sub A σ = A' := eq_of_heq ((C.castTm_heq _ _).trans h.tm)

variable {U : Universe C} {A B : U.Code Γ} {A' B' : U.Code Δ}
    {q : C.Tm Γ (I.id (U.type Γ) A B)} {q' : C.Tm Δ (I.id (U.type Δ) A' B')}

theorem decode_path (JS : IdentityEliminationSubstitution I J)
    (ea : U.sub A σ = A') (eb : U.sub B σ = B') (h : Pull σ q q')
    {x : C.Tm Γ (U.el A)} {x' : C.Tm Δ (U.el A')} (hx : Pull σ x x') :
    Pull σ (U.transport I J q x) (U.transport I J q' x') := by
  have eu : U.sub (U.generic Γ) (C.liftAs σ _ _ (U.type_sub σ)) = U.generic Δ :=
    code_eq (((liftVar (U.type_sub σ)).castL (U.type_sub C.fst)).castR (U.type_sub C.fst))
  have k := (hx.castL (U.generic_decode_sub A).symm).castR (U.generic_decode_sub A').symm
  exact ((movePath JS (code ea) (code eb) h (Universe.decode eu) k).castL
    (U.generic_decode_sub B)).castR (U.generic_decode_sub B')

theorem pathArrow (JS : IdentityEliminationSubstitution I J) (F : FunctionTypes C)
    (ea : U.sub A σ = A') (eb : U.sub B σ = B') (h : Pull σ q q') :
    Pull σ (U.pathArrow I J F q) (U.pathArrow I J F q') := by
  have ex := Universe.decode ea
  have ey := Universe.decode eb
  have weak (L : U.Code Γ) (L' : U.Code Δ) (e : U.sub L σ = L') :
      U.sub (U.sub L C.fst) (C.liftAs σ _ _ ex) = U.sub L' C.fst := by
    rw [U.sub_comp, C.liftAs_fst, ← U.sub_comp, e]
  have hp := (sub q C.fst).unComp (C.liftAs_fst _ _ _ ex) (h.comp (sub q' C.fst))
  have hk : Pull (C.liftAs σ _ _ ex) (U.pathSub I q C.fst) (U.pathSub I q' C.fst) :=
    (hp.castL _).castR _
  have hu := decode_path JS (weak A A' ea) (weak B B' eb) hk
    (((liftVar ex).castL (U.el_sub A C.fst)).castR (U.el_sub A' C.fst))
  exact lam ex ey ((hu.castL (U.el_sub B C.fst).symm).castR (U.el_sub B' C.fst).symm)

end Pull
end LaarakkerOttenVanDenBerg2026.V2.Theory
