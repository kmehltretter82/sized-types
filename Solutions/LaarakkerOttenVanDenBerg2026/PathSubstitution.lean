import Solutions.LaarakkerOttenVanDenBerg2026.Pull

/-! # Substitution for based path induction and the action on paths -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ : C.Ctx} {A B : C.Ty Γ}
    {a b : C.Tm Γ A} {I : IdentityTypes C} {J : IdentityElimination C I}

namespace IdentityTypes

theorem pathLift_snd (I : IdentityTypes C) (a : C.Tm Γ A) (σ : C.Sub Δ Γ) :
    Pull (I.pathLift a σ) C.snd C.snd :=
  ⟨(C.tySub_comp _ _ _).trans ((congrArg (C.tySub _) (I.pathLift_fst _ _)).trans
    ((C.tySub_comp _ _ _).symm.trans
      (congrArg (fun X ↦ C.tySub X C.fst) (I.basedPath_lift _ _)))),
    (C.pair_snd _ _).trans (C.castTm_heq _ _)⟩

theorem pathSub_snd (I : IdentityTypes C) (a b : C.Tm Γ A)
    (p : C.Tm Γ (I.id A a b)) : Pull (I.pathSub a b p) C.snd p :=
  ⟨(C.tySub_comp _ _ _).trans ((congrArg (C.tySub _) (I.pathSub_fst _ _ _)).trans
    (I.basedPath_sub _ _)), (C.pair_snd _ _).trans (C.castTm_heq _ _)⟩

theorem path_square (I : IdentityTypes C) (a b : C.Tm Γ A)
    (p : C.Tm Γ (I.id A a b)) (σ : C.Sub Δ Γ)
    (p' : C.Tm Δ (I.id (C.tySub A σ) (C.tmSub a σ) (C.tmSub b σ))) (h : Pull σ p p') :
    C.comp (I.pathLift a σ) (I.pathSub _ _ p') = C.comp (I.pathSub a b p) σ := by
  apply C.sub_ext
  · erw [← C.assoc, ← C.assoc, I.pathLift_fst, I.pathSub_fst, C.assoc, I.pathSub_fst,
      C.lift_termSub]
    apply Eq.symm
    apply C.pair_unique
    · rw [← C.assoc, C.termSub_fst, C.id_comp]
    · exact (C.tmSub_comp C.snd (C.termSub b) σ).symm.trans
        (C.tmSub_heq (C.tySub_fst_termSub _ _) (C.termSub_snd b) σ)
  · exact ((I.pathLift_snd a σ).comp (I.pathSub_snd _ _ p')).tm.trans
      ((I.pathSub_snd a b p).comp h).tm.symm

end IdentityTypes

namespace Pull

theorem elim (JS : IdentityEliminationSubstitution I J)
    {σ : C.Sub Δ Γ} {p : C.Tm Γ (I.id A a b)}
    {p' : C.Tm Δ (I.id (C.tySub A σ) (C.tmSub a σ) (C.tmSub b σ))}
    (hp : Pull σ p p') {M : C.Ty (I.pathContext a)}
    {N : C.Ty (I.pathContext (C.tmSub a σ))}
    (hM : C.tySub M (I.pathLift a σ) = N)
    {d : C.Tm Γ (C.tySub M (I.pathSub a a (I.refl a)))}
    {d' : C.Tm Δ (C.tySub N (I.pathSub (C.tmSub a σ) _ (I.refl (C.tmSub a σ))))}
    (hd : HEq (C.tmSub d σ) d') :
    Pull σ (J.elim a M d b p) (J.elim _ N d' _ p') := by
  subst N
  have he : C.castTm (I.id_sub a b σ) (C.tmSub p σ) = p' :=
    eq_of_heq ((C.castTm_heq _ _).trans hp.tm)
  subst p'
  exact ⟨by rw [C.tySub_comp, C.tySub_comp, I.path_square _ _ _ _ _ hp],
    JS.elim_sub a M d b p σ d' hd⟩


open InternalPath
variable {F : FunctionTypes C} {σ : C.Sub Δ Γ} {f : C.Tm Γ (F.arr A B)}

theorem apMotive_subst (I : IdentityTypes C) (f : C.Tm Γ (F.arr A B))
    (a : C.Tm Γ A) (σ : C.Sub Δ Γ) :
    C.tySub (apMotive F I f a) (I.pathLift a σ) =
      apMotive F I (F.sub f σ) (C.tmSub a σ) := by
  have e : C.tySub (apEndpoint F I f a) (C.lift σ A) =
      apEndpoint F I (F.sub f σ) (C.tmSub a σ) :=
    idTy I ((sub (F.app f a) C.fst).unComp (C.lift_fst σ A)
      (((fn f σ).app (sub a σ) rfl).comp (sub _ C.fst)))
      (((fn f σ).liftFn (X := A) rfl).app (liftVar rfl) (lifted rfl rfl))
  unfold apMotive
  erw [C.tySub_comp, I.pathLift_fst, ← C.tySub_comp, e]

theorem ap_sub (JS : IdentityEliminationSubstitution I J)
    (f : C.Tm Γ (F.arr A B)) (p : C.Tm Γ (I.id A a b)) (σ : C.Sub Δ Γ) :
    Pull σ (ap F I J f p)
      (ap F I J (F.sub f σ) (C.castTm (I.id_sub a b σ) (C.tmSub p σ))) := by
  have hp := (sub p σ).castR (I.id_sub a b σ)
  have hr := ((fn f σ).app (sub a σ) rfl).refl I
  exact ((elim JS hp (apMotive_subst I f a σ)
    ((hr.castL (apMotive_sub F I f a a (I.refl a)).symm).castR
      (apMotive_sub F I (F.sub f σ) (C.tmSub a σ) _ (I.refl _)).symm).tm).castL
    (apMotive_sub F I f a b p)).castR (apMotive_sub _ _ _ _ _ _)

theorem ap_natural (JS : IdentityEliminationSubstitution I J)
    {A' B' : C.Ty Δ} {a' b' : C.Tm Δ A'}
    {f' : C.Tm Δ (F.arr A' B')} {p : C.Tm Γ (I.id A a b)} {p' : C.Tm Δ (I.id A' a' b')}
    (hf : Pull σ f f') (ha : Pull σ a a') (hb : Pull σ b b')
    (e : C.tySub B σ = B') (hp : Pull σ p p') :
    Pull σ (ap F I J f p) (ap F I J f' p') := by
  obtain ⟨eA, h⟩ := ha
  subst A' B'
  cases h
  have e1 := eq_of_heq hb.tm
  have e2 := (fn f σ).unique hf
  subst b' f'
  have e4 := ((sub p σ).castR (I.id_sub a b σ)).unique hp
  subst p'
  exact ap_sub JS f p σ

end Pull
end LaarakkerOttenVanDenBerg2026.V2.Theory
