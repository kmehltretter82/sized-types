import Solutions.LaarakkerOttenVanDenBerg2026.SmallElimination

/-! # A strict retraction with a homotopy in the other direction

The triangle need not hold for the given homotopy. We obtain a new one
by transporting a pair consisting of a path and its triangle witness.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ : C.Ctx} {A B : C.Ty Γ}
    {F : FunctionTypes C} {P : DependentProducts C} {I : IdentityTypes C}
    {J : IdentityElimination C I} {S : DependentSums C}
    {f : C.Tm Γ (F.arr A B)} {g : C.Tm Γ (F.arr B A)}
    {σ : C.Sub Δ Γ}

namespace InternalEquivalence

theorem cancel_at (h : Cancels F f g) (σ : C.Sub Δ Γ) (x : C.Tm Δ (C.tySub A σ)) :
    F.app (F.sub g σ) (F.app (F.sub f σ) x) = x := by
  have pf := (Pull.fn f C.fst).unComp (C.pair_fst σ x) (Pull.fn f σ)
  have pg := (Pull.fn g C.fst).unComp (C.pair_fst σ x) (Pull.fn g σ)
  have px := Pull.var σ x
  have u := pg.app (pf.app px (C.tySub_fst_pair _ _ _ _)) (C.tySub_fst_pair _ _ _ _)
  unfold Cancels at h
  rw [h] at u
  exact u.unique px

theorem move (J : IdentityElimination C I) (M : C.Ty (C.ext Γ A))
    {a b : C.Tm Δ (C.tySub A σ)} (p : C.Tm Δ (I.id _ a b))
    (x : C.Tm Δ (C.tySub M (C.pair σ a))) :
    Nonempty (C.Tm Δ (C.tySub M (C.pair σ b))) := by
  have e (z : C.Tm Δ (C.tySub A σ)) :
      C.tySub (C.tySub M (C.lift σ A)) (C.termSub z) = C.tySub M (C.pair σ z) := by
    rw [C.tySub_comp, C.lift_termSub]
  exact ⟨C.castTm (e b) (InternalPath.transport I J _ p (C.castTm (e a).symm x))⟩

open InternalPath

variable {a b : C.Tm Γ A} {r : C.Tm Γ (I.id B (F.app f a) (F.app f b))}

def triangleFamily (I : IdentityTypes C) (J : IdentityElimination C I)
    (f : C.Tm Γ (F.arr A B)) {a b : C.Tm Γ A} (r : C.Tm Γ (I.id B (F.app f a) (F.app f b))) :
    C.Ty (C.ext Γ (I.id A a b)) :=
  I.id _ (ap F I J (F.sub f C.fst) (C.castTm (I.id_sub a b C.fst) C.snd))
    (C.castTm (by rw [I.id_sub, F.app_sub, F.app_sub]; rfl) (C.tmSub r C.fst))

theorem triangle_at (JS : IdentityEliminationSubstitution I J)
    {A' B' : C.Ty Δ} {a' b' : C.Tm Δ A'}
    {f' : C.Tm Δ (F.arr A' B')} {r' : C.Tm Δ (I.id B' (F.app f' a') (F.app f' b'))}
    (hf : Pull σ f f') (ha : Pull σ a a') (hb : Pull σ b b') (eb : C.tySub B σ = B')
    (hr : Pull σ r r') (p : C.Tm Δ (I.id A' a' b')) :
    C.tySub (triangleFamily I J f r) (extend σ (Pull.idTy I ha hb) p) =
      I.id _ (ap F I J f' p) r' := by
  let q := C.castTm (Pull.idTy I ha hb).symm p
  have hp := (newest (Pull.idTy I ha hb) p).castL (I.id_sub a b C.fst)
  have hu := (hf.over (x := q)).castL (F.arr_sub _ _ _)
  have hl := Pull.ap_natural JS hu (ha.over (x := q)) (hb.over (x := q))
    ((C.tySub_fst_pair _ _ _ _).trans eb) hp
  exact Pull.idTy I hl ((hr.over (x := q)).castL _)

theorem triangle_term (JS : IdentityEliminationSubstitution I J)
    (r : C.Tm Γ (I.id B (F.app f a) (F.app f b))) (p : C.Tm Γ (I.id A a b)) :
    C.tySub (triangleFamily I J f r) (C.termSub p) = I.id _ (ap F I J f p) r :=
  triangle_at JS (Pull.ident f) (Pull.ident a) (Pull.ident b) (C.tySub_id _) (Pull.ident r) p

theorem adjust (S : DependentSums C) (JS : IdentityEliminationSubstitution I J)
    (P : DependentProducts C) (h : Cancels F g f)
    (w : C.Tm (C.ext Γ A) (homotopyBody F I f g)) :
    Nonempty (C.Tm Γ (equivalence F P I S J A B)) := by
  let σ := @C.fst Γ A
  let f' := F.sub f σ
  let g' := F.sub g σ
  let x := @C.snd Γ A
  let y := F.app f' x
  let a := F.app g' y
  let D := I.id _ a x
  let ε := strictHom P I h
  let r := homotopyAt F P I g f ε σ y
  let R := triangleFamily I J f' (a := a) (b := x) r
  let M := S.sigma D R
  let δ := C.pair σ a
  have pf := (Pull.fn f σ).unComp (C.pair_fst σ a) (Pull.fn f σ)
  have pg := (Pull.fn g σ).unComp (C.pair_fst σ a) (Pull.fn g σ)
  have px := Pull.var σ a
  have eb := C.tySub_fst_pair A B σ a
  have ey : F.app f' a = y := cancel_at h σ y
  have py : Pull δ y y := by
    have e := pf.app px eb
    erw [ey] at e
    exact e
  have pa : Pull δ a a := pg.app py px.ty
  have pr : Pull δ r (I.refl (F.app f' a)) := by
    have e := py.refl I
    refine (congrArg (fun z ↦ Pull δ r (I.refl z)) ey).mpr ?_
    exact ⟨(congrArg (fun z ↦ C.tySub (I.id _ z y) δ) ey).trans e.ty,
      (C.tmSub_heq (congrArg (fun z ↦ I.id _ z y) ey) (strictAt P I h σ y) δ).trans e.tm⟩
  have et := triangle_at JS pf pa px eb pr (I.refl a)
  rw [ap_refl] at et
  let z : C.Tm _ (C.tySub M δ) := pack S (Pull.idTy I pa px) (I.refl a)
    (C.castTm et.symm (I.refl _))
  have u := move J M (a := a) (b := x) w z
  change Nonempty (C.Tm _ (C.tySub M (C.pair C.fst C.snd))) at u
  rw [C.pair_fst_snd, C.tySub_id] at u
  obtain ⟨m⟩ := u
  let p := S.fst m
  have c := C.castTm (triangle_term JS r p) (S.snd m)
  refine ⟨assemble P S JS f g (P.lam p) ε (P.lam ?_)⟩
  erw [P.beta]
  exact c

end InternalEquivalence
end LaarakkerOttenVanDenBerg2026.V2.Theory
