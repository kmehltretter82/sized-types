import Solutions.LaarakkerOttenVanDenBerg2026.UnfoldingPath

/-! # The formula for the new unfolding witness is contextual -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace Pull
variable {A : C.Ty (C.ext Γ (T.size.type Γ))}
    {A' : C.Ty (C.ext Δ (T.size.type Δ))}
    {x y : C.Tm Γ (T.sectionsTy A)} {x' y' : C.Tm Δ (T.sectionsTy A')}
    {f : C.Tm Γ (T.recStepTy A)} {f' : C.Tm Δ (T.recStepTy A')}

theorem size_unlam (e : C.tySub A (T.size.lift σ) = A') (h : Pull σ x x') :
    Pull (T.size.lift σ) (T.products.unlam x) (T.products.unlam x') :=
  ⟨e, T.size.unlam_subst T.products σ e h.tm⟩

theorem size_lam {a : C.Tm _ A} {a' : C.Tm _ A'} (h : Pull (T.size.lift σ) a a') :
    Pull σ (T.products.lam a) (T.products.lam a') :=
  ⟨(T.size.pi_sub T.products _ _).trans (congrArg (T.products.pi _) h.ty),
    T.size.lam_subst T.products _ h.ty h.tm⟩

theorem boundedTy (e : C.tySub A (T.size.lift σ) = A') :
    C.tySub (T.boundTy A) (T.size.lift σ) = T.boundTy A' :=
  (T.size.bounded_sub T.products T.functions T.sizeSubstitution _ _).trans
    (congrArg T.boundTy e)

theorem restriction (e : C.tySub A (T.size.lift σ) = A') (h : Pull σ x x') :
    Pull (T.size.lift σ) (T.restricted A x) (T.restricted A' x') :=
  ⟨boundedTy e, T.size.restrict_subst T.products T.functions T.sizeSubstitution σ e h.tm⟩

theorem point_ty (e : C.tySub A (T.size.lift σ) = A') (hx : Pull σ x x') (hy : Pull σ y y') :
    C.tySub (T.pointPaths A x y) (T.size.lift σ) = T.pointPaths A' x' y' :=
  idTy T.identities (size_unlam e hx) (size_unlam e hy)

theorem bound_path (e : C.tySub A (T.size.lift σ) = A') (hx : Pull σ x x') (hy : Pull σ y y')
    {r : C.Tm Γ (T.compareTy A x y)} {r' : C.Tm Δ (T.compareTy A' x' y')} (hr : Pull σ r r') :
    Pull (T.size.lift σ) (T.boundPath A x y r) (T.boundPath A' x' y' r') := by
  have k := T.size.type_sub (T.size.lift σ)
  have he := T.size.liftAs_eq_lift (T.size.lift σ)
  have hu := ((sub _ T.size.inner).unComp (T.size.inner_lift σ)
    ((size_unlam e hx).comp (sub _ T.size.inner))).changeSub he.symm
  have hv := ((sub _ T.size.inner).unComp (T.size.inner_lift σ)
    ((size_unlam e hy).comp (sub _ T.size.inner))).changeSub he.symm
  have hb : C.tySub T.size.bound (C.liftAs _ _ _ k) = T.size.bound := by
    rw [he]; exact Universe.decode (T.size.boundCode_sub T.sizeSubstitution σ)
  have hp := restriction (point_ty e hx hy) hr
  exact guardPath k hb hu hv ((hp.castL (T.bound_input A x y)).castR (T.bound_input A' x' y'))

theorem equation (e : C.tySub A (T.size.lift σ) = A') (hf : Pull σ f f') (hx : Pull σ x x') :
    C.tySub (T.eqTy A f x) σ = T.eqTy A' f' x' :=
  T.size.equation_subst T.products T.functions T.sizeSubstitution _ e hf.tm hx.tm

theorem update (e : C.tySub A (T.size.lift σ) = A') (hf : Pull σ f f')
    (hx : Pull σ x x') (hy : Pull σ y y')
    {p : C.Tm Γ (T.eqTy A f x)} {p' : C.Tm Δ (T.eqTy A' f' x')} (hp : Pull σ p p')
    {r : C.Tm Γ (T.compareTy A x y)} {r' : C.Tm Δ (T.compareTy A' x' y')} (hr : Pull σ r r') :
    Pull σ (T.update A f x y p r) (T.update A' f' x' y' p' r') := by
  have hu := size_unlam e hx
  have hv := size_unlam e hy
  have hg := size_unlam (arrTy T (boundedTy e) e) hf
  have hl := hg.app (restriction e hx) e
  have hk := hg.app (restriction e hy) e
  have hd := ap_natural T.identitySubstitution hg (restriction e hx) (restriction e hy) e
    (bound_path e hx hy hr)
  have ht := concat (T := T) hu hl hk (size_unlam (idTy T.identities hu hl) hp) hd
  exact size_lam (T := T) (changeStart (T := T) hu hv hk (size_unlam (point_ty e hx hy) hr) ht)

end Pull
end LaarakkerOttenVanDenBerg2026.V2.Theory
