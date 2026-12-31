import Definitions.Def_LaarakkerOttenVanDenBerg2026_ModelRevision2

/-! # Function extensionality for the represented K1 model

Equality reflection and uniqueness of paths are used only for the concrete
model. Both endpoints of the canonical map are subterminal in every context.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Interpretation
open Theory.InternalEquivalence
noncomputable section
universe u

namespace Extensionality
variable {Γ : Assembly.{u}} {A B : Ty Γ}

def path {a b : Tm Γ A} (h : a = b) : Tm Γ (identityRules.id A a b) :=
  h ▸ identityRules.refl a

abbrev Thin (X : Ty Γ) : Prop :=
  ∀ {Δ : Assembly.{u}} (σ : Assembly.Hom Δ Γ),
    Subsingleton (Tm Δ (cwf.tySub X σ))

theorem thin_id (a b : Tm Γ A) : Thin (identityRules.id A a b) :=
  fun σ ↦ ⟨identity_proof_unique (A := cwf.tySub A σ)
    (a := cwf.tmSub a σ) (b := cwf.tmSub b σ)⟩

theorem pi_unique {D : Ty (cwf.ext Γ A)} (h : Subsingleton (Tm _ D)) :
    Subsingleton (Tm Γ (products.pi A D)) :=
  ⟨fun f g ↦ (products.eta f).symm.trans
    ((congrArg products.lam (h.elim (products.unlam f) (products.unlam g))).trans
      (products.eta g))⟩

theorem thin_pi {D : Ty (cwf.ext Γ A)} (h : Thin D) :
    Thin (products.pi A D) :=
  fun σ ↦ pi_unique (A := cwf.tySub A σ) (h (cwf.lift σ A))

def hom (h : Thin A) (f : Tm Γ (functions.arr A B)) (g : Tm Γ (functions.arr B A)) :
    Tm Γ (homotopyType functions products identityRules f g) :=
  products.lam (path ((h cwf.fst).elim _ _))

def path₂ {a b : Tm Γ A} (p q : Tm Γ (identityRules.id A a b)) :
    Tm Γ (identityRules.id _ p q) :=
  path (identity_proof_unique p q)

def coh (f : Tm Γ (functions.arr A B)) (g : Tm Γ (functions.arr B A))
    (η : Tm Γ (homotopyType functions products identityRules f g))
    (ε : Tm Γ (homotopyType functions products identityRules g f)) :
    Tm Γ (coherenceType functions products identityRules identityElimination f g η ε) :=
  products.lam (path₂ _ _)

abbrev EquivTy (f : Tm Γ (functions.arr A B)) :=
  isEquiv functions products identityRules sums identityElimination f

def pairSub {X Y : cwf.{u}.Ctx} {D : cwf.Ty X} {E : cwf.Ty (cwf.ext X D)}
    {σ : cwf.Sub Y X} (a : cwf.Tm Y (cwf.tySub D σ))
    (b : cwf.Tm Y (cwf.tySub E (cwf.pair σ a))) :
    cwf.Tm Y (cwf.tySub (sums.sigma D E) σ) :=
  sums.pair (A := cwf.tySub D σ) (B := cwf.tySub E (cwf.lift σ D)) a b

def witness (ha : Thin A) (hb : Thin B)
    (f : Tm Γ (functions.arr A B)) (g : Tm Γ (functions.arr B A)) :
    Tm Γ (EquivTy f) := by
  refine sums.pair g ?_
  refine pairSub (hom ha f g) ?_
  refine pairSub (hom hb g f) ?_
  exact cwf.tmSub (coh _ _ _ _) _

variable {D : Ty (cwf.ext Γ A)}

theorem reflect_homotopy {f g : Tm Γ (products.pi A D)}
    (p : Tm Γ (products.homotopyType identityRules f g)) : f = g :=
  (products.eta f).symm.trans
    ((congrArg products.lam (identity_reflect (products.unlam p))).trans (products.eta g))

def inverse (f g : Tm Γ (products.pi A D)) :
    Tm Γ (functions.arr (products.homotopyType identityRules f g)
      (identityRules.id _ f g)) :=
  functions.lam (path (reflect_homotopy
    (f := products.sub f cwf.fst) (g := products.sub g cwf.fst)
    (@cwf.snd Γ (products.homotopyType identityRules f g))))

def rule : Theory.FunctionExtensionality cwf.{u} functions products sums
    identityRules identityElimination where
  isEquiv_happly f g :=
    witness (thin_id f g) (thin_pi (thin_id (products.unlam f) (products.unlam g)))
      _ (inverse f g)


theorem sigma_unique {E : Ty (cwf.ext Γ A)} (ha : Subsingleton (Tm Γ A))
    (he : ∀ a : Tm Γ A, Subsingleton (Tm Γ (cwf.tySub E (cwf.termSub a)))) :
    Subsingleton (Tm Γ (sums.sigma A E)) := by
  refine ⟨fun p q ↦ (sums.eta p).symm.trans (Eq.trans ?_ (sums.eta q))⟩
  have pair_eq (a b : Tm Γ A) (h : a = b)
      (x : Tm Γ (cwf.tySub E (cwf.termSub a))) (y : Tm Γ (cwf.tySub E (cwf.termSub b))) :
      sums.pair a x = sums.pair b y := by
    cases h
    exact congrArg (sums.pair a) ((he a).elim x y)
  exact pair_eq _ _ (ha.elim _ _) _ _

theorem thin_sigma {E : Ty (cwf.ext Γ A)} (ha : Thin A) (he : Thin E) :
    Thin (sums.sigma A E) :=
  fun σ ↦ sigma_unique (E := cwf.tySub E (cwf.lift σ A)) (ha σ)
    (fun a ↦ he (cwf.pair σ a))

theorem thin_equiv (ha : Thin A) (f : Tm Γ (functions.arr A B)) : Thin (EquivTy f) :=
  thin_sigma (thin_pi (fun σ ↦ ha (cwf.comp cwf.fst σ)))
    (thin_sigma (thin_pi (thin_id _ _))
      (thin_sigma (thin_pi (thin_id _ _)) (thin_pi (thin_id _ _))))

theorem top_id {a b : Tm Γ A} (p q : Tm Γ (identityRules.id A a b)) :
    identityRules.id _ p q = fun _ ↦ TypeObj.small (identityPER () ()) := by
  cases identity_proof_unique p q
  exact funext fun γ ↦ congrArg (fun r ↦ TypeObj.small (Assembly.SizedFix.guardPER r))
    (propext (iff_of_true (show p.toFun γ = p.toFun γ from rfl) (show () = () from rfl)))

theorem coh_type {Γ : cwf.{u}.Ctx} {A B : cwf.Ty Γ} (f : cwf.Tm Γ (functions.arr A B)) (g : cwf.Tm Γ (functions.arr B A))
    (η : cwf.Tm Γ (homotopyType functions products identityRules f g))
    (ε : cwf.Tm Γ (homotopyType functions products identityRules g f)) :
    coherenceType functions products identityRules identityElimination f g η ε =
      products.pi A (fun _ ↦ TypeObj.small (identityPER () ())) :=
  congrArg (products.pi A) (top_id _ _)

theorem sub_equiv {Δ : Assembly.{u}} (f : Tm Γ (functions.arr A B))
    (σ : Assembly.Hom Δ Γ) :
    cwf.tySub (EquivTy f) σ = EquivTy (functions.sub f σ) := by
  simp only [EquivTy, isEquiv, coh_type]
  rfl

theorem equiv_natural {Δ : Assembly.{u}} (ha : Thin A) (hb : Thin B)
    {f : Tm Γ (functions.arr A B)} (σ : Assembly.Hom Δ Γ)
    {g : Tm Δ (functions.arr (cwf.tySub A σ) (cwf.tySub B σ))}
    (p : Tm Γ (EquivTy f)) (q : Tm Δ (EquivTy g)) :
    HEq (cwf.tmSub p σ) q := by
  have ht : Thin (functions.arr A B) :=
    thin_pi (fun τ ↦ hb (cwf.comp cwf.fst τ))
  have hg : functions.sub f σ = g := (ht σ).elim _ _
  have he : cwf.tySub (EquivTy f) σ = EquivTy g :=
    (sub_equiv f σ).trans (congrArg EquivTy hg)
  exact (cwf.castTm_heq he (cwf.tmSub p σ)).symm.trans (heq_of_eq
    ((thin_equiv (fun τ ↦ ha (cwf.comp σ τ)) g cwf.id).elim _ q))

theorem natural : Theory.FunctionExtensionalitySubstitution functions.{u} products sums
    identityRules identityElimination rule where
  isEquiv_sub f g σ :=
    equiv_natural (thin_id f g) (thin_pi (thin_id (products.unlam f) (products.unlam g)))
      σ (rule.isEquiv_happly f g) (rule.isEquiv_happly (products.sub f σ) (products.sub g σ))

end Extensionality
end
end LaarakkerOttenVanDenBerg2026.V2.Interpretation
