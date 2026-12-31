import Definitions.Def_LaarakkerOttenVanDenBerg2026_TheoryRevision2

/-! # The center of the internal type of fixed points

Work in an arbitrary core theory. All transports here are along
substitution equations in its category with families.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ : C.Ctx}

namespace DependentProducts

variable (P : DependentProducts C)

theorem lam_natural {X : C.Ty Γ} {Y : C.Ty (C.ext Γ X)}
    {X' : C.Ty Δ} {Y' : C.Ty (C.ext Δ X')}
    (σ : C.Sub Δ Γ) (hx : C.tySub X σ = X')
    (hy : C.tySub Y (C.liftAs σ X X' hx) = Y')
    {b : C.Tm (C.ext Γ X) Y} {b' : C.Tm (C.ext Δ X') Y'}
    (hb : HEq (C.tmSub b (C.liftAs σ X X' hx)) b') :
    HEq (C.tmSub (P.lam b) σ) (P.lam b') := by
  subst X' Y'
  exact (C.castTm_heq (P.pi_sub X Y σ) _).symm.trans
    ((heq_of_eq (P.lam_sub b σ)).trans (heq_of_eq (congrArg P.lam (eq_of_heq hb))))

theorem unlam_natural {X : C.Ty Γ} {Y : C.Ty (C.ext Γ X)}
    {X' : C.Ty Δ} {Y' : C.Ty (C.ext Δ X')}
    (σ : C.Sub Δ Γ) (hx : C.tySub X σ = X')
    (hy : C.tySub Y (C.liftAs σ X X' hx) = Y')
    {b : C.Tm Γ (P.pi X Y)} {b' : C.Tm Δ (P.pi X' Y')}
    (hb : HEq (C.tmSub b σ) b') :
    HEq (C.tmSub (P.unlam b) (C.liftAs σ X X' hx)) (P.unlam b') := by
  subst X' Y'
  exact heq_of_eq ((P.unlam_sub b σ).symm.trans
    (congrArg P.unlam (eq_of_heq ((P.sub_heq b σ).trans hb))))

end DependentProducts

namespace FunctionTypes

def constFn (F : FunctionTypes C) (X : C.Ty Γ) {Y : C.Ty Γ} (y : C.Tm Γ Y) :
    C.Tm Γ (F.arr X Y) :=
  F.lam (C.tmSub y C.fst)

theorem const_natural (F : FunctionTypes C) {X Y : C.Ty Γ} {X' Y' : C.Ty Δ}
    (σ : C.Sub Δ Γ) (hx : C.tySub X σ = X') (hy : C.tySub Y σ = Y')
    {y : C.Tm Γ Y} {y' : C.Tm Δ Y'} (h : HEq (C.tmSub y σ) y') :
    HEq (C.tmSub (F.constFn X y) σ) (F.constFn X' y') := by
  subst X' Y'
  cases h
  have e := C.tmSub_comp y C.fst (C.lift σ X)
  rw [C.lift_fst] at e
  exact (F.sub_heq _ _).symm.trans (heq_of_eq
    (F.lam_sub _ σ _ (e.trans (C.tmSub_comp y σ C.fst).symm)))

end FunctionTypes

namespace SizeRules
variable {U : Universe C} {I : IdentityTypes C} (Z : SizeRules C U I)
    (P : DependentProducts C) (F : FunctionTypes C)

theorem unlam_subst {X : C.Ty (C.ext Γ (Z.type Γ))} {Y : C.Ty (C.ext Δ (Z.type Δ))}
    (σ : C.Sub Δ Γ) (hX : C.tySub X (Z.lift σ) = Y)
    {f : C.Tm Γ (P.pi (Z.type Γ) X)} {g : C.Tm Δ (P.pi (Z.type Δ) Y)}
    (hf : HEq (C.tmSub f σ) g) :
    HEq (C.tmSub (P.unlam f) (Z.lift σ)) (P.unlam g) := by
  rw [← Z.liftAs_eq_lift] at hX ⊢
  exact P.unlam_natural σ (Z.type_sub σ) hX hf

theorem lam_subst {X : C.Ty (C.ext Γ (Z.type Γ))} {Y : C.Ty (C.ext Δ (Z.type Δ))}
    (σ : C.Sub Δ Γ) (hX : C.tySub X (Z.lift σ) = Y)
    {f : C.Tm _ X} {g : C.Tm _ Y}
    (hf : HEq (C.tmSub f (Z.lift σ)) g) :
    HEq (C.tmSub (P.lam f) σ) (P.lam g) := by
  rw [← Z.liftAs_eq_lift] at hX hf
  exact P.lam_natural σ (Z.type_sub σ) hX hf

theorem restrict_subst (ZS : SizeSubstitution U I Z)
    {X : C.Ty (C.ext Γ (Z.type Γ))} {Y : C.Ty (C.ext Δ (Z.type Δ))}
    (σ : C.Sub Δ Γ) (hX : C.tySub X (Z.lift σ) = Y)
    {f : C.Tm Γ (P.pi (Z.type Γ) X)} {g : C.Tm Δ (P.pi (Z.type Δ) Y)}
    (hf : HEq (C.tmSub f σ) g) :
    HEq (C.tmSub (Z.restrict P F f) (Z.lift σ)) (Z.restrict P F g) := by
  have hb : C.tySub Z.bound (Z.lift (Z.lift σ)) = Z.bound :=
    (U.el_sub Z.boundCode _).trans (congrArg U.el (Z.boundCode_sub ZS σ))
  have hi : C.tySub (C.tySub X Z.inner) (Z.lift (Z.lift σ)) = C.tySub Y Z.inner := by
    rw [C.tySub_comp, Z.inner_lift, ← C.tySub_comp, hX]
  have e := C.tmSub_comp (P.unlam f) Z.inner (Z.lift (Z.lift σ))
  rw [Z.inner_lift] at e
  have h := e.trans ((C.tmSub_comp (P.unlam f) (Z.lift σ) Z.inner).symm.trans
    (C.tmSub_heq hX (Z.unlam_subst P σ hX hf) Z.inner))
  exact Z.lam_subst P (Z.lift σ)
    ((F.arr_sub _ _ _).trans (congrArg₂ F.arr hb hi)) (F.const_natural _ hb hi h)


theorem equation_subst (ZS : SizeSubstitution U I Z)
    {X : C.Ty (C.ext Γ (Z.type Γ))} {Y : C.Ty (C.ext Δ (Z.type Δ))}
    (σ : C.Sub Δ Γ) (hX : C.tySub X (Z.lift σ) = Y)
    {f : C.Tm Γ (P.pi (Z.type Γ) (F.arr (Z.bounded P F X) X))}
    {g : C.Tm Δ (P.pi (Z.type Δ) (F.arr (Z.bounded P F Y) Y))}
    {a : C.Tm Γ (P.pi (Z.type Γ) X)} {b : C.Tm Δ (P.pi (Z.type Δ) Y)}
    (hf : HEq (C.tmSub f σ) g) (ha : HEq (C.tmSub a σ) b) :
    C.tySub (Z.fixedPointEquation P F X f a) σ = Z.fixedPointEquation P F Y g b := by
  have hb := (Z.bounded_sub P F ZS X σ).trans (congrArg (Z.bounded P F) hX)
  have he := (F.arr_sub _ _ _).trans (congrArg₂ F.arr hb hX)
  have hu := Z.unlam_subst P σ he hf
  unfold fixedPointEquation
  rw [Z.pi_sub, I.id_sub, F.app_sub]
  exact congrArg (P.pi _) (I.id_congr hX (Z.unlam_subst P σ hX ha)
    (F.app_congr hb hX ((F.sub_heq _ _).trans hu) (Z.restrict_subst P F ZS σ hX ha)))

theorem lift_retract (σ : C.Sub Δ Γ) (τ : C.Sub Γ Δ) (h : C.comp σ τ = C.id) :
    C.comp (Z.lift σ) (Z.lift τ) = C.id := by
  apply Z.hom_ext
  · rw [← C.assoc, Z.lift_fst, C.assoc, Z.lift_fst, ← C.assoc, h, C.id_comp, C.comp_id]
  · rw [← Z.sub_comp, Z.generic_sub_lift, Z.generic_sub_lift, Z.sub_id]

/-- The family of equations over the generic section. -/
def equations (ZS : SizeSubstitution U I Z)
    (X : C.Ty (C.ext Γ (Z.type Γ)))
    (f : C.Tm Γ (P.pi (Z.type Γ) (F.arr (Z.bounded P F X) X))) :
    C.Ty (C.ext Γ (P.pi (Z.type Γ) X)) :=
  let σ := @C.fst Γ (P.pi (Z.type Γ) X)
  Z.fixedPointEquation P F (C.tySub X (Z.lift σ))
    (C.castTm (Z.step_sub P F ZS X σ) (C.tmSub f σ))
    (C.castTm (Z.pi_sub P X σ) C.snd)

theorem equations_at (ZS : SizeSubstitution U I Z)
    (X : C.Ty (C.ext Γ (Z.type Γ)))
    (f : C.Tm Γ (P.pi (Z.type Γ) (F.arr (Z.bounded P F X) X)))
    (a : C.Tm Γ (P.pi (Z.type Γ) X)) :
    C.tySub (Z.equations P F ZS X f) (C.termSub a) = Z.fixedPointEquation P F X f a := by
  let σ := @C.fst Γ (P.pi (Z.type Γ) X)
  have hx : C.tySub (C.tySub X (Z.lift σ)) (Z.lift (C.termSub a)) = X := by
    rw [C.tySub_comp, Z.lift_retract σ _ (C.termSub_fst a), C.tySub_id]
  exact Z.equation_subst P F ZS (C.termSub a) hx
    ((C.tmSub_heq (Z.step_sub P F ZS X σ).symm (C.castTm_heq _ _) _).trans
      (C.tmSub_fst_termSub f a))
    ((C.tmSub_heq (Z.pi_sub P X σ).symm (C.castTm_heq _ _) _).trans (C.termSub_snd a))

end SizeRules


namespace CoreTheory

variable (T : CoreTheory C) (A : C.Ty (C.ext Γ (T.size.type Γ)))
    (f : C.Tm Γ (T.products.pi (T.size.type Γ)
      (T.functions.arr (T.size.bounded T.products T.functions A) A)))

abbrev Solutions := T.size.fixedPointSolutions T.products T.functions T.sums
  T.sizeSubstitution A f

/-- The center carries the computation witness of recursion itself. -/
def center : C.Tm Γ (T.Solutions A f) :=
  T.sums.pair (B := T.size.equations T.products T.functions T.sizeSubstitution A f)
    (T.recursion.fix A f)
    (C.castTm (T.size.equations_at T.products T.functions T.sizeSubstitution A f _).symm
      (T.recursion.beta A f))

theorem center_fst : T.sums.fst (T.center A f) = T.recursion.fix A f :=
  T.sums.fst_pair _ _

theorem center_snd : HEq (T.sums.snd (T.center A f)) (T.recursion.beta A f) :=
  (T.sums.snd_pair _ _).trans (C.castTm_heq _ _)

def equation (x : C.Tm Γ (T.Solutions A f)) :
    C.Tm Γ (T.size.fixedPointEquation T.products T.functions A f (T.sums.fst x)) :=
  C.castTm (T.size.equations_at T.products T.functions T.sizeSubstitution A f _)
    (T.sums.snd x)

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory

namespace LaarakkerOttenVanDenBerg2026.V2.Theory.CoreTheory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ : C.Ctx} (T : CoreTheory C)

def concat {A : C.Ty Γ} {a b c : C.Tm Γ A}
    (p : C.Tm Γ (T.identities.id A a b)) (q : C.Tm Γ (T.identities.id A b c)) :
    C.Tm Γ (T.identities.id A a c) :=
  C.castTm (T.identities.basedPath_sub a c)
    (InternalPath.transport T.identities T.identityElimination (T.identities.basedPath a) q
      (C.castTm (T.identities.basedPath_sub a b).symm p))

/-- A pointwise path under a guard gives equality of the two constant arrows.
The guard may be empty. -/
def underGuard (X : C.Ty Γ) {Y : C.Ty Γ} (a b : C.Tm Γ Y)
    (u : C.Tm Γ (T.functions.arr X (T.identities.id Y a b))) :
    C.Tm Γ (T.identities.id (T.functions.arr X Y)
      (T.functions.constFn X a) (T.functions.constFn X b)) := by
  let l := T.products.lam (A := X) (C.tmSub a C.fst)
  let r := T.products.lam (A := X) (C.tmSub b C.fst)
  have he : T.functions.arr X (T.identities.id Y a b) =
      T.products.homotopyType T.identities l r := by
    rw [T.functionProducts.arr_eq, T.identities.id_sub, DependentProducts.homotopyType]
    simp only [l, r, T.products.beta]
  exact C.castTm (T.identities.id_congr (T.functionProducts.arr_eq X Y).symm
    (T.functionProducts.lam_eq _).symm (T.functionProducts.lam_eq _).symm)
    (T.funext.funextApply (f := l) (g := r) (C.castTm he u))

/-- Pull the preceding construction to a new context. -/
def underGuardAt (X : C.Ty Γ) {Y : C.Ty Γ} (a b : C.Tm Γ Y) (σ : C.Sub Δ Γ)
    (u : C.Tm Δ (C.tySub (T.functions.arr X (T.identities.id Y a b)) σ)) :
    C.Tm Δ (T.identities.id (C.tySub (T.functions.arr X Y) σ)
      (C.tmSub (T.functions.constFn X a) σ) (C.tmSub (T.functions.constFn X b) σ)) := by
  have he := (T.functions.arr_sub X _ σ).trans
    (congrArg (T.functions.arr _) (T.identities.id_sub a b σ))
  exact C.castTm (T.identities.id_congr (T.functions.arr_sub X Y σ)
    (T.functions.const_natural σ rfl rfl HEq.rfl)
    (T.functions.const_natural σ rfl rfl HEq.rfl)).symm
    (T.underGuard _ _ _ (C.castTm he u))


def guardFamily (X : C.Ty Γ) (G : C.Ty (C.ext Γ X))
    {Y : C.Ty (C.ext Γ X)} (a : C.Tm _ Y) :=
  T.products.lam (T.functions.constFn G a)

def guardFamilyPath (X : C.Ty Γ) (G : C.Ty (C.ext Γ X))
    {Y : C.Ty (C.ext Γ X)} (a b : C.Tm _ Y) (σ : C.Sub Δ Γ)
    (u : C.Tm Δ (C.tySub
      (T.products.pi X (T.functions.arr G (T.identities.id Y a b))) σ)) :
    C.Tm Δ (T.identities.id (C.tySub (T.products.pi X (T.functions.arr G Y)) σ)
      (C.tmSub (T.guardFamily X G a) σ) (C.tmSub (T.guardFamily X G b) σ)) := by
  let l := T.guardFamily X G a
  let r := T.guardFamily X G b
  let p := C.castTm (T.products.pi_sub _ _ σ) u
  have he : T.products.homotopyType T.identities
      (T.products.sub l σ) (T.products.sub r σ) =
      T.products.pi (C.tySub X σ)
        (T.identities.id (C.tySub (T.functions.arr G Y) (C.lift σ X))
          (C.tmSub (T.functions.constFn G a) (C.lift σ X))
          (C.tmSub (T.functions.constFn G b) (C.lift σ X))) := by
    simp only [DependentProducts.homotopyType, T.products.unlam_sub, l, r,
      guardFamily, T.products.beta]
  exact C.castTm (T.identities.id_congr (T.products.pi_sub _ _ σ)
    (T.products.sub_heq l σ).symm (T.products.sub_heq r σ).symm).symm
    (T.funext.funextApply (f := T.products.sub l σ) (g := T.products.sub r σ)
      (C.castTm he.symm (T.products.lam
        (T.underGuardAt G a b (C.lift σ X) (T.products.unlam p)))))

variable (A : C.Ty (C.ext Γ (T.size.type Γ)))
    (f : C.Tm Γ (T.products.pi (T.size.type Γ)
      (T.functions.arr (T.size.bounded T.products T.functions A) A)))
    (a b : C.Tm Γ (T.products.pi (T.size.type Γ) A))

abbrev pointPaths := T.identities.id A (T.products.unlam a) (T.products.unlam b)

def restrictionPath {Θ : C.Ctx} (σ : C.Sub Θ (C.ext Γ (T.size.type Γ)))
    (u : C.Tm Θ (C.tySub
      (T.size.bounded T.products T.functions (T.pointPaths A a b)) σ)) :
    C.Tm Θ (T.identities.id (C.tySub (T.size.bounded T.products T.functions A) σ)
      (C.tmSub (T.size.restrict T.products T.functions a) σ)
      (C.tmSub (T.size.restrict T.products T.functions b) σ)) := by
  have he := congrArg (fun D ↦ T.products.pi (T.size.type (C.ext Γ (T.size.type Γ)))
    (T.functions.arr T.size.bound D))
    (T.identities.id_sub (T.products.unlam a) (T.products.unlam b) T.size.inner)
  exact T.guardFamilyPath _ T.size.bound (C.tmSub (T.products.unlam a) T.size.inner)
    (C.tmSub (T.products.unlam b) T.size.inner) σ
    (C.castTm (congrArg (fun D ↦ C.tySub D σ) he) u)


def equationAt {Θ : C.Ctx} (σ : C.Sub Θ (C.ext Γ (T.size.type Γ)))
    (p : C.Tm Γ (T.size.fixedPointEquation T.products T.functions A f a)) :
    C.Tm Θ (T.identities.id (C.tySub A σ) (C.tmSub (T.products.unlam a) σ)
      (T.functions.app (T.functions.sub (T.products.unlam f) σ)
        (C.tmSub (T.size.restrict T.products T.functions a) σ))) := by
  have he := T.identities.id_sub (T.products.unlam a)
    (T.functions.app (T.products.unlam f) (T.size.restrict T.products T.functions a)) σ
  rw [T.functions.app_sub] at he
  exact C.castTm he (C.tmSub (T.products.unlam p) σ)

/-- The path step in Lemma 1. Start with the first unfolding, act on the
path between the two restrictions, and reverse the second unfolding. -/
def pathStep (p : C.Tm Γ (T.size.fixedPointEquation T.products T.functions A f a))
    (q : C.Tm Γ (T.size.fixedPointEquation T.products T.functions A f b)) :
    C.Tm Γ (T.products.pi (T.size.type Γ)
      (T.functions.arr (T.size.bounded T.products T.functions (T.pointPaths A a b))
        (T.pointPaths A a b))) :=
  T.products.lam (T.functions.lam
    (C.castTm (T.identities.id_sub (T.products.unlam a) (T.products.unlam b) C.fst).symm
      (T.concat (T.concat (T.equationAt A f a C.fst p)
        (InternalPath.ap T.functions T.identities T.identityElimination
          (T.functions.sub (T.products.unlam f) C.fst) (T.restrictionPath A a b C.fst C.snd)))
        (InternalPath.symm T.identities T.identityElimination (T.equationAt A f b C.fst q)))))

def comparison (p : C.Tm Γ (T.size.fixedPointEquation T.products T.functions A f a))
    (q : C.Tm Γ (T.size.fixedPointEquation T.products T.functions A f b)) :
    C.Tm Γ (T.products.homotopyType T.identities a b) :=
  T.recursion.fix (T.pointPaths A a b) (T.pathStep A f a b p q)

def comparisonPath (p : C.Tm Γ (T.size.fixedPointEquation T.products T.functions A f a))
    (q : C.Tm Γ (T.size.fixedPointEquation T.products T.functions A f b)) :
    C.Tm Γ (T.identities.id _ a b) :=
  T.funext.funextApply (T.comparison A f a b p q)

/-- The pointwise path itself satisfies the recursive path equation. -/
def comparisonBeta (p : C.Tm Γ (T.size.fixedPointEquation T.products T.functions A f a))
    (q : C.Tm Γ (T.size.fixedPointEquation T.products T.functions A f b)) :
    C.Tm Γ (T.size.fixedPointEquation T.products T.functions (T.pointPaths A a b)
      (T.pathStep A f a b p q) (T.comparison A f a b p q)) :=
  T.recursion.beta _ _

/-- All solutions agree on their first projection, in internal identity. -/
theorem first_projection_unique (x y : C.Tm Γ (T.Solutions A f)) :
    Nonempty (C.Tm Γ (T.identities.id _ (T.sums.fst x) (T.sums.fst y))) :=
  ⟨T.comparisonPath A f _ _ (T.equation A f x) (T.equation A f y)⟩

end LaarakkerOttenVanDenBerg2026.V2.Theory.CoreTheory
