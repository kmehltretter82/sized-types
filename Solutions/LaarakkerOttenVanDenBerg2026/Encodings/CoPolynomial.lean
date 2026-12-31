import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.CoFiber

/-! The canonical universal comparison for the literal polynomial data. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

open Parametricity
namespace Poly
variable (T : CoreTheory C) (A : T.univ.Code Γ)

variable (B : T.univ.Code (C.ext Γ (T.univ.el A))) (Z : T.Family Γ)

abbrev zn := T.argFamily A Z
abbrev outF := T.coSlot B (T.boxObj (zn T A Z))
abbrev allAction :=
  action T (T.fixSize A) (nextB T A B) (T.fixSize (T.all.code Z)) (T.boxObj Z) (T.psi Z)

theorem switch_post :
    Pull (invSwap T A)
      (childMap T (T.fixSize A) (nextB T A B) (T.fixSize (T.all.code Z)) (T.boxObj Z) (T.psi Z))
      (T.coPost B (T.limits (zn T A Z))) :=
  let δ := invSwap T A
  let π := @C.fst Γ (T.univ.el A)
  let ρ := @C.fst _ (T.univ.el (T.fixSize A))
  have hz : T.univ.sub Z (T.size.lift π) = zn T A Z := rfl
  have eq : C.comp ρ δ = T.size.lift π := interchangeInverse_fst T.size A
  have e (U : T.Family Γ) {V : T.Family (C.ext Γ (T.univ.el A))}
      (h : T.univ.sub U (T.size.lift π) = V) : T.univ.sub (T.univ.sub U ρ) δ = V :=
    (T.univ.sub_comp _ _ _).trans ((congrArg (T.univ.sub _) eq).trans h)
  T.post_pull (undo T A B rfl) (e _ (T.sub_fixed (T.all_sub hz))) (e _ (T.subBox hz))
    ((Pull.small (T.psi Z) ρ).unComp eq (T.psi_sub hz))

theorem coFiber (h : ParametricityAxioms T.functions T.products T.sums
    T.identities T.identityElimination T.univ T.small T.size T.ex T.all
    T.sizeSubstitution T.smallSubstitution T.allSubstitution T.exSubstitution)
    (L : T.univ.Code (C.ext Γ (T.univ.el A))) (el : L = T.small.arrow B (T.all.code (zn T A Z))) :
    ∃ g : C.Tm _ (T.hom L (T.all.code (outF T A B Z))), T.Invertible g ∧
      Pull (invSwap T A)
        (childMap T (T.fixSize A) (nextB T A B) (T.fixSize (T.all.code Z)) (T.boxObj Z) (T.psi Z))
        (T.down g) :=
  match L, el with
  | _, rfl =>
    let u := T.limits (zn T A Z)
    have hu := (T.inverse_iff_equiv u).mpr ⟨h.allLt (zn T A Z)⟩
    let e := T.small.arrow_sub T.smallSubstitution B (T.all.code (zn T A Z)) C.fst
    let m := C.castTm (congrArg (fun V ↦ T.hom V (outF T A B Z)) e).symm (T.coPost B u)
    have p : Pull (invSwap T A)
        (childMap T (T.fixSize A) (nextB T A B) (T.fixSize (T.all.code Z)) (T.boxObj Z) (T.psi Z)) m :=
      (switch_post T A B Z).castR _
    ⟨T.coAct B u, T.coAct_inv B u hu, (T.down_up m).symm ▸ p⟩

theorem all_family (h : ParametricityAxioms T.functions T.products T.sums
    T.identities T.identityElimination T.univ T.small T.size T.ex T.all
    T.sizeSubstitution T.smallSubstitution T.allSubstitution T.exSubstitution)
    {O : T.univ.Code Γ} (eo : O = Polynomial.code T.small A B (T.all.code Z))
    (e : T.fixSize O =
      Polynomial.code T.small (T.fixSize A) (nextB T A B) (T.fixSize (T.all.code Z))) :
    T.Invertible (T.packAll e (allAction T A B Z)) :=
  match O, eo with
  | _, rfl =>
    let V := T.fixSize (T.all.code Z)
    let U := T.boxObj Z
    let L := slots T A B (T.all.code Z)
    let H := outF T A B Z
    let δ := interchange T.size A
    let π := @C.fst Γ (T.univ.el A)
    have er : T.univ.sub (T.fixSize B) δ = nextB T A B :=
      (T.univ.sub_comp _ _ _).trans (congrArg (T.univ.sub B) (interchange_fst T.size A))
    have hz : T.univ.sub Z (T.size.lift π) = zn T A Z := rfl
    have eq := swap_slots T A B (T.all.code Z) _ rfl
    have ew := T.arr_code_sub er (switch T A U (T.subBox hz))
    have el : L = T.small.arrow B (T.all.code (zn T A Z)) := congrArg (T.small.arrow B) (T.all_sub hz)
    (coFiber T A B Z h L el).elim fun g hg ↦
      all_diagram T A L H eq ew e (allAction T A B Z)
        (childMap T (T.fixSize A) (nextB T A B) V U (T.psi Z)) g
        (split_action T (T.fixSize A) (nextB T A B) V U (T.psi Z)) hg.2 hg.1
        ((T.inverse_iff_equiv _).mpr ⟨h.allSigma A H⟩)


theorem compare_all_at (h : ParametricityAxioms T.functions T.products T.sums
    T.identities T.identityElimination T.univ T.small T.size T.ex T.all
    T.sizeSubstitution T.smallSubstitution T.allSubstitution T.exSubstitution)
    {O : T.univ.Code Γ} (eo : O = Polynomial.code T.small A B (T.all.code Z))
    {A' : T.Family Γ} {B' : T.univ.Code (C.ext _ (T.univ.el A'))}
    (ea : T.fixSize A = A')
    (eb : T.univ.sub B (T.univ.liftElAs (@C.fst Γ (T.size.type Γ)) A A' ea) = B')
    (e : T.fixSize O = Polynomial.code T.small A' B' (T.fixSize (T.all.code Z))) :
    T.Invertible (T.packAll e
      (action T A' B' (T.fixSize (T.all.code Z)) (T.boxObj Z) (T.psi Z))) :=
  match A', ea, B', eb with
  | _, rfl, _, rfl => all_family T A B Z h eo e

theorem literal_all_inverse (h : ParametricityAxioms T.functions T.products T.sums
    T.identities T.identityElimination T.univ T.small T.size T.ex T.all
    T.sizeSubstitution T.smallSubstitution T.allSubstitution T.exSubstitution) :
    T.Invertible (T.genericAllMap (data T A B)) :=
  let π := @C.fst Γ (T.fam (Δ := Γ))
  let Z := T.gen (Δ := Γ)
  let δ := @C.fst _ (T.size.type (C.ext Γ (T.fam (Δ := Γ))))
  let P := (data T A B).reindex π
  let O := P.obj C.id (T.all.code Z)
  have eo : O = (data T A B).obj π (T.all.code Z) :=
    congrArg (fun τ ↦ (data T A B).obj τ (T.all.code Z)) (C.comp_id π)
  have e : T.fixSize O = P.obj δ (T.fixSize (T.all.code Z)) :=
    (P.obj_sub C.id (T.all.code Z) δ).trans (congrArg (fun τ ↦ P.obj τ _) (C.id_comp δ))
  have p := compare_all_at T (T.univ.sub A π) (T.univ.sub B (T.univ.liftEl π A)) Z h eo
    (T.univ.sub_comp A π δ) (reindexed T A B (δ := π) (τ := δ) rfl) e
  have eq := map_eq T A B (C.comp π δ) (T.fixSize (T.all.code Z)) (T.boxObj Z) (T.psi Z)
  (congrArg (fun f ↦ T.Invertible (T.packAll e f)) eq).mpr p

end Poly

theorem ParametricTheory.polynomial_all_comparison (P : ParametricTheory C) :
    P.toCoreTheory.PolynomialAllInverse :=
  fun _ A B ↦ Poly.literal_all_inverse P.toCoreTheory A B P.parametricity

end LaarakkerOttenVanDenBerg2026.V2.Theory
