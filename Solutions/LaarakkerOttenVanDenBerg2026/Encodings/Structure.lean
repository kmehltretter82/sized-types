import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Adjointify
import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Box

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {T : CoreTheory C}
open InternalEquivalence ArrowLifting EncodingFixpoints
namespace CoreTheory
variable (T : CoreTheory C) {X Y : C.Ty Γ} {σ : C.Sub Δ Γ}
    (D : WildEndofunctor T.univ T.functions T.identities Γ)

/-! Transfer from sized initiality in the generic ordinary algebra context.
The retraction is on the full morphism types, including both square proofs. -/

theorem retract_iff_contractible
    (hy : Nonempty (C.Tm Γ (contractible T.products T.sums T.identities Y))) :
    T.Retract X Y ↔ Nonempty (C.Tm Γ (contractible T.products T.sums T.identities X)) :=
  ⟨fun h ↦ h.contract hy, fun hx ↦ hx.elim fun x ↦ hy.elim fun y ↦
    let a := T.sums.fst x
    let b := T.sums.fst y
    let f := T.functions.constFn X b
    let g := T.functions.constFn Y a
    let π := @C.fst Γ X
    let v := T.functions.app (T.functions.sub f π) C.snd
    let e := (Pull.evalSub T.functions (C.tmSub a C.fst) v).unique (Pull.sub a π).over
    have q : Joined T (C.tmSub a π) C.snd :=
      ⟨T.products.unlam (C.castTm (T.contractible_at a) (T.sums.snd x))⟩
    ⟨f, g, Joined.funext ((Joined.of_eq ((T.functions.comp_at g f π C.snd).trans e)).trans
      (q.trans (Joined.of_eq (T.functions.id_at π C.snd).symm)))⟩⟩

abbrev algBase :=
  C.comp (@C.fst Γ (T.univ.type Γ)) (@C.fst _ D.algebraStructureType)

abbrev muHom (h : T.WeaklyCommutesExists D) :=
  AlgebraOver.homType T.sums
    (show AlgebraOver D (T.algBase D) from C.id_comp (T.algBase D) ▸ (muAlgebra T D h).over.sub (T.algBase D))
    D.genericAlgebra

abbrev sizedMuHom :=
  Sized.AlgebraOver.homType (T.muOver D (T.algBase D))
    (QuantifierAdjunction.constantAlgebra T D D.genericAlgebra)

theorem sizedMuHom_contractible :
    Nonempty (C.Tm _ (contractible T.products T.sums T.identities (T.sizedMuHom D))) :=
  T.sized_hom_contractible D _ _ (fun A f ↦ T.lemma_1 A f) (T.mu_over_inverse D _)

theorem encoding_iff_retract (h : T.WeaklyCommutesExists D) :
    T.InductiveEncoding D h ↔ T.Retract (T.muHom D h) (T.sizedMuHom D) :=
  let e := T.retract_iff_contractible (X := T.muHom D h) (T.sizedMuHom_contractible D)
  ⟨fun k ↦ k.1.elim fun z ↦ e.mpr ⟨T.products.unlam (T.products.unlam z)⟩,
    fun k ↦ ⟨(e.mp k).elim (fun z ↦ ⟨T.products.lam (T.products.lam z)⟩), T.mu_isEquiv D h⟩⟩

theorem coencoding_iff_terminal (h : T.WeaklyCommutesAll D) :
    T.CoinductiveEncoding D h ↔
      Nonempty ((nuCoalgebra T D h).IsTerminal T.products T.sums) :=
  ⟨And.left, fun k ↦ ⟨k, T.nu_isEquiv D h⟩⟩

theorem needs_exists_commutation (p : T.PolynomialInductiveEncodings) :
    Poly.ExistsCommutation T :=
  fun Γ A B ↦ (p Γ A B).elim fun _ k ↦ k.2.elim fun h _ ↦
    let W := fun V : InternalFunctorData T.univ T.functions Γ ↦
      C.Tm Γ (WeakCommutation.existsType T.size T.functions T.small
        T.identityElimination T.ex V)
    ⟨cast (congrArg W k.1) h⟩

theorem needs_all_commutation (p : T.PolynomialCoinductiveEncodings) :
    Poly.AllCommutation T :=
  fun Γ A B ↦ (p Γ A B).elim fun _ k ↦ k.2.elim fun h _ ↦
    let W := fun V : InternalFunctorData T.univ T.functions Γ ↦
      C.Tm Γ (WeakCommutation.allType T.size T.functions T.small
        T.identityElimination T.all T.sizeSubstitution T.smallSubstitution T.allSubstitution V)
    ⟨cast (congrArg W k.1) h⟩

def MuComparison : Prop :=
  ∀ (Γ : C.Ctx) (F : WildEndofunctor T.univ T.functions T.identities Γ)
    (h : T.WeaklyCommutesExists F), T.Retract (T.muHom F h) (T.sizedMuHom F)

theorem theorem_11_iff :
    ((∀ (Γ : C.Ctx) (F : WildEndofunctor T.univ T.functions T.identities Γ)
      (h : T.WeaklyCommutesExists F), T.InductiveEncoding F h) ∧
      T.PolynomialInductiveEncodings) ↔
    (T.MuComparison ∧ Poly.ExistsCommutation T) :=
  ⟨fun k ↦ ⟨fun Γ F h ↦ (T.encoding_iff_retract F h).mp (k.1 Γ F h),
      T.needs_exists_commutation k.2⟩,
    fun k ↦
      have enc (Γ : C.Ctx) (F : WildEndofunctor T.univ T.functions T.identities Γ)
          (h : T.WeaklyCommutesExists F) : T.InductiveEncoding F h :=
        (T.encoding_iff_retract F h).mpr (k.1 Γ F h)
      ⟨enc, Poly.inductive_corollary T k.2 enc⟩⟩

def SizedTerminal : Prop :=
  ∀ (Γ : C.Ctx) (F : WildEndofunctor T.univ T.functions T.identities Γ),
    Nonempty (sizedNuCoalgebra T F).IsTerminal

def ConstantCoalgebraLift : Prop :=
  ∀ (Γ Δ : C.Ctx) (F : WildEndofunctor T.univ T.functions T.identities Γ)
    (σ : C.Sub Δ Γ) (A B : CoalgebraOver F σ),
    Nonempty (C.Tm Δ (QuantifierAdjunction.constantCoalgebraMorphismLiftType T F A B))

def UniversalCoalgebraLift : Prop :=
  ∀ (Γ Δ : C.Ctx) (F : WildEndofunctor T.univ T.functions T.identities Γ)
    (σ : C.Sub Δ Γ)
    (h : C.Tm Δ (WeakCommutation.allType T.size T.functions T.small
      T.identityElimination T.all T.sizeSubstitution T.smallSubstitution T.allSubstitution
      (F.toInternalFunctorData.reindex σ)))
    (A B : Sized.CoalgebraOver T F σ),
    Nonempty (C.Tm Δ (QuantifierAdjunction.allMorphismLiftType T F h A B))

def NuTerminal : Prop :=
  ∀ (Γ : C.Ctx) (F : WildEndofunctor T.univ T.functions T.identities Γ)
    (h : T.WeaklyCommutesAll F), Nonempty ((nuCoalgebra T F h).IsTerminal T.products T.sums)

theorem coinductive_infrastructure_iff :
    T.CoinductiveInfrastructure ↔
    T.SizedTerminal ∧ T.ConstantCoalgebraLift ∧ T.UniversalCoalgebraLift :=
  ⟨fun h ↦ ⟨fun Γ F ↦ (h.2.1 Γ F).2, h.2.2.2.1, h.2.2.2.2.2⟩,
    fun k ↦ ⟨T.box_laws, fun Γ F ↦ ⟨T.lifted_box_laws F, k.1 Γ F⟩, T.constant_laws,
      k.2.1, T.all_laws, k.2.2⟩⟩

theorem theorem_23_iff :
    (T.CoinductiveInfrastructure ∧
      (∀ (Γ : C.Ctx) (F : WildEndofunctor T.univ T.functions T.identities Γ)
        (h : T.WeaklyCommutesAll F), T.CoinductiveEncoding F h) ∧
      T.PolynomialCoinductiveEncodings) ↔
    ((T.SizedTerminal ∧ T.ConstantCoalgebraLift ∧ T.UniversalCoalgebraLift) ∧
      T.NuTerminal ∧ Poly.AllCommutation T) :=
  ⟨fun k ↦ ⟨T.coinductive_infrastructure_iff.mp k.1,
      fun Γ F h ↦ (k.2.1 Γ F h).1, T.needs_all_commutation k.2.2⟩,
    fun k ↦
      have enc (Γ : C.Ctx) (F : WildEndofunctor T.univ T.functions T.identities Γ)
          (h : T.WeaklyCommutesAll F) : T.CoinductiveEncoding F h :=
        (T.coencoding_iff_terminal F h).mpr (k.2.1 Γ F h)
      ⟨T.coinductive_infrastructure_iff.mpr k.1, enc, Poly.coinductive_corollary T k.2.2 enc⟩⟩



/-- Once a two-sided inverse is given in the generic family context, abstraction
and adjointification supply the entire quantified weak commutation term. -/
theorem inverse_iff_equiv (f : Arr T X Y) :
    T.Invertible f ↔ Nonempty (C.Tm Γ (isEquiv T.functions T.products T.identities
      T.sums T.identityElimination f)) :=
  ⟨T.adjointify, fun k ↦ k.elim fun p ↦
    ⟨T.sums.fst p, T.inverse_sub p (C.tySub_id X) (C.tySub_id Y)
      (Pull.ident f) (Pull.ident _)⟩⟩

abbrev genericExistsMap (F : InternalFunctorData T.univ T.functions Γ) :=
  WeakCommutation.existsCan T.size T.functions T.small T.ex (F.reindex C.fst)
    (SizedFamily.generic T.size T.products)

abbrev genericAllMap (F : InternalFunctorData T.univ T.functions Γ) :=
  WeakCommutation.allCan T.size T.functions T.small T.all
    T.sizeSubstitution T.smallSubstitution T.allSubstitution (F.reindex C.fst)
    (SizedFamily.generic T.size T.products)

theorem exists_iff_inverse : Nonempty (T.WeaklyCommutesExists D) ↔
    T.Invertible (T.genericExistsMap D.toInternalFunctorData) :=
  let e := T.inverse_iff_equiv (T.genericExistsMap D.toInternalFunctorData)
  ⟨fun k ↦ k.elim fun p ↦ e.mpr ⟨T.products.unlam p⟩,
   fun k ↦ (e.mp k).elim fun p ↦ ⟨T.products.lam p⟩⟩

theorem all_iff_inverse : Nonempty (T.WeaklyCommutesAll D) ↔
    T.Invertible (T.genericAllMap D.toInternalFunctorData) :=
  let e := T.inverse_iff_equiv (T.genericAllMap D.toInternalFunctorData)
  ⟨fun k ↦ k.elim fun p ↦ e.mpr ⟨T.products.unlam p⟩,
   fun k ↦ (e.mp k).elim fun p ↦ ⟨T.products.lam p⟩⟩

def PolynomialExistsInverse : Prop :=
  ∀ (Γ : C.Ctx) (A : T.univ.Code Γ) (B : T.univ.Code (C.ext Γ (T.univ.el A))),
    T.Invertible (T.genericExistsMap (Poly.data T A B))

def PolynomialAllInverse : Prop :=
  ∀ (Γ : C.Ctx) (A : T.univ.Code Γ) (B : T.univ.Code (C.ext Γ (T.univ.el A))),
    T.Invertible (T.genericAllMap (Poly.data T A B))

theorem polynomial_exists_iff : Poly.ExistsCommutation T ↔ T.PolynomialExistsInverse :=
  ⟨fun k Γ A B ↦ (T.exists_iff_inverse (Poly.polynomialFunctor T A B)).mp (k Γ A B),
   fun k Γ A B ↦ (T.exists_iff_inverse (Poly.polynomialFunctor T A B)).mpr (k Γ A B)⟩

theorem polynomial_all_iff : Poly.AllCommutation T ↔ T.PolynomialAllInverse :=
  ⟨fun k Γ A B ↦ (T.all_iff_inverse (Poly.polynomialFunctor T A B)).mp (k Γ A B),
   fun k Γ A B ↦ (T.all_iff_inverse (Poly.polynomialFunctor T A B)).mpr (k Γ A B)⟩


end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
