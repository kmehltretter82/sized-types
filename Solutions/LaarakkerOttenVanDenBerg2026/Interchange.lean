import Definitions.Def_LaarakkerOttenVanDenBerg2026_TheoryRevision2
import Mathlib.Logic.Equiv.Defs

/-! # The product and universal size quantifier in Proposition 2

The section-level interchange follows from the two abstraction rules,
their computation and eta laws, and the isomorphism of extended contexts.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ : C.Ctx}

namespace CwF
variable (C : CwF.{u,v,w,t})

def sections {Γ Δ : C.Ctx} (σ : C.Sub Δ Γ) (τ : C.Sub Γ Δ)
    (h : C.comp σ τ = C.id) (k : C.comp τ σ = C.id)
    (A : C.Ty Γ) : C.Tm Γ A ≃ C.Tm Δ (C.tySub A σ) where
  toFun x := C.tmSub x σ
  invFun y := C.castTm (by rw [C.tySub_comp, h, C.tySub_id]) (C.tmSub y τ)
  left_inv x := by
    have e := C.tmSub_comp x σ τ
    rw [h] at e
    exact eq_of_heq ((C.castTm_heq _ _).trans (e.trans (C.tmSub_id x)))
  right_inv y := by
    have ht : C.tySub (C.tySub A σ) τ = A := by rw [C.tySub_comp, h, C.tySub_id]
    have e := C.tmSub_comp y τ σ
    rw [k] at e
    exact eq_of_heq ((C.tmSub_heq ht.symm (C.castTm_heq ht (C.tmSub y τ)) σ).trans (e.trans (C.tmSub_id y)))

end CwF

namespace CoreTheory
open Parametricity
variable (T : CoreTheory C)

def piSections (A : T.univ.Code Γ) (B : T.univ.Code (C.ext Γ (T.univ.el A))) :
    C.Tm Γ (T.univ.el (T.small.pi A B)) ≃ C.Tm _ (T.univ.el B) :=
  (Equiv.cast (congrArg (C.Tm Γ) (T.small.el_pi A B))).trans
    ⟨T.products.unlam, T.products.lam, T.products.eta, T.products.beta⟩

def allSections (A : T.univ.Code (C.ext Γ (T.size.type Γ))) :
    C.Tm Γ (T.univ.el (T.all.code A)) ≃ C.Tm _ (T.univ.el A) :=
  ⟨T.all.unlam, T.all.lam, T.all.eta, T.all.beta⟩

def interchangeSections (A : T.univ.Code Γ)
    (B : T.univ.Code (C.ext (C.ext Γ (T.univ.el A))
      (T.size.type (C.ext Γ (T.univ.el A))))) :
    C.Tm Γ (T.univ.el (T.small.pi A (T.all.code B))) ≃
      C.Tm Γ (T.univ.el (T.all.code
        (T.small.pi (T.univ.sub A C.fst)
          (T.univ.sub B (interchange T.size A))))) :=
  let σ := interchange T.size A
  let τ := interchangeInverse T.size A
  let e := C.sections σ τ (interchange_inverse T.size A)
    (inverse_interchange T.size A) (T.univ.el B)
  (T.piSections A (T.all.code B)).trans <|
    (T.allSections B).trans <| e.trans <|
    (Equiv.cast (congrArg (C.Tm _) (T.univ.el_sub B σ))).trans <|
    (T.piSections (T.univ.sub A C.fst) (T.univ.sub B σ)).symm.trans <|
    (T.allSections _).symm

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory

namespace LaarakkerOttenVanDenBerg2026.V2.Theory.CoreTheory
open Parametricity
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ : C.Ctx} (T : CoreTheory C)
    (A : T.univ.Code Γ)
    (B : T.univ.Code (C.ext (C.ext Γ (T.univ.el A))
      (T.size.type (C.ext Γ (T.univ.el A)))))

theorem weaken_size (σ : C.Sub Δ Γ) :
    T.univ.sub (T.univ.sub A C.fst) (T.size.lift σ) =
      T.univ.sub (T.univ.sub A σ) C.fst := by
  rw [T.univ.sub_comp, T.univ.sub_comp, T.size.lift_fst]

abbrev liftBoth (σ : C.Sub Δ Γ) :=
  T.univ.liftElAs (T.size.lift σ) (T.univ.sub A C.fst)
    (T.univ.sub (T.univ.sub A σ) C.fst) (T.weaken_size A σ)

theorem lift_square (σ : C.Sub Δ Γ) :
    C.comp (T.univ.liftEl C.fst A) (T.liftBoth A σ) =
      C.comp (T.univ.liftEl σ A) (T.univ.liftEl C.fst (T.univ.sub A σ)) := by
  apply C.sub_ext
  · rw [← C.assoc, ← C.assoc, T.univ.liftEl_fst, T.univ.liftEl_fst, C.assoc,
      T.univ.liftElAs_fst, ← C.assoc, T.size.lift_fst, C.assoc, C.assoc, T.univ.liftEl_fst]
  · exact (C.tmSub_comp C.snd _ _).symm.trans
      ((C.tmSub_heq (T.univ.liftEl_snd_type C.fst A) (T.univ.liftEl_snd C.fst A)
        (T.liftBoth A σ)).trans
        ((T.univ.liftElAs_snd _ _ _ _).trans
          (((C.tmSub_heq (T.univ.liftEl_snd_type σ A) (T.univ.liftEl_snd σ A)
            (T.univ.liftEl C.fst (T.univ.sub A σ))).trans
            (T.univ.liftEl_snd _ _)).symm.trans (C.tmSub_comp _ _ _))))

theorem interchange_natural (σ : C.Sub Δ Γ) :
    C.comp (interchange T.size A) (T.liftBoth A σ) =
      C.comp (T.size.lift (T.univ.liftEl σ A)) (interchange T.size (T.univ.sub A σ)) := by
  apply T.size.hom_ext
  · rw [← C.assoc, ← C.assoc, interchange_fst, T.size.lift_fst, C.assoc,
      interchange_fst, T.lift_square]
  · rw [← T.size.sub_comp, ← T.size.sub_comp, generic_sub_interchange,
      T.size.generic_sub_lift, generic_sub_interchange, T.size.sub_comp,
      T.univ.liftElAs_fst, ← T.size.sub_comp, T.size.generic_sub_lift]


abbrev piAll := T.univ.el (T.small.pi A (T.all.code B))
abbrev allPi := T.univ.el (T.all.code (T.small.pi (T.univ.sub A C.fst)
  (T.univ.sub B (interchange T.size A))))

theorem piAll_sub (σ : C.Sub Δ Γ) :
    C.tySub (T.piAll A B) σ = T.piAll (T.univ.sub A σ)
      (T.univ.sub B (T.size.lift (T.univ.liftEl σ A))) := by
  unfold piAll
  refine (T.univ.el_sub _ _).trans (congrArg T.univ.el (show T.univ.sub _ _ = _ from ?_))
  rw [T.smallSubstitution.pi_sub, T.allSubstitution.code_sub]

theorem allPi_sub (σ : C.Sub Δ Γ) :
    C.tySub (T.allPi A B) σ = T.allPi (T.univ.sub A σ)
      (T.univ.sub B (T.size.lift (T.univ.liftEl σ A))) := by
  unfold allPi
  refine (T.univ.el_sub _ _).trans (congrArg T.univ.el (show T.univ.sub _ _ = _ from ?_))
  rw [T.allSubstitution.code_sub, T.small.pi_sub_as T.smallSubstitution
    _ _ _ _ (T.weaken_size A σ), T.univ.sub_comp B, T.univ.sub_comp B, T.interchange_natural A σ]

def interchangeAt (σ : C.Sub Δ Γ) :
    C.Tm Δ (C.tySub (T.piAll A B) σ) ≃ C.Tm Δ (C.tySub (T.allPi A B) σ) :=
  (Equiv.cast (congrArg (C.Tm Δ) (T.piAll_sub A B σ))).trans <|
    (T.interchangeSections (T.univ.sub A σ)
      (T.univ.sub B (T.size.lift (T.univ.liftEl σ A)))).trans <|
    Equiv.cast (congrArg (C.Tm Δ) (T.allPi_sub A B σ).symm)

def piAllToAllPi : C.Tm Γ (T.functions.arr (T.piAll A B) (T.allPi A B)) :=
  T.functions.lam (T.interchangeAt A B C.fst C.snd)

def allPiToPiAll : C.Tm Γ (T.functions.arr (T.allPi A B) (T.piAll A B)) :=
  T.functions.lam ((T.interchangeAt A B C.fst).symm C.snd)

end LaarakkerOttenVanDenBerg2026.V2.Theory.CoreTheory
