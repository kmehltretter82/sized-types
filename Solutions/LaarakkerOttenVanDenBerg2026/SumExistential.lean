import Solutions.LaarakkerOttenVanDenBerg2026.SumContext

/-! # Proposition 2, the dependent sum and existential size quantifier -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ : C.Ctx}

namespace CwF
variable (C : CwF.{u,v,w,t}) {Γ Δ : C.Ctx}

theorem liftAs_section {σ : C.Sub Δ Γ} {τ : C.Sub Γ Δ} {X : C.Ty Γ} {Y : C.Ty Δ}
    (h : C.comp σ τ = C.id) (e : C.tySub X σ = Y) (k : C.tySub Y τ = X) :
    C.comp (C.liftAs σ X Y e) (C.liftAs τ Y X k) = C.id := by
  apply C.sub_ext
  · rw [← C.assoc, C.liftAs_fst, C.assoc, C.liftAs_fst, ← C.assoc, h,
      C.id_comp, C.comp_id]
  · exact ((Pull.liftVar e).comp (Pull.liftVar k)).tm.trans (C.tmSub_id C.snd).symm

end CwF

namespace CoreTheory
open Parametricity
variable (T : CoreTheory C)

theorem lift_extends {σ : C.Sub Δ Γ} {τ : C.Sub Γ Δ} (h : C.comp σ τ = C.id)
    (k : C.comp τ σ = C.id) (A : T.univ.Code Γ) :
    T.Extends (T.univ.liftEl σ A) := by
  have e := T.univ.el_sub A σ
  have d : C.tySub (T.univ.el (T.univ.sub A σ)) τ = T.univ.el A := by
    erw [← e, C.tySub_comp, h, C.tySub_id]
  change T.Extends (T.univ.liftElAs σ A _ rfl)
  rw [T.univ.liftElAs_eq]
  exact Extends.of_iso _ (C.liftAs_section k d e) (C.liftAs_section h e d)

theorem sum_context (A : T.univ.Code Γ) (B : T.univ.Code (C.ext Γ (T.univ.el A))) :
    T.Extends (T.small.sigmaSplit A B) ∧
    ∃ i : C.Sub (C.ext (C.ext Γ (T.univ.el A)) (T.univ.el B))
      (C.ext Γ (T.univ.el (T.small.sigma A B))),
      T.Extends i ∧ C.comp C.fst i = C.comp C.fst C.fst := by
  obtain ⟨i, h, k⟩ := T.sums.split_iso (T.univ.el A) (T.univ.el B) T.sumSubstitution
  unfold SmallTypeConstructors.sigmaSplit
  have cast {X Y : C.Ty Γ} (e : X = Y) : T.Extends (C.castExt e) := by
    cases e
    exact Extends.of_iso C.id (C.id_comp _) (C.id_comp _)
  refine ⟨(Extends.of_iso i k h).comp (cast _),
    _, (cast (T.small.el_sigma A B).symm).comp (Extends.of_iso _ h k), ?_⟩
  rw [← C.assoc, C.castExt_fst]
  exact (congrArg (fun s ↦ C.comp s i) (T.sums.split_base (T.univ.el A) (T.univ.el B)).symm).trans
    (by rw [C.assoc, h, C.comp_id])

/-- Both sides admit elimination from the context Γ, i, x, b.
No elimination of existential sizes into a large family is needed. -/
theorem sum_existential (A : T.univ.Code Γ)
    (B : T.univ.Code (C.ext (C.ext Γ (T.univ.el A))
      (T.size.type (C.ext Γ (T.univ.el A))))) :
    T.HasTypeEquivalence
      (T.univ.el (T.small.sigma A (T.ex.code B)))
      (T.univ.el (T.ex.code (T.small.sigma (T.univ.sub A C.fst)
        (T.univ.sub B (interchange T.size A))))) := by
  obtain ⟨i, hi, ei⟩ := (T.sum_context A (T.ex.code B)).2
  obtain ⟨j, hj, ej⟩ := (T.sum_context (T.univ.sub A C.fst)
    (T.univ.sub B (interchange T.size A))).2
  have swap := T.lift_extends (interchange_inverse T.size A)
    (inverse_interchange T.size A) B
  have left := hi.comp ((Extends.existential B).comp swap)
  have right := (Extends.existential (T := T)
    (T.small.sigma (T.univ.sub A C.fst) (T.univ.sub B (interchange T.size A)))).comp hj
  refine left.sameBase right ?_ ⟨_, rfl⟩ ⟨_, rfl⟩
  rw [← C.assoc, ei, ← C.assoc C.fst (T.ex.pairSub _) j, ExistentialSizeQuantifier.pairSub,
    ExistentialSizeQuantifier.pairSub, C.pair_fst, C.assoc C.fst C.fst,
    ← C.assoc C.fst (C.pair _ _), C.pair_fst, C.assoc C.fst C.fst, T.univ.liftEl_fst,
    ← C.assoc C.fst (interchange T.size A), interchange_fst,
    ← C.assoc C.fst (T.univ.liftEl _ _), T.univ.liftEl_fst, C.assoc C.fst C.fst j, ej, C.assoc]

theorem proposition_2 : T.DefinableQuantifierEquivalences :=
  fun _ A B ↦ ⟨T.product_universal A B, T.sum_existential A B⟩

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
