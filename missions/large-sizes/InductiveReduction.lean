import Theorems.Thm_LaarakkerOttenVanDenBerg2026_V2_sized_inductive_functoriality
import Theorems.Thm_LaarakkerOttenVanDenBerg2026_V2_lemma_7_sized_initiality

open LaarakkerOttenVanDenBerg2026.V2
open Theory
universe u v w t

theorem solution {C : CwF.{u,v,w,t}} (T : ParametricTheory C) :
    T.toCoreTheory.InductiveInfrastructure := by
  obtain ⟨dia, liftDia, rest⟩ := sized_inductive_functoriality T.toCoreTheory
  exact ⟨dia, fun Γ D ↦ ⟨liftDia Γ D, lemma_7_sized_initiality T Γ D⟩, rest⟩
