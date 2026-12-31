import Theorems.Thm_LaarakkerOttenVanDenBerg2026_V2_assembly_core_soundness
import Theorems.Thm_LaarakkerOttenVanDenBerg2026_V2_assembly_parametricity
import Theorems.Thm_LaarakkerOttenVanDenBerg2026_V2_theorem_11_inductive_types
import Theorems.Thm_LaarakkerOttenVanDenBerg2026_V2_theorem_23_coinductive_types

open LaarakkerOttenVanDenBerg2026.V2
open Theory Interpretation
universe u v w t

private theorem extend_core (T : CoreTheory cwf.{1})
    (h : PresentsAssemblyModel T) (hc : T.IsConsistent) : FullModelSoundness := by
  have keep := h
  cases T
  obtain ⟨hf,hp,hs,hi,hj,hu,hk,hb,hz,hq,he⟩ := h
  dsimp only at hf hp hs hi hj hu hk hb hz hq he
  subst_vars
  obtain ⟨p, hp⟩ := assembly_parametricity
  exact (fun {S : CoreTheory cwf.{1}} (a : PresentsAssemblyModel S)
    (b : S.IsConsistent) c d ↦
      (show FullModelSoundness from ⟨⟨S, c, d⟩, a, b⟩)) keep hc p hp

theorem solution :
    Interpretation.FullModelSoundness ∧
    ∀ (C : CwF.{u,v,w,t}) (T : ParametricTheory C),
      T.toCoreTheory.PolynomialInductiveEncodings ∧
      T.toCoreTheory.PolynomialCoinductiveEncodings :=
  ⟨assembly_core_soundness.elim fun T h ↦ extend_core T h.1 h.2,
    fun _ T ↦ ⟨(theorem_11_inductive_types T).2, (theorem_23_coinductive_types T).2.2⟩⟩
