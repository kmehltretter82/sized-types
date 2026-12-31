import Solutions.LaarakkerOttenVanDenBerg2026.Interchange
import Solutions.LaarakkerOttenVanDenBerg2026.Pull

/-! # Naturality of the product and universal quantifier interchange -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ}

namespace Pull
variable {X Y : C.Ty Γ} {X' Y' : C.Ty Δ}

theorem inverse {Λ Ξ : C.Ctx} {Y : C.Ty Λ} {Y' : C.Ty Ξ} {τ : C.Sub Ξ Λ}
    (e : C.Tm Γ X ≃ C.Tm Λ Y) (e' : C.Tm Δ X' ≃ C.Tm Ξ Y')
    (hx : C.tySub X σ = X')
    (nat : ∀ a b, Pull σ a b → Pull τ (e a) (e' b))
    {a : C.Tm Λ Y} {b : C.Tm Ξ Y'} (h : Pull τ a b) :
    Pull σ (e.symm a) (e'.symm b) := by
  let z := C.castTm hx (C.tmSub (e.symm a) σ)
  have hz : Pull σ (e.symm a) z := (sub _ _).castR hx
  have hn := nat _ _ hz
  rw [Equiv.apply_symm_apply] at hn
  have he : z = e'.symm b := e'.injective ((hn.unique h).trans (e'.apply_symm_apply b).symm)
  exact he ▸ hz

theorem transport {a : C.Tm Γ X} {b : C.Tm Δ X'} (h : Pull σ a b)
    (e : X = Y) (e' : X' = Y') :
    Pull σ (Equiv.cast (congrArg (C.Tm Γ) e) a) (Equiv.cast (congrArg (C.Tm Δ) e') b) := by
  cases e
  cases e'
  exact h

end Pull

namespace Universe
variable (U : Universe C)

theorem liftElAs_eq (A : U.Code Γ) (A' : U.Code Δ) (h : U.sub A σ = A') :
    U.liftElAs σ A A' h =
    C.liftAs σ (U.el A) (U.el A') ((U.el_sub A σ).trans (congrArg U.el h)) := by
  apply C.sub_ext
  · rw [U.liftElAs_fst, C.liftAs_fst]
  · exact (U.liftElAs_snd _ _ _ _).trans (C.liftAs_snd _ _ _ _).symm

end Universe

namespace CoreTheory
open Parametricity
variable (T : CoreTheory C)

theorem pi_natural {A : T.univ.Code Γ} {A' : T.univ.Code Δ}
    {B : T.univ.Code (C.ext Γ (T.univ.el A))}
    {B' : T.univ.Code (C.ext Δ (T.univ.el A'))}
    (e : T.univ.sub A σ = A')
    (k : T.univ.sub B (T.univ.liftElAs σ A A' e) = B')
    (a : C.Tm Γ (T.univ.el (T.small.pi A B)))
    (b : C.Tm Δ (T.univ.el (T.small.pi A' B'))) (h : Pull σ a b) :
    Pull (T.univ.liftElAs σ A A' e) (T.piSections A B a) (T.piSections A' B' b) := by
  rw [T.univ.liftElAs_eq] at k ⊢
  exact Pull.eval (P := T.products) (h.transport (T.small.el_pi A B) (T.small.el_pi A' B'))
    ((T.univ.el_sub A σ).trans (congrArg T.univ.el e))
    ((T.univ.el_sub _ _).trans (congrArg T.univ.el k))

theorem all_natural {A : T.univ.Code (C.ext Γ (T.size.type Γ))}
    {A' : T.univ.Code (C.ext Δ (T.size.type Δ))}
    (e : T.univ.sub A (T.size.lift σ) = A')
    (a : C.Tm Γ (T.univ.el (T.all.code A)))
    (b : C.Tm Δ (T.univ.el (T.all.code A'))) (h : Pull σ a b) :
    Pull (T.size.lift σ) (T.allSections A a) (T.allSections A' b) := by
  subst A'
  exact ⟨T.univ.el_sub _ _, T.allSubstitution.unlam_sub a σ b h.tm⟩

variable (A : T.univ.Code Γ)
    (B : T.univ.Code (C.ext (C.ext Γ (T.univ.el A))
      (T.size.type (C.ext Γ (T.univ.el A)))))

theorem sections_natural (A' : T.univ.Code Δ)
    (B' : T.univ.Code (C.ext (C.ext Δ (T.univ.el A'))
      (T.size.type (C.ext Δ (T.univ.el A')))))
    (e : T.univ.sub A σ = A')
    (k : T.univ.sub B (T.size.lift (T.univ.liftElAs σ A A' e)) = B')
    (a : C.Tm Γ (T.piAll A B)) (b : C.Tm Δ (T.piAll A' B')) (h : Pull σ a b) :
    Pull σ (T.interchangeSections A B a) (T.interchangeSections A' B' b) := by
  subst A' B'
  let X := T.univ.sub A σ
  let Y := T.univ.sub B (T.size.lift (T.univ.liftEl σ A))
  let D := T.univ.sub B (interchange T.size A)
  let D' := T.univ.sub Y (interchange T.size X)
  have hp := T.pi_natural (A := A) (A' := X) (B := T.all.code B) (B' := T.all.code Y)
    rfl (T.allSubstitution.code_sub _ _) a b h
  have ha := T.all_natural (A := B) (A' := Y) rfl _ _ hp
  have hs := (Pull.sub _ (interchange T.size A)).unComp (T.interchange_natural A σ)
    (ha.comp (Pull.sub _ (interchange T.size X)))
  have ht := hs.transport (T.univ.el_sub B _) (T.univ.el_sub Y _)
  have hd : T.univ.sub D (T.liftBoth A σ) = D' := by
    unfold D D' Y X
    rw [T.univ.sub_comp B, T.univ.sub_comp B, T.interchange_natural]
  have hr := (T.small.pi_sub_as T.smallSubstitution _ D _ _ (T.weaken_size A σ)).trans
    (congrArg (T.small.pi (T.univ.sub X C.fst)) hd)
  have hu := Pull.inverse _ _
    ((T.univ.el_sub _ _).trans (congrArg T.univ.el hr))
    (T.pi_natural (T.weaken_size A σ) hd) ht
  exact Pull.inverse _ _ (T.allPi_sub A B σ) (T.all_natural hr) hu

variable {τ : C.Sub Θ Δ} {ρ : C.Sub Θ Γ}

theorem liftEl_triangle (e : C.comp σ τ = ρ) (h : T.univ.sub (T.univ.sub A σ) τ = T.univ.sub A ρ) :
    C.comp (T.univ.liftEl σ A)
      (T.univ.liftElAs τ (T.univ.sub A σ) (T.univ.sub A ρ) h) = T.univ.liftEl ρ A := by
  apply C.sub_ext
  · rw [← C.assoc, T.univ.liftEl_fst, C.assoc, T.univ.liftElAs_fst, ← C.assoc, e,
      T.univ.liftEl_fst]
  · exact (C.tmSub_comp C.snd _ _).symm.trans
      ((C.tmSub_heq (T.univ.liftEl_snd_type σ A) (T.univ.liftEl_snd σ A) _).trans
        ((T.univ.liftElAs_snd _ _ _ _).trans (T.univ.liftEl_snd _ _).symm))

theorem interchangeAt_natural (e : C.comp σ τ = ρ)
    (a : C.Tm Δ (C.tySub (T.piAll A B) σ)) (b : C.Tm Θ (C.tySub (T.piAll A B) ρ))
    (h : Pull τ a b) :
    Pull τ (T.interchangeAt A B σ a) (T.interchangeAt A B ρ b) := by
  have ha : T.univ.sub (T.univ.sub A σ) τ = T.univ.sub A ρ := by rw [T.univ.sub_comp, e]
  have hb : T.univ.sub (T.univ.sub B (T.size.lift (T.univ.liftEl σ A)))
      (T.size.lift (T.univ.liftElAs τ (T.univ.sub A σ) (T.univ.sub A ρ) ha)) =
      T.univ.sub B (T.size.lift (T.univ.liftEl ρ A)) := by
    rw [T.univ.sub_comp B]
    apply congrArg (T.univ.sub B)
    apply T.size.hom_ext
    · rw [← C.assoc, T.size.lift_fst, C.assoc, T.size.lift_fst, ← C.assoc,
        T.liftEl_triangle A e ha, T.size.lift_fst]
    · rw [← T.size.sub_comp, T.size.generic_sub_lift, T.size.generic_sub_lift,
        T.size.generic_sub_lift]
  exact (T.sections_natural _ _ _ _ ha hb _ _
    (h.transport (T.piAll_sub A B σ) (T.piAll_sub A B ρ))).transport
    (T.allPi_sub A B σ).symm (T.allPi_sub A B ρ).symm

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
