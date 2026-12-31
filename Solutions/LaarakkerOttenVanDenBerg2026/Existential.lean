import Solutions.LaarakkerOttenVanDenBerg2026.Realization

/-! # The prescribed existential maps on realizers -/

namespace LaarakkerOttenVanDenBerg2026.V2.Interpretation.Realization
open Kleene
noncomputable section
variable {Γ Δ : Assembly.{1}}

theorem on_pair {D : Family Γ} {M : universeRules.Code (cwf.ext Γ (universeRules.el (existential.code D)))}
    {b : Tm (cwf.ext (cwf.ext Γ (sizes.type Γ)) (universeRules.el D))
      (cwf.tySub (universeRules.el M) (existential.pairSub D))}
    {p : (cwf.ext (cwf.ext Γ (sizes.type Γ)) (universeRules.el D)).Carrier} {n : ℕ}
    (h : Holds b p n) :
    Holds (existential.elim D M b) ((exPairSub D).toFun p) n :=
  (sub (σ := existential.pairSub D) (δ := p)).mp
    (show Holds (cwf.tmSub (existential.elim D M b) (existential.pairSub D)) p n from
      (existential.beta D M b).symm ▸ h)

theorem ex_rec {D : Family Γ} {P : universeRules.Code Γ}
    {b : Tm (cwf.ext (cwf.ext Γ (sizes.type Γ)) (universeRules.el D))
      (cwf.tySub (universeRules.el P) (cwf.comp cwf.fst cwf.fst))}
    {r : ℕ → ℕ}
    (h : ∀ γ i x n, (decode (universeRules.el D) ⟨γ, i⟩).realises n.unpair.2 x →
      Holds b ⟨⟨γ, i⟩, x⟩ (r n)) :
    Computes (existential.recursor functions D P b) r := by
  refine abs fun γ q n hq ↦ ?_
  obtain ⟨⟨i, x⟩, e, _, hx⟩ := ((exIso D γ).realises_iff n q).mp hq
  obtain rfl := (exIso D γ).toEquiv.symm_apply_eq.mpr e
  exact (cast _).mpr (on_pair (D := D) (M := universeRules.sub P cwf.fst)
    (p := ⟨⟨γ, i⟩, x⟩) ((cast _).mpr (h γ i x n hx)))

theorem ex_pair {D : Family Γ} {σ : cwf.Sub Δ (cwf.ext Γ (sizes.type Γ))}
    {a : Tm Δ (cwf.tySub (universeRules.el D) σ)} {δ : Δ.Carrier} {n : ℕ}
    (h : Holds a δ n.unpair.2) : Holds (existential.pairAt D σ a) δ n :=
  (cast _).mpr ((exIso D (σ.toFun δ).1).inv_realises n
    (Quot.mk _ ⟨(σ.toFun δ).2, a.toFun δ⟩)
    ⟨⟨(σ.toFun δ).2, a.toFun δ⟩, rfl, trivial, h⟩)

theorem bounded (D : Family Γ) :
    Computes (Theory.Parametricity.boundedToExists sizes functions smallConstructors existential D)
      Bounds.forget :=
  ex_rec fun _ _ _ _ h ↦ (cast _).mpr (ex_pair (by
    simp only [Bounds.forget, Nat.unpair_pair]
    exact (cast _).mpr (call (forgetFirst _ _) h)))

theorem boundedAt (D : Family Γ) (i : Tm Γ (sizes.type Γ)) :
    Computes (Theory.Parametricity.boundedAtToExists sizes functions smallConstructors existential i D)
      Bounds.forget :=
  ex_rec fun _ _ _ _ h ↦ ex_pair (by
    simp only [Bounds.forget, Nat.unpair_pair]
    exact call (forgetFirst _ _) h)

theorem existsLt (D : Family Γ) :
    Computes (Theory.Parametricity.existsLtMap sizes functions smallConstructors existential D)
      Bounds.ExistsLt.drop :=
  ex_rec fun _ _ _ _ h ↦ (cast _).mpr (call (bounded D) h)

theorem pi_apply {P : universeRules.Code Γ}
    {Q : universeRules.Code (cwf.ext Γ (universeRules.el P))}
    {σ : cwf.Sub Δ Γ} {f : Tm Δ (cwf.tySub (universeRules.el (smallConstructors.pi P Q)) σ)}
    {a : Tm Δ (cwf.tySub (universeRules.el P) σ)}
    {δ : Δ.Carrier} {d m : ℕ} (hf : Holds f δ d) (ha : Holds a δ m) :
    ∃ k ∈ Kleene.app d m, Holds (smallConstructors.piAppAt P Q σ f a) δ k := by
  let g := cwf.castTm (products.pi_sub (universeRules.el P) (universeRules.el Q) σ)
    (cwf.castTm (congrArg (fun X ↦ cwf.tySub X σ) (smallConstructors.el_pi P Q)) f)
  exact ((pi_rule g δ d).mp ((cast _).mpr ((cast _).mpr hf)) (a.toFun δ) m ha).imp
    fun _ e ↦ ⟨e.1, (cast _).mpr e.2⟩

private theorem post {X Y Z : Ty Γ} {f : Tm Γ (functions.arr X Y)}
    {t : Tm Γ X} {γ : Γ.Carrier} {d m : ℕ} {e : Y = Z}
    (hf : Computes f Bounds.forget)
    (ht : ∃ k ∈ Kleene.app d m, Holds t γ k) :
    ∃ k ∈ Kleene.app (compCode Bounds.forgetCode d) m,
      Holds (cwf.castTm e (functions.app f t)) γ k :=
  ht.elim fun _ h ↦ ⟨_, Bounds.comp_mem h.1 Bounds.app_forget,
    (cast e).mpr (hf γ (t.toFun γ) _ h.2)⟩

theorem reindex {X Y : Ty Γ} {f : Tm Γ (functions.arr X Y)}
    {r : ℕ → ℕ} (hf : Computes f r) (σ : cwf.Sub Δ Γ) :
    Computes (functions.sub f σ) r :=
  fun δ ↦ hf (σ.toFun δ)

theorem existsPi (P : universeRules.Code Γ)
    (Q : Family (cwf.ext Γ (universeRules.el P))) :
    Computes (Theory.Parametricity.existsPiMap sizes functions smallConstructors
      existential existentialSubstitution P Q) Bounds.pull := by
  refine ex_rec fun γ i f n hf ↦ ?_
  refine (cast _).mpr ((cast _).mpr ((lam_rule _ _ _).mpr fun a m ha ↦ ?_))
  exact post (d := n.unpair.2) (reindex (boundedAt _ _) _)
    (pi_apply ((cast _).mpr hf) ((cast _).mpr ha))

end
end LaarakkerOttenVanDenBerg2026.V2.Interpretation.Realization
