import Solutions.LaarakkerOttenVanDenBerg2026.Stable

/-! # The four canonical parametricity maps in K1 assemblies -/

namespace LaarakkerOttenVanDenBerg2026.V2.Interpretation.Realization
open Theory.Parametricity Bounds
noncomputable section

variable {Γ : Assembly.{1}}

private theorem per_ext {X Y : PER} (e : X.rel = Y.rel) : X = Y := by
  cases X
  cases Y
  cases e
  rfl

/-- Extensional comparison with the PER on the unlifted carrier. -/
theorem pi_lift (A : PER) (B : A.Quotient → PER) :
    smallPiPER (perAssembly.{1} A).realises (fun a ↦ B a.down) =
      smallPiPER A.realises B := by
  have he : (smallPiPER (perAssembly.{1} A).realises (fun a ↦ B a.down)).rel =
      (smallPiPER A.realises B).rel :=
    funext fun _ ↦ funext fun _ ↦ propext
      ⟨fun h a ↦ h (ULift.up a), fun h a ↦ h a.down⟩
  exact per_ext he

theorem tracked {r : ℕ → ℕ} (h : Computable r) (Q : universeRules.Code Γ) :
    ∃ c, ∀ γ n, (Q.toFun γ).down.rel n n → r n ∈ Kleene.app c n :=
  (Kleene.exists_index_of_computable h).imp fun _ hc _ n _ ↦ by rw [hc]; simp

variable (D : Family Γ)

abbrev values (γ : Γ.Carrier) (i : Omega1) := (D.toFun ⟨γ, i⟩).down

theorem existsLt_data :
    InverseData (existsLtSource sizes smallConstructors existential D)
      (existsLtTarget sizes existential D) ExistsLt.drop ExistsLt.add where
  tracked := tracked ExistsLt.add_computable _
  respects γ := ExistsLt.add_rel (values D γ)
  left γ := ExistsLt.add_drop (values D γ)
  right γ := ExistsLt.drop_add (values D γ)

theorem allLt_eq (γ : Γ.Carrier) :
    ((allLtTarget sizes smallConstructors universal D).toFun γ).down =
      AllLt.twice (values D γ) :=
  congrArg sizeForallPER (funext fun i ↦ congrArg sizeForallPER (funext fun j ↦
    pi_lift (sizeLePER (sizeSucc j) i) (fun _ ↦ values D γ j)))

theorem allLt_data :
    InverseData (allLtSource sizes universal D)
      (allLtTarget sizes smallConstructors universal D) AllLt.restrict AllLt.read where
  tracked := tracked AllLt.read_computable _
  respects γ := by
    rw [allLt_eq]
    exact AllLt.read_rel (values D γ)
  left γ := AllLt.read_restrict (values D γ)
  right γ := by
    rw [allLt_eq]
    exact AllLt.restrict_read (values D γ)

variable (P : universeRules.Code Γ) (Q : Family (cwf.ext Γ (universeRules.el P)))
abbrev args (γ : Γ.Carrier) := (P.toFun γ).down
abbrev fibers (γ : Γ.Carrier) (a : (args P γ).Quotient) (i : Omega1) :=
  (Q.toFun ⟨⟨γ, ULift.up a⟩, i⟩).down

theorem allSigma_data :
    InverseData (allSigmaSource sizes smallConstructors universal P Q)
      (allSigmaTarget sizes smallConstructors universal P Q) AllSigma.distribute AllSigma.collect where
  tracked := AllSigma.collect_track.imp fun _ hc γ ↦ hc (args P γ) (fibers P Q γ)
  respects γ := AllSigma.collect_rel (args P γ) (fibers P Q γ)
  left γ := AllSigma.collect_distribute (args P γ) (fibers P Q γ)
  right γ := AllSigma.distribute_collect (args P γ) (fibers P Q γ)

theorem piEx_eq (γ : Γ.Carrier) :
    ((existsPiSource sizes smallConstructors existential P Q).toFun γ).down =
      piEx (args P γ) (fibers P Q γ) :=
  pi_lift (args P γ) (fun a ↦ sizeExistsPER (fibers P Q γ a))

theorem exPi_eq (γ : Γ.Carrier) :
    ((existsPiTarget sizes smallConstructors existential P Q).toFun γ).down =
      exPi (args P γ) (fibers P Q γ) :=
  congrArg sizeExistsPER (funext fun i ↦
    pi_lift (args P γ) (fun a ↦ boundedEx (fibers P Q γ a) i))

theorem existsPi_data :
    InverseData (existsPiTarget sizes smallConstructors existential P Q)
      (existsPiSource sizes smallConstructors existential P Q) pull push where
  tracked := tracked push_computable _
  respects γ := by
    rw [piEx_eq, exPi_eq]
    exact push_rel (args P γ) (fibers P Q γ)
  left γ := by
    rw [exPi_eq]
    exact push_pull (args P γ) (fibers P Q γ)
  right γ := by
    rw [piEx_eq]
    exact pull_push (args P γ) (fibers P Q γ)

abbrev Laws := Theory.ParametricityAxioms functions products sums identityRules identityElimination
  universeRules smallConstructors sizes existential universal sizeSubstitution
  smallSubstitution universalSubstitution existentialSubstitution

def laws : Laws where
  existsPi A B := witness (existsPi A B) (existsPi_data A B)
  allSigma A B := witness (allSigma A B) (allSigma_data A B)
  existsLt A := witness (existsLt A) (existsLt_data A)
  allLt A := witness (allLt A) (allLt_data A)

private theorem along {Δ : Assembly.{1}} {P Q : universeRules.Code Γ}
    {P' Q' : universeRules.Code Δ} {r s : ℕ → ℕ} (σ : cwf.Sub Δ Γ)
    {f : Map P Q} {f' : Map P' Q'} (hf : Computes f r) (h : InverseData P Q r s)
    (hf' : Computes f' r) (h' : InverseData P' Q' r s)
    (ep : universeRules.sub P σ = P') (eq : universeRules.sub Q σ = Q') :
    HEq (cwf.tmSub (witness hf h) σ) (witness hf' h') := by
  subst P' Q'
  exact natural σ hf h hf' h'


theorem laws_natural : Theory.ParametricitySubstitution functions products sums identityRules
    identityElimination universeRules smallConstructors sizes existential universal
    sizeSubstitution smallSubstitution universalSubstitution existentialSubstitution laws where
  existsPi_sub A B σ := along σ (existsPi A B) (existsPi_data A B)
    (existsPi (universeRules.sub A σ) (universeRules.sub B (sizes.lift (universeRules.liftEl σ A))))
    (existsPi_data (universeRules.sub A σ) (universeRules.sub B (sizes.lift (universeRules.liftEl σ A))))
    (Assembly.Tm.ext fun _ ↦ rfl) (Assembly.Tm.ext fun _ ↦ rfl)
  allSigma_sub A B σ := along σ (allSigma A B) (allSigma_data A B)
    (allSigma (universeRules.sub A σ) (universeRules.sub B (sizes.lift (universeRules.liftEl σ A))))
    (allSigma_data (universeRules.sub A σ) (universeRules.sub B (sizes.lift (universeRules.liftEl σ A))))
    (Assembly.Tm.ext fun _ ↦ rfl) (Assembly.Tm.ext fun _ ↦ rfl)
  existsLt_sub A σ := along σ (existsLt A) (existsLt_data A)
    (existsLt (universeRules.sub A (sizes.lift σ))) (existsLt_data (universeRules.sub A (sizes.lift σ)))
    (Assembly.Tm.ext fun _ ↦ rfl) (Assembly.Tm.ext fun _ ↦ rfl)
  allLt_sub A σ := along σ (allLt A) (allLt_data A)
    (allLt (universeRules.sub A (sizes.lift σ))) (allLt_data (universeRules.sub A (sizes.lift σ)))
    (Assembly.Tm.ext fun _ ↦ rfl) (Assembly.Tm.ext fun _ ↦ rfl)

end
end LaarakkerOttenVanDenBerg2026.V2.Interpretation.Realization
