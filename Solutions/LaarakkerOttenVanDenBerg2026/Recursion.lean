import Definitions.Def_LaarakkerOttenVanDenBerg2026_ModelRevision2

/-! # Size recursion in the represented assembly model

The product chosen by the universe need not be the large assembly product.
Convert the two layers of the guarded argument without changing its realizer,
then use the tracked well-founded fixed point of Appendix C.8.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Interpretation
open Assembly
noncomputable section

namespace Recursion

def below (j i : Omega1) : Prop := (sizeSucc j).val ≤ i.val

theorem wf : WellFounded below :=
  size_lt_wf.mono fun _ _ h ↦ lt_of_lt_of_le ((Order.lt_add_one_iff).mpr (le_refl _)) h

abbrev guardTy (j i : Omega1) : TypeObj.{1} :=
  .small (sizeLePER (sizeSucc j) i)

variable (A : Omega1 → TypeObj.{1}) (i : Omega1)

abbrev innerTy (j : Omega1) := TypeObj.pi (guardTy j i) (fun _ ↦ A j)

abbrev guardedTy := TypeObj.pi (.large sizeAssembly) (innerTy A i)

abbrev raw := SizedFix.guarded below (fun j ↦ (A j).asAssembly) i

def packInner (g : (raw A i).Carrier) (j : Omega1) :
    (innerTy A i j).asAssembly.Carrier :=
  (TypeObj.piRealizerIso (guardTy j i) (fun _ ↦ A j)).toEquiv.symm (g.val j)

theorem tracked (g : (raw A i).Carrier) {e : ℕ} (he : (raw A i).realises e g) :
    ∀ j n, sizeAssembly.realises n j →
      ∃ m, m ∈ Kleene.app e n ∧ (innerTy A i j).asAssembly.realises m (packInner A i g j) :=
  fun j n hn ↦ (he j n hn).imp fun m h ↦
    ⟨h.1, (TypeObj.piRealizerIso (guardTy j i) (fun _ ↦ A j)).inv_realises m _ h.2⟩

def pack (g : (raw A i).Carrier) : (guardedTy A i).asAssembly.Carrier :=
  (TypeObj.piRealizerIso (.large sizeAssembly) (innerTy A i)).toEquiv.symm
    ⟨packInner A i g, g.property.imp (fun _ h ↦ tracked A i g h)⟩

theorem pack_realises (g : (raw A i).Carrier) {e : ℕ} (he : (raw A i).realises e g) :
    (guardedTy A i).asAssembly.realises e (pack A i g) :=
  (TypeObj.piRealizerIso (.large sizeAssembly) (innerTy A i)).inv_realises e _
    (tracked A i g he)

variable {Γ : Assembly.{1}} (B : Ty (cwf.ext Γ (sizes.type Γ)))

abbrev family (γ : Γ.Carrier) (j : Omega1) := B ⟨γ, j⟩

abbrev Step := Tm Γ (products.pi (sizes.type Γ)
  (functions.arr (sizes.bounded products functions B) B))

abbrev Result := Tm Γ (products.pi (sizes.type Γ) B)

abbrev steps (f : Step B) :=
  toPi (A := sizes.bounded products functions B)
    (B := fun p ↦ B p.1) (products.unlam f)

def convertStep (f : Step B) :
    Assembly.Tm Γ (SizedFix.guardedStepTy below
      (fun γ j ↦ (family B γ j).asAssembly)) :=
  Assembly.lambda (A := fun _ ↦ sizeAssembly) (B := fun p ↦ Assembly.pi
    (raw (family B p.1) p.2) (fun _ ↦ (B p).asAssembly)) {
    toFun p := ⟨fun g ↦ ((steps B f).toFun p).val (pack (family B p.1) p.2 g),
      ((steps B f).toFun p).property.imp fun _ he g n hn ↦
        he _ n (pack_realises _ _ g hn)⟩
    tracked := (steps B f).tracked.imp fun _ he p n hn ↦
      (he p n hn).imp fun _ h ↦ ⟨h.1, fun g m hm ↦ h.2 _ m (pack_realises _ _ g hm)⟩ }

def decodeResult (g : Result B) :
    Assembly.Tm Γ (SizedFix.resultTy (fun γ j ↦ (family B γ j).asAssembly)) :=
  toPi (A := sizes.type Γ) (B := B) g

theorem restrict_eq (g : Result B) (γ : Γ.Carrier) (j : Omega1) :
    pack (family B γ) j
      (SizedFix.guardedRestrict below ((decodeResult B g).toFun γ) j) =
    (sizes.restrict products functions g).toFun ⟨γ, j⟩ := rfl

def encodeResult (g : Assembly.Tm Γ
    (SizedFix.resultTy (fun γ j ↦ (family B γ j).asAssembly))) : Result B :=
  unmapTerm (fun γ ↦ TypeObj.piRealizerIso (.large sizeAssembly) (family B γ)) g

theorem decode_encode (g : Assembly.Tm Γ
    (SizedFix.resultTy (fun γ j ↦ (family B γ j).asAssembly))) :
    decodeResult B (encodeResult B g) = g :=
  map_unmapTerm (fun γ ↦ TypeObj.piRealizerIso (.large sizeAssembly) (family B γ)) g

def fix (f : Step B) : Result B :=
  encodeResult B (SizedFix.guardedFixedTerm below wf (convertStep B f))

theorem fixed (f : Step B) :
    SizedFix.IsGuardedFixed below (convertStep B f) (decodeResult B (fix B f)) := by
  rw [fix, decode_encode]
  exact SizedFix.guardedFixedTerm_beta below wf _

theorem unfolding_eq (f : Step B) :
    products.unlam (fix B f) =
      functions.app (products.unlam f) (sizes.restrict products functions (fix B f)) :=
  Assembly.Tm.ext fun p ↦ fixed B f p.1 p.2

def path {Δ : Assembly.{1}} {D : Ty Δ} {a b : Tm Δ D} (h : a = b) :
    Tm Δ (identityRules.id D a b) := h ▸ identityRules.refl a

def recursion : Theory.SizeRecursion cwf universeRules identityRules sizes products functions where
  fix := fix
  beta A f := products.lam (path (unfolding_eq A f))

theorem fix_natural {Δ : Assembly.{1}} (f : Step B) (σ : Assembly.Hom Δ Γ) :
    cwf.tmSub (fix B f) σ = fix (cwf.tySub B (sizes.lift σ)) (cwf.tmSub f σ) :=
  congrArg (encodeResult (cwf.tySub B (sizes.lift σ)))
    (SizedFix.guardedFixedTerm_subst below wf (convertStep B f) σ)

theorem path_natural {X Y : Assembly.{1}} {D : Ty X} {a b : Tm X D}
    (h : a = b) (σ : Assembly.Hom Y X) :
    cwf.tmSub (path h) σ = path (congrArg (fun x ↦ cwf.tmSub x σ) h) := by
  cases h
  rfl

theorem beta_natural {Δ : Assembly.{1}} (f : Step B) (σ : Assembly.Hom Δ Γ)
    (g : Result (cwf.tySub B (sizes.lift σ)))
    (e : cwf.tmSub (fix B f) σ = g)
    (h : products.unlam g =
      functions.app (products.unlam (cwf.tmSub f σ)) (sizes.restrict products functions g)) :
    HEq (cwf.tmSub (recursion.beta B f) σ) (products.lam (path h)) := by
  subst g
  exact heq_of_eq (congrArg (fun x ↦ products.lam (A := sizes.type Δ) x)
    (path_natural (unfolding_eq B f) (sizes.lift σ)))

theorem substitution : Theory.SizeRecursionSubstitution universeRules identityRules
    sizes products functions recursion where
  fix_sub B f σ f' h := by
    cases eq_of_heq h
    exact heq_of_eq (fix_natural B f σ)
  beta_sub B f σ f' h := by
    cases eq_of_heq h
    exact beta_natural B f σ _ (fix_natural B f σ) (unfolding_eq _ _)

end Recursion
end
end LaarakkerOttenVanDenBerg2026.V2.Interpretation
