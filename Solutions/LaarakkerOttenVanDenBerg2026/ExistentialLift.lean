import Solutions.LaarakkerOttenVanDenBerg2026.InverseLaws

/-! # Proposition 10, existential quantification lifts full algebra morphisms -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) (D : WildEndofunctor T.univ T.functions T.identities Γ)
    {σ : C.Sub Δ Γ} (A B : Sized.AlgebraOver T D σ)

abbrev inverseTy (X : T.Family Δ) (σ : C.Sub Δ Γ) :=
  T.hom (T.algebraTarget D σ X) (T.ex.code (T.algebraSource D σ X))

def quantified (v : C.Tm Δ (T.inverseTy D A.carrier σ)) : AlgebraOver D σ where
  carrier := T.ex.code A.carrier
  structureMap := T.functions.compose (T.exMap A.structureMap) v

theorem quantified_pull (h : C.Tm Δ (T.weakType D σ)) {τ : C.Sub Θ Δ}
    {v : C.Tm Θ (T.inverseTy D (A.sub τ).carrier (C.comp σ τ))}
    (hv : Pull τ (T.specInverse D σ A.carrier h) v) :
    Pull τ (existsAlgebra T D h A).structureMap (T.quantified D (A.sub τ) v).structureMap := by
  have ea := Sized.liftDiamond_sub T D σ A.carrier τ
  have ef := (T.sized_pull A τ).evalSize ea rfl
  have em := Pull.ex_map T.exTermSubstitution ea rfl ef
  exact em.compose hv (Universe.decode (D.obj_sub σ (T.ex.code A.carrier) τ |>.trans
    (congrArg (D.obj (C.comp σ τ)) (T.exSubstitution.code_sub _ _))))
    (Pull.exTy T.exSubstitution ea) (Pull.exTy T.exSubstitution rfl)

theorem quantified_square {f : C.Tm Δ (T.shom A.carrier B.carrier)}
    (p : T.sizedSquare A B f)
    {a : C.Tm Δ (T.inverseTy D A.carrier σ)} {b : C.Tm Δ (T.inverseTy D B.carrier σ)}
    (ha : T.CancelsUpToPath (T.canonical D σ A.carrier) a)
    (hb : T.CancelsUpToPath (T.canonical D σ B.carrier) b) :
    T.square (T.quantified D A a) (T.quantified D B b) (T.exMap f) := by
  have q := (T.exMap_comp f A.structureMap).symm.trans
    ((Joined.quantify p).trans (T.exMap_comp B.structureMap (T.liftDia D σ f)))
  have r := T.inverse_natural ha hb (T.can_natural D σ _ _ f)
  have h₁ := q.pre a
  have h₂ := r.post (T.exMap B.structureMap)
  erw [T.functions.assoc, T.functions.assoc] at h₁
  erw [← T.functions.assoc (T.exMap B.structureMap) b] at h₂
  exact h₁.trans h₂

theorem exists_lift (h : C.Tm Δ (T.weakType D σ)) :
    Nonempty (C.Tm Δ (existsMorphismLiftType T D h A B)) := by
  refine ArrowLifting.lift T (D := T.sizedBody A B)
    (E := T.algebraBody (existsAlgebra T D h A) (existsAlgebra T D h B))
    (existsArrowAction T A.carrier B.carrier) ?_
  intro Θ τ x p
  let f := C.castTm (Sized.homType_sub _ _ _ T.smallSubstitution T.allSubstitution
    A.carrier B.carrier τ) x
  have k := (T.sized_at A B rfl rfl (T.sized_pull A τ) (T.sized_pull B τ)
    (x := x) (f := f) (C.castTm_heq _ _).symm).mp p
  have u := T.exists_unary (A := A.carrier) (B := B.carrier) (σ := τ) rfl rfl
  have e := Sized.homType_sub _ _ _ T.smallSubstitution T.allSubstitution A.carrier B.carrier τ
  have w := T.ex_hom_sub (A := A.carrier) (B := B.carrier) (σ := τ) rfl rfl
  have eq := u.eval e w (Pull.fn _ τ) ((Pull.ident x).castR e) ((C.tySub_id _).trans w)
  obtain ⟨a, pa, ha⟩ := T.specialized_inverse D σ h A.carrier τ
  obtain ⟨b, pb, hb⟩ := T.specialized_inverse D σ h B.carrier τ
  exact (T.algebra_at _ _ (T.exSubstitution.code_sub A.carrier τ) (T.exSubstitution.code_sub B.carrier τ)
    (T.quantified_pull D A h pa) (T.quantified_pull D B h pb)
    ((C.tmSub_id _).symm.trans eq.tm)).mpr (T.quantified_square D _ _ k ha hb)

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
