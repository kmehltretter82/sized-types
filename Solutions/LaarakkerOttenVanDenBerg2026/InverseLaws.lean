import Solutions.LaarakkerOttenVanDenBerg2026.Canonical

/-! # Inverse laws for the selected component of a half-adjoint equivalence -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {X Y : C.Ty Γ} {X' Y' : C.Ty Δ}
    {f : Arr T X Y} {g : Arr T Y X} {f' : Arr T X' Y'} {g' : Arr T Y' X'}

def CancelsUpToPath (f : Arr T X Y) (g : Arr T Y X) :=
  Joined T (T.functions.compose g f) (T.functions.identity X) ∧
  Joined T (T.functions.compose f g) (T.functions.identity Y)

theorem hom_composite (h : C.Tm Γ (homotopyType T.functions T.products T.identities f g)) :
    Joined T (T.functions.compose g f) (T.functions.identity X) := by
  apply Joined.funext
  rw [T.functions.id_at, T.functions.comp_at]
  exact ⟨T.products.unlam h⟩

theorem inverse_sub (h : C.Tm Γ (isEquiv T.functions T.products T.identities T.sums
      T.identityElimination f)) (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y')
    (hf : Pull σ f f') (hg : Pull σ (T.sums.fst h) g') :
    T.CancelsUpToPath f' g' := by
  let G := T.functions.arr Y X
  let π := @C.fst Γ G
  let f₁ := T.functions.sub f π
  let g₁ := C.castTm (T.functions.arr_sub Y X π) C.snd
  let H := homotopyType T.functions T.products T.identities f₁ g₁
  let ρ := C.comp (C.termSub (T.sums.fst h)) σ
  have e : C.comp π ρ = σ := by rw [← C.assoc, C.termSub_fst, C.id_comp]
  have pf := (Pull.fn f π).unComp e hf
  have pg := ((Pull.varAt (T.sums.fst h)).comp hg).castL (T.functions.arr_sub _ _ _)
  have ex₁ : C.tySub (C.tySub X π) ρ = X' := by rw [C.tySub_comp, e, ex]
  have ey₁ : C.tySub (C.tySub Y π) ρ = Y' := by rw [C.tySub_comp, e, ey]
  have liftTail {D : C.Ty (C.ext (C.ext Γ G) H)}
      (t : C.Tm Δ (C.tySub (T.sums.sigma H D) ρ)) :
      ∃ (δ : C.Sub Δ (C.ext (C.ext Γ G) H)), C.comp C.fst δ = ρ ∧
      Nonempty (C.Tm Δ (C.tySub H ρ)) ∧ Nonempty (C.Tm Δ (C.tySub D δ)) := by
    let u := C.castTm (T.sums.sigma_sub H D ρ) t
    exact ⟨C.pair ρ (T.sums.fst u), C.pair_fst _ _, ⟨T.sums.fst u⟩,
      ⟨C.castTm (DependentSums.second_ty _ _ _ _) (T.sums.snd u)⟩⟩
  obtain ⟨δ, ed, ⟨l⟩, ⟨r⟩⟩ := liftTail
    (C.castTm (C.tySub_comp _ _ _) (C.tmSub (T.sums.snd h) σ))
  have pf₂ := (Pull.fn f₁ C.fst).unComp ed pf
  have pg₂ := (Pull.fn g₁ C.fst).unComp ed pg
  have ex₂ := (C.tySub_comp (C.tySub X π) C.fst δ).trans
    ((congrArg (C.tySub _) ed).trans ex₁)
  have ey₂ := (C.tySub_comp (C.tySub Y π) C.fst δ).trans
    ((congrArg (C.tySub _) ed).trans ey₁)
  have u := T.sums.fst (C.castTm (T.sums.sigma_sub _ _ δ) r)
  exact ⟨T.hom_composite (C.castTm (Pull.homTy T.products T.identities pf pg ex₁ ey₁) l),
    T.hom_composite (C.castTm (Pull.homTy T.products T.identities pg₂ pf₂ ey₂ ex₂) u)⟩

theorem inverse_natural {V W : C.Ty Γ} {i : Arr T V W} {j : Arr T W V}
    {a : Arr T X V} {b : Arr T Y W}
    (l : T.CancelsUpToPath f g) (r : T.CancelsUpToPath i j)
    (p : Joined T (T.functions.compose b f) (T.functions.compose i a)) :
    Joined T (T.functions.compose a g) (T.functions.compose j b) := by
  have h₁ := r.1.symm.pre (T.functions.compose a g)
  have h₂ := (p.symm.pre g).post j
  have h₃ := (l.2.post b).post j
  rw [T.functions.id_comp, T.functions.assoc, ← T.functions.assoc i a g] at h₁
  rw [T.functions.assoc b f g] at h₂
  rw [T.functions.comp_id] at h₃
  exact h₁.trans (h₂.trans h₃)

variable (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (σ : C.Sub Δ Γ) (h : C.Tm Δ (T.weakType D σ))

theorem specialized_inverse (A : T.Family Δ) (τ : C.Sub Θ Δ) :
    let A' := T.univ.sub A (T.size.lift τ)
    ∃ v : C.Tm Θ (T.hom (T.algebraTarget D (C.comp σ τ) A')
      (T.ex.code (T.algebraSource D (C.comp σ τ) A'))),
      Pull τ (T.specInverse D σ A h) v ∧
        T.CancelsUpToPath (T.canonical D (C.comp σ τ) A') v := by
  let δ := C.comp (T.spec A) τ
  let π := @C.fst Δ (T.fam (Δ := Δ))
  let p := C.comp σ (C.comp π (@C.fst _ (T.size.type _)))
  let q := C.comp σ (C.comp π C.id)
  have e := T.spec_base σ A τ
  have es : C.comp p (T.size.lift δ) = C.comp (C.comp σ τ) C.fst := by
    dsimp only [p]
    rw [← C.assoc σ π, size_base e T]
  have et : C.comp q δ = C.comp σ τ := by dsimp only [q]; rw [C.comp_id]; exact e
  have eg := T.generic_spec A (τ := τ) rfl
  have eu := T.obj_at D et (T.sub_ex eg)
  have ev := T.sub_ex (T.obj_at D es (T.subDia eg))
  let inv := T.sums.fst (T.products.unlam h)
  have hi := (Pull.sub inv δ).castR (T.hom_sub eu ev)
  refine ⟨_, ?_, T.inverse_sub (f := T.genericCan D σ) (T.products.unlam h)
    (Universe.decode ev) (Universe.decode eu) (T.can_pull D σ A rfl) hi⟩
  exact ((Pull.sub inv (T.spec A)).unComp rfl hi).castL _ |>.castL _

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
