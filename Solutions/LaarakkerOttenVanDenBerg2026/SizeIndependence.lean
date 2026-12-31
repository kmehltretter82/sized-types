import Solutions.LaarakkerOttenVanDenBerg2026.Retraction

/-! # Maps from sizes into a fixed small type are pointwise constant

Use existential parametricity over the empty product. The existential
type on the bounded side has an element over each size. Any two of these
elements are joined by a path since the other side is an empty product.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence InternalPath
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {A B : C.Ty Γ}
    {F : FunctionTypes C} {P : DependentProducts C} {I : IdentityTypes C}
    {J : IdentityElimination C I} {S : DependentSums C}
    {f : C.Tm Γ (F.arr A B)} {σ : C.Sub Δ Γ}

theorem InternalEquivalence.left_inverse (h : C.Tm Γ (isEquiv F P I S J f)) :
    ∃ g : C.Tm Γ (F.arr B A), Nonempty (C.Tm Γ (homotopyType F P I f g)) := by
  let g := S.fst h
  let G := F.arr B A
  let f₁ := F.sub f (@C.fst Γ G)
  let g₁ := C.castTm (F.arr_sub B A C.fst) (@C.snd Γ G)
  let H := homotopyType F P I f₁ g₁
  have hf := (Pull.fn f (@C.fst Γ G)).unComp (C.termSub_fst g) (Pull.ident f)
  have hg := (Pull.varAt g).castL (F.arr_sub B A C.fst)
  have eh := Pull.homTy P I hf hg (C.tySub_fst_termSub A g) (C.tySub_fst_termSub B g)
  refine ⟨g, ⟨C.castTm eh (S.fst (C.castTm (S.sigma_sub H _ (C.termSub g)) (S.snd h)))⟩⟩

namespace CoreTheory
variable (T : CoreTheory C)

theorem reflect_path {f : C.Tm Γ (T.functions.arr A B)}
    (h : C.Tm Γ (isEquiv T.functions T.products T.identities T.sums T.identityElimination f))
    (x y : C.Tm Δ (C.tySub A σ))
    (p : C.Tm Δ (T.identities.id (C.tySub B σ)
      (T.functions.app (T.functions.sub f σ) x) (T.functions.app (T.functions.sub f σ) y))) :
    Nonempty (C.Tm Δ (T.identities.id _ x y)) := by
  obtain ⟨g, ⟨η⟩⟩ := left_inverse h
  let a := homotopyAt T.functions T.products T.identities f g η σ x
  let b := homotopyAt T.functions T.products T.identities f g η σ y
  let q := ap T.functions T.identities T.identityElimination (T.functions.sub g σ) p
  let D := T.identities.basedPath x
  let r := transport T.identities T.identityElimination D q
    (C.castTm (T.identities.basedPath_sub _ _).symm
      (InternalPath.symm T.identities T.identityElimination a))
  exact ⟨C.castTm (T.identities.basedPath_sub x y)
    (transport T.identities T.identityElimination D b r)⟩

theorem empty_pi_path (B : T.univ.Code (C.ext Γ (T.univ.el T.base.empty)))
    (σ : C.Sub Δ Γ) (x y : C.Tm Δ (C.tySub (T.univ.el (T.small.pi T.base.empty B)) σ)) :
    Nonempty (C.Tm Δ (T.identities.id _ x y)) := by
  have e : C.tySub (T.univ.el T.base.empty) σ = T.univ.el T.base.empty :=
    (T.univ.el_sub _ _).trans (congrArg T.univ.el (T.base.empty_sub σ))
  revert x y
  rw [T.small.el_pi, T.products.pi_sub_as _ _ _ _ e]
  intro x y
  exact ⟨T.funext.funextApply (T.products.lam (T.base.emptyElim _))⟩

end CoreTheory

namespace Pull

theorem app_sub {τ : C.Sub Θ Δ} {ρ : C.Sub Θ Γ} (f : C.Tm Γ (F.arr A B))
    (e : C.comp σ τ = ρ) {x : C.Tm Δ (C.tySub A σ)} {y : C.Tm Θ (C.tySub A ρ)}
    (h : Pull τ x y) :
    Pull τ (F.app (F.sub f σ) x) (F.app (F.sub f ρ) y) :=
  ((fn f σ).unComp e (fn f ρ)).app h
    ((C.tySub_comp _ _ _).trans (congrArg (C.tySub B) e))

theorem factor {τ : C.Sub Θ Δ} {ρ : C.Sub Θ Γ} (e : C.comp σ τ = ρ)
    (x : C.Tm Δ (C.tySub A σ)) :
    ∃ y : C.Tm Θ (C.tySub A ρ), Pull τ x y :=
  ⟨_, (sub x τ).castR ((C.tySub_comp _ _ _).trans (congrArg (C.tySub A) e))⟩

end Pull

namespace ParametricTheory
open Parametricity CoreTheory
variable (T : ParametricTheory C)

theorem sizes_test (Γ : C.Ctx) :
    ∃ D : T.univ.Code (C.ext Γ (T.size.type Γ)),
      Nonempty (C.Tm _ (T.univ.el D)) ∧
      ∀ {Δ : C.Ctx} (σ : C.Sub Δ Γ) (x y : C.Tm Δ (C.tySub (T.univ.el (T.ex.code D)) σ)),
        Nonempty (C.Tm Δ (T.identities.id _ x y)) := by
  let X := T.base.empty (Γ := Γ)
  let Y := T.base.empty (Γ := C.ext (C.ext Γ (T.univ.el X)) (T.size.type _))
  let D := existsPiFiber T.size T.small T.ex X Y
  let f := existsPiMap T.size T.functions T.small T.ex T.exSubstitution X Y
  refine ⟨D, ?_, ?_⟩
  · have aux (A : T.univ.Code (C.ext Γ (T.size.type Γ))) (e : A = T.base.empty)
        (B : T.univ.Code (C.ext _ (T.univ.el A))) :
        Nonempty (C.Tm _ (T.univ.el (T.small.pi A B))) := by
      subst A
      exact ⟨(T.piSections _ B).symm (T.base.emptyElim _)⟩
    exact aux _ (T.base.empty_sub C.fst) _
  · intro Δ σ x y
    obtain ⟨p⟩ := T.empty_pi_path (T.ex.code Y) σ
      (T.functions.app (T.functions.sub f σ) x) (T.functions.app (T.functions.sub f σ) y)
    exact T.reflect_path (T.parametricity.existsPi X Y) x y p

theorem size_independent (sm : T.toCoreTheory.Small A)
    (t : C.Tm (C.ext Γ (T.size.type Γ)) (C.tySub A C.fst))
    {i j : C.Sub Δ (C.ext Γ (T.size.type Γ))} (hi : C.comp C.fst i = σ)
    (hj : C.comp C.fst j = σ) {x y : C.Tm Δ (C.tySub A σ)}
    (hx : Pull i t x) (hy : Pull j t y) : Nonempty (C.Tm Δ (T.identities.id _ x y)) := by
  obtain ⟨D, ⟨u⟩, h⟩ := T.sizes_test Γ
  let ρ := C.comp (@C.fst Γ (T.size.type Γ)) (@C.fst _ (T.univ.el D))
  let v := C.castTm (C.tySub_comp A C.fst C.fst) (C.tmSub t (@C.fst _ (T.univ.el D)))
  obtain ⟨f, hf⟩ := (Extends.existential (T := T.toCoreTheory) D).arrow sm v
  have preimage (k : C.Sub Δ (C.ext Γ (T.size.type Γ))) (hk : C.comp C.fst k = σ)
      (z : C.Tm Δ (C.tySub A σ)) (hz : Pull k t z) :
      ∃ a : C.Tm Δ (C.tySub (T.univ.el (T.ex.code D)) σ), T.functions.app (T.functions.sub f σ) a = z := by
    let l := C.pair k (C.tmSub u k)
    have e : C.comp ρ l = σ := by
      dsimp only [ρ, l]
      rw [C.assoc, C.pair_fst, hk]
    obtain ⟨a, ha⟩ := Pull.factor e (T.ex.pair D)
    have eq := Pull.app_sub f e ha
    rw [hf] at eq
    exact ⟨a, eq.unique ((hz.over (x := C.tmSub u k)).castL _)⟩
  obtain ⟨a, rfl⟩ := preimage _ hi x hx
  obtain ⟨b, rfl⟩ := preimage _ hj y hy
  obtain ⟨p⟩ := h σ a b
  exact ⟨ap T.functions T.identities T.identityElimination (T.functions.sub f σ) p⟩

end ParametricTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
