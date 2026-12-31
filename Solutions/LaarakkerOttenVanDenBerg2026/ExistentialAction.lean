import Solutions.LaarakkerOttenVanDenBerg2026.ArrowCalculus

/-! # Existential quantification on arrows

All calculations on constructors are strict. For arbitrary inputs we
use small dependent elimination into an identity type, then funext.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ}
    {U : Universe C} {I : IdentityTypes C} {Z : SizeRules C U I}
    {E : ExistentialSizeQuantifier C U I Z} {F : FunctionTypes C}
    {A B D : U.Code (C.ext Γ (Z.type Γ))}

namespace ExistentialSizeQuantifier

abbrev base (A : U.Code (C.ext Γ (Z.type Γ))) :=
  C.comp (@C.fst Γ (Z.type Γ)) (@C.fst _ (U.el A))

theorem rec_beta (E : ExistentialSizeQuantifier C U I Z) (F : FunctionTypes C)
    (A : U.Code (C.ext Γ (Z.type Γ))) (Y : U.Code Γ)
    (b : C.Tm _ (C.tySub (U.el Y) (base A))) :
    F.app (F.sub (E.recursor F A Y b) (base A)) (E.pair A) = b := by
  have he : C.tySub (U.el (U.sub Y C.fst)) (E.pairSub A) = C.tySub (U.el Y) (base A) := by
    erw [← U.el_sub, C.tySub_comp, pairSub, C.pair_fst]
  let w := C.castTm he.symm b
  have h : Pull (E.pairSub A) (E.elim A _ w) b :=
    ⟨he, (heq_of_eq (E.beta A _ w)).trans (C.castTm_heq _ _)⟩
  exact eq_of_heq ((F.beta_sub _ (base A) (E.pair A)).trans (h.castL (U.el_sub Y C.fst).symm).tm)

variable (E : ExistentialSizeQuantifier C U I Z) (F : FunctionTypes C)
    (f : SmallHom U F A B)

theorem map_beta :
    F.app (F.sub (E.map F A B f) (base A)) (E.pair A) =
      E.pairAt B C.fst (F.app (F.sub f C.fst) C.snd) := E.rec_beta F A _ _

theorem pairAt_pull (A : U.Code (C.ext Γ (Z.type Γ)))
    (δ : C.Sub Δ (C.ext Γ (Z.type Γ))) (x : C.Tm Δ (C.tySub (U.el A) δ)) :
    Pull (C.pair δ x) (E.pair A) (E.pairAt A δ x) :=
  (Pull.sub _ _).castR _

theorem pairAt_generic (A : U.Code (C.ext Γ (Z.type Γ))) :
    E.pairAt A C.fst C.snd = E.pair A :=
  ((E.pairAt_pull A C.fst C.snd).changeSub (C.pair_fst_snd _)).atId.symm

theorem pairAt_natural {τ : C.Sub Θ Δ}
    {δ : C.Sub Δ (C.ext Γ (Z.type Γ))} {δ' : C.Sub Θ (C.ext Γ (Z.type Γ))}
    (e : C.comp δ τ = δ') {x : C.Tm Δ (C.tySub (U.el A) δ)}
    {x' : C.Tm Θ (C.tySub (U.el A) δ')} (h : Pull τ x x') :
    Pull τ (E.pairAt A δ x) (E.pairAt A δ' x') := by
  refine (E.pairAt_pull A δ x).unComp ?_ (E.pairAt_pull A δ' x')
  apply C.pair_unique
  · rw [← C.assoc, C.pair_fst, e]
  · exact ((Pull.var δ x).comp h).tm

theorem map_at (δ : C.Sub Δ (C.ext Γ (Z.type Γ))) (x : C.Tm Δ (C.tySub (U.el A) δ)) :
    F.app (F.sub (E.map F A B f) (C.comp C.fst δ)) (E.pairAt A δ x) =
      E.pairAt B δ (F.app (F.sub f δ) x) := by
  have e : C.comp (base A) (C.pair δ x) = C.comp C.fst δ := by rw [base, C.assoc, C.pair_fst]
  have h := Pull.app_sub (E.map F A B f) e (E.pairAt_pull A δ x)
  rw [E.map_beta] at h
  exact h.unique (E.pairAt_natural (C.pair_fst _ _)
    (Pull.app_sub f (C.pair_fst _ _) (Pull.var δ x)))

end ExistentialSizeQuantifier

namespace CoreTheory
open ExistentialSizeQuantifier
variable (T : CoreTheory C) (A B D : T.univ.Code (C.ext Γ (T.size.type Γ)))

theorem exists_identity :
    Joined T (T.ex.map T.functions A A (T.functions.identity (T.univ.el A)))
      (T.functions.identity _) := by
  apply Joined.on_generators (Extends.existential A) ⟨_, rfl⟩
  apply Joined.of_eq
  rw [T.ex.map_beta, T.functions.id_at, T.functions.id_at, T.ex.pairAt_generic]

theorem exists_comp (g : SmallHom T.univ T.functions B D) (f : SmallHom T.univ T.functions A B) :
    Joined T (T.ex.map T.functions A D (T.functions.compose g f))
      (T.functions.compose (T.ex.map T.functions B D g) (T.ex.map T.functions A B f)) := by
  apply Joined.on_generators (Extends.existential A) ⟨_, rfl⟩
  apply Joined.of_eq
  rw [T.ex.map_beta, T.functions.comp_at, T.functions.comp_at, T.ex.map_beta]
  exact (T.ex.map_at _ _ _ _).symm

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
