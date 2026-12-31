import Solutions.LaarakkerOttenVanDenBerg2026.InitialFold

/-! # The small sized hom and the large product of arrows

Abstraction and evaluation yield a natural bijection of contextual
terms. Its two directions are realized by internal arrows.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {A B : T.Family Γ}

abbrev wide (A B : T.Family Γ) := T.products.pi (T.size.type Γ) (T.hom A B)

theorem wide_sub {A' B' : T.Family Δ} (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B') :
    C.tySub (T.wide A B) σ = T.wide A' B' :=
  (T.size.pi_sub T.products _ _).trans (congrArg (T.products.pi _) (T.hom_sub ea eb))

def widen (f : C.Tm Γ (T.shom A B)) : C.Tm Γ (T.wide A B) :=
  T.products.lam (T.atSize f)

def narrow (g : C.Tm Γ (T.wide A B)) : C.Tm Γ (T.shom A B) :=
  T.absorb (T.products.unlam g)

theorem widen_narrow (g : C.Tm Γ (T.wide A B)) : T.widen (T.narrow g) = g := by
  unfold widen narrow atSize absorb
  rw [Sized.eval_ofAt, T.products.eta]

theorem narrow_widen (f : C.Tm Γ (T.shom A B)) : T.narrow (T.widen f) = f := by
  unfold narrow widen atSize absorb
  rw [T.products.beta, Sized.ofAt_eval]

theorem widen_pull {A' B' : T.Family Δ} (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B')
    {f : C.Tm Γ (T.shom A B)} {f' : C.Tm Δ (T.shom A' B')} (h : Pull σ f f') :
    Pull σ (T.widen f) (T.widen f') :=
  ⟨T.wide_sub ea eb, T.size.lam_subst T.products σ (T.hom_sub ea eb) (h.evalSize ea eb).tm⟩

theorem narrow_pull {A' B' : T.Family Δ} (ea : T.univ.sub A (T.size.lift σ) = A')
    (eb : T.univ.sub B (T.size.lift σ) = B')
    {f : C.Tm Γ (T.wide A B)} {f' : C.Tm Δ (T.wide A' B')} (h : Pull σ f f') :
    Pull σ (T.narrow f) (T.narrow f') :=
  Pull.absorb ea eb ⟨T.hom_sub ea eb, T.size.unlam_subst T.products σ (T.hom_sub ea eb) h.tm⟩

abbrev wideTy (A B : T.Family Γ) (σ : C.Sub Δ Γ) :=
  T.wide_sub (σ := σ) (A := A) (B := B) rfl rfl

abbrev sizedTy (A B : T.Family Γ) (σ : C.Sub Δ Γ) :=
  T.shom_sub (σ := σ) (A := A) (B := B) rfl rfl

def expandHom (A B : T.Family Γ) : Arr T (T.shom A B) (T.wide A B) :=
  T.functions.lam (C.castTm (T.wideTy A B C.fst).symm
    (T.widen (C.castTm (T.sizedTy A B C.fst) C.snd)))

def contractHom (A B : T.Family Γ) : Arr T (T.wide A B) (T.shom A B) :=
  T.functions.lam (C.castTm (T.sizedTy A B C.fst).symm
    (T.narrow (C.castTm (T.wideTy A B C.fst) C.snd)))

theorem expand_app (f : C.Tm Γ (T.shom A B)) :
    T.functions.app (T.expandHom A B) f = T.widen f := by
  have e (D : T.Family Γ) := family_triangle (C.termSub_fst f) (T.family_id D)
  have h := T.widen_pull (e A) (e B) ((Pull.varAt f).castL (T.sizedTy A B C.fst))
  exact eq_of_heq ((T.functions.beta _ f).trans (h.castL (T.wideTy A B C.fst).symm).tm)

theorem contract_app (f : C.Tm Γ (T.wide A B)) :
    T.functions.app (T.contractHom A B) f = T.narrow f := by
  have e (D : T.Family Γ) := family_triangle (C.termSub_fst f) (T.family_id D)
  have h := T.narrow_pull (e A) (e B) ((Pull.varAt f).castL (T.wideTy A B C.fst))
  exact eq_of_heq ((T.functions.beta _ f).trans (h.castL (T.sizedTy A B C.fst).symm).tm)

theorem eval_path {f g : C.Tm Γ (T.shom A B)} (h : Joined T f g) :
    Joined T (T.atSize f) (T.atSize g) := by
  have k := h.ap (T.expandHom A B)
  rw [T.expand_app, T.expand_app] at k
  obtain ⟨p⟩ := k
  have q := T.products.unlam
    (InternalPath.happlyTerm T.products T.identities T.identityElimination p)
  unfold widen at q
  rw [T.products.beta, T.products.beta] at q
  exact ⟨q⟩

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
