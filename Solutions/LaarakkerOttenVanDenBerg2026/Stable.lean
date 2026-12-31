import Solutions.LaarakkerOttenVanDenBerg2026.Existential

/-! # From uniform realizers to stable internal equivalences -/

namespace LaarakkerOttenVanDenBerg2026.V2.Interpretation.Realization
open Extensionality Theory.InternalEquivalence
noncomputable section
variable {Γ Δ : Assembly.{1}} {P Q : universeRules.Code Γ} {r s : ℕ → ℕ}

abbrev Map (A B : universeRules.Code Γ) :=
  Tm Γ (functions.arr (universeRules.el A) (universeRules.el B))

structure InverseData (P Q : universeRules.Code Γ) (r s : ℕ → ℕ) : Prop where
  tracked : ∃ c, ∀ γ n, (Q.toFun γ).down.rel n n → s n ∈ Kleene.app c n
  respects : ∀ γ, ∀ {m n}, (Q.toFun γ).down.rel m n → (P.toFun γ).down.rel (s m) (s n)
  left : ∀ γ, ∀ {n}, (P.toFun γ).down.rel n n → (P.toFun γ).down.rel (s (r n)) n
  right : ∀ γ, ∀ {n}, (Q.toFun γ).down.rel n n → (Q.toFun γ).down.rel (r (s n)) n

variable {f : Map P Q} {g : Map Q P}

def inverseBody (h : InverseData P Q r s) :
    Tm (cwf.ext Γ (universeRules.el Q)) (cwf.tySub (universeRules.el P) cwf.fst) where
  toFun p := ULift.up (Bounds.Maps.map s (h.respects p.1) p.2.down)
  tracked := by
    obtain ⟨c, hc⟩ := h.tracked
    refine ⟨Kleene.compCode c Kleene.sndCode, fun p n hn ↦ ⟨_, ?_, Bounds.Maps.realizes s
      (h.respects p.1) hn.2⟩⟩
    simp only [Kleene.app_compCode, Kleene.app_sndCode, Part.bind_some]
    exact hc p.1 _ ((Q.toFun p.1).down.rel_of_realises hn.2 hn.2)

def inv (h : InverseData P Q r s) : Map Q P :=
  functions.lam (inverseBody h)

theorem inv_computes (h : InverseData P Q r s) : Computes (inv h) s :=
  abs fun γ _ _ hn ↦ Bounds.Maps.realizes s (h.respects γ) hn

theorem computes_unique {f' : Map P Q} (hf : Computes f r) (hf' : Computes f' r) :
    f = f' :=
  (functions.eta f).symm.trans ((congrArg (functions.lam (A := universeRules.el P) (B := universeRules.el Q))
    (Assembly.Tm.ext fun p ↦ ((P.toFun p.1).down.realised p.2.down).elim fun n hn ↦
      perAssembly_modest (Q.toFun p.1).down (r n) _ _
        (hf p.1 p.2 n hn) (hf' p.1 p.2 n hn))).trans (functions.eta f'))

theorem cancels (hf : Computes f r) (hg : Computes g s)
    (e : ∀ γ, ∀ {n}, (P.toFun γ).down.rel n n → (P.toFun γ).down.rel (s (r n)) n) :
    functions.app (functions.sub g (@cwf.fst Γ (universeRules.el P)))
      (functions.app (functions.sub f cwf.fst) cwf.snd) = cwf.snd :=
  Assembly.Tm.ext fun p ↦ ((P.toFun p.1).down.realised p.2.down).elim fun n hn ↦
    perAssembly_modest (P.toFun p.1).down (s (r n)) _ _
      (hg p.1 _ _ (hf p.1 p.2 n hn))
      ((P.toFun p.1).down.realises_of_rel (e p.1 ((P.toFun p.1).down.rel_of_realises hn hn)) hn)

def homotopy (hf : Computes f r) (hg : Computes g s)
    (e : ∀ γ, ∀ {n}, (P.toFun γ).down.rel n n → (P.toFun γ).down.rel (s (r n)) n) :
    Tm Γ (homotopyType functions products identityRules f g) :=
  products.lam (path (cancels hf hg e))

def fromHomotopies {A B : Ty Γ}
    (a : Tm Γ (functions.arr A B)) (b : Tm Γ (functions.arr B A))
    (l : Tm Γ (homotopyType functions products identityRules a b))
    (r : Tm Γ (homotopyType functions products identityRules b a)) :
    Tm Γ (EquivTy a) := by
  refine sums.pair b ?_
  refine pairSub l ?_
  refine pairSub r ?_
  exact cwf.tmSub (coh _ _ _ _) _

def witness (hf : Computes f r) (h : InverseData P Q r s) : Tm Γ (EquivTy f) :=
  fromHomotopies f (inv h) (homotopy hf (inv_computes h) h.left)
    (homotopy (inv_computes h) hf h.right)

theorem pair_heq {A : Ty Γ} {E F : Ty (cwf.ext Γ A)}
    (e : E = F) (ht : Thin E)
    {p : Tm Γ (sums.sigma A E)} {q : Tm Γ (sums.sigma A F)}
    (h : sums.fst p = sums.fst q) : HEq p q := by
  subst F
  have pair_eq (a b : Tm Γ A) (hab : a = b)
      (x : Tm Γ (cwf.tySub E (cwf.termSub a))) (y : Tm Γ (cwf.tySub E (cwf.termSub b))) :
      sums.pair a x = sums.pair b y := by
    cases hab
    exact congrArg (sums.pair a) ((ht (cwf.termSub a)).elim x y)
  exact heq_of_eq ((sums.eta p).symm.trans ((pair_eq _ _ h _ _).trans (sums.eta q)))

theorem pair_natural {X : Ty Γ} {E : Ty (cwf.ext Γ X)}
    (σ : cwf.Sub Δ Γ) {F : Ty (cwf.ext Δ (cwf.tySub X σ))}
    (p : Tm Γ (sums.sigma X E)) (q : Tm Δ (sums.sigma (cwf.tySub X σ) F))
    (e : cwf.tySub E (cwf.lift σ X) = F) (ht : Thin E)
    (h : cwf.tmSub (sums.fst p) σ = sums.fst q) :
    HEq (cwf.tmSub p σ) q :=
  pair_heq (p := cwf.castTm (sums.sigma_sub X E σ) (cwf.tmSub p σ)) (q := q)
    e (fun τ ↦ ht (cwf.comp (cwf.lift σ X) τ))
    ((sumSubstitution.fst_sub p σ).symm.trans h)

theorem transport_equiv {X Y : Ty Γ} (σ : cwf.Sub Δ Γ)
    {a : Tm Γ (functions.arr X Y)}
    {b : Tm Δ (functions.arr (cwf.tySub X σ) (cwf.tySub Y σ))}
    {p : Tm Γ (EquivTy a)} {q : Tm Δ (EquivTy b)}
    (he : functions.sub a σ = b)
    (hg : cwf.tmSub (sums.fst p) σ = sums.fst q) :
    HEq (cwf.tmSub p σ) q := by
  subst b
  refine pair_natural σ p q ?_ (thin_sigma (thin_pi (thin_id _ _))
    (thin_sigma (thin_pi (thin_id _ _)) (thin_pi (thin_id _ _)))) hg
  simp only [coh_type]
  rfl

theorem fst_witness (hf : Computes f r) (h : InverseData P Q r s) :
    sums.fst (witness hf h) = inv h :=
  sums.fst_pair _ _

theorem natural (σ : cwf.Sub Δ Γ) {f' : Map (universeRules.sub P σ) (universeRules.sub Q σ)}
    (hf : Computes f r) (h : InverseData P Q r s)
    (hf' : Computes f' r) (h' : InverseData (universeRules.sub P σ) (universeRules.sub Q σ) r s) :
    HEq (cwf.tmSub (witness hf h) σ) (witness hf' h') := by
  have e : functions.sub f σ = f' :=
    computes_unique (P := universeRules.sub P σ) (Q := universeRules.sub Q σ) (reindex hf σ) hf'
  have k : functions.sub (inv h) σ = inv h' :=
    computes_unique (P := universeRules.sub Q σ) (Q := universeRules.sub P σ)
      (reindex (inv_computes h) σ) (inv_computes h')
  exact transport_equiv (p := witness hf h) (q := witness hf' h') σ e
    ((congrArg (fun x ↦ cwf.tmSub x σ) (fst_witness hf h)).trans
      (k.trans (fst_witness hf' h').symm))

end
end LaarakkerOttenVanDenBerg2026.V2.Interpretation.Realization
