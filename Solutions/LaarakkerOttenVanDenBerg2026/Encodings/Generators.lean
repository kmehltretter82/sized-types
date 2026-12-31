import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Fiber

/-! Generators for the polynomial comparison. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

open Parametricity
namespace Poly
variable (T : CoreTheory C) (A : T.univ.Code Γ) (B : T.univ.Code (C.ext Γ (T.univ.el A)))

theorem cast_back {X Y : C.Ty Γ} (e : X = Y) :
    C.comp (C.castExt e) (C.castExt e.symm) = C.id :=
  match Y, e with | _, rfl => C.id_comp _

theorem pack_iso :
    ∃ j : C.Sub (C.ext (C.ext Γ (T.univ.el A)) (T.univ.el B)) (C.ext Γ (carrier T A B)),
      T.Extends j ∧ C.comp C.fst j = C.comp C.fst C.fst ∧
        C.comp (T.small.sigmaSplit A B) j = C.id ∧ C.comp j (T.small.sigmaSplit A B) = C.id :=
  (T.sums.split_iso (T.univ.el A) (T.univ.el B) T.sumSubstitution).elim fun i hi ↦
    let j := C.comp (C.castExt (T.small.el_sigma A B).symm) i
    let s := T.small.sigmaSplit A B
    have e : C.comp (C.comp (T.sums.split (T.univ.el A) (T.univ.el B)) (C.castExt (T.small.el_sigma A B))) (C.comp (C.castExt (T.small.el_sigma A B).symm) i) = C.id := by
      rw [C.assoc,
        ← C.assoc (C.castExt _), cast_back, C.id_comp, hi.1]
    have k : C.comp (C.comp (C.castExt (T.small.el_sigma A B).symm) i) (C.comp (T.sums.split (T.univ.el A) (T.univ.el B)) (C.castExt (T.small.el_sigma A B))) = C.id := by
      rw [C.assoc, ← C.assoc i, hi.2, C.id_comp, cast_back]
    have b := (congrArg (fun z ↦ C.comp z j) (T.small.sigmaSplit_base A B).symm).trans
      ((C.assoc _ _ _).trans ((congrArg (C.comp _) e).trans (C.comp_id _)))
    ⟨j, CoreTheory.Extends.of_iso s e k, b, e, k⟩

theorem lift_twice {δ : C.Sub Θ Δ} {σ : C.Sub Δ Γ} :
    let e := (C.tySub_id _).trans ((C.tySub_comp (T.univ.el A) σ δ).symm.trans
      (congrArg (fun X ↦ C.tySub X δ) (T.univ.el_sub A σ)))
    C.comp (C.lift (C.comp σ δ) (T.univ.el A)) (C.liftAs C.id _ _ e) =
      C.comp (T.univ.liftEl σ A) (C.lift δ (T.univ.el (T.univ.sub A σ))) :=
  C.sub_ext (by erw [← C.assoc, C.lift_fst, C.assoc, C.liftAs_fst, C.id_comp,
    ← C.assoc, T.univ.liftEl_fst, C.assoc σ C.fst, C.lift_fst, C.assoc]
                rfl)
    (((Pull.liftVar rfl).comp (Pull.liftVar _)).tm.trans
      (((Pull.liftElVar rfl).comp (Pull.liftVar rfl)).tm.symm))


theorem split_after {δ : C.Sub Θ Δ} {σ : C.Sub Δ Γ}
    {B' : T.univ.Code (C.ext Δ (T.univ.el (T.univ.sub A σ)))}
    (eb : T.univ.sub B (T.univ.liftEl σ A) = B')
    (a : C.Tm Θ (shape T (T.univ.sub A σ) δ))
    (b : C.Tm Θ (C.tySub (T.univ.el B') (C.pair δ a)))
    (i : C.Sub Θ (C.ext Γ (carrier T A B))) (ei : C.comp C.fst i = C.comp σ δ)
    (hi : HEq (C.tmSub C.snd i) (packed T _ B' δ a b)) :
    C.comp C.fst (C.comp (T.small.sigmaSplit A B) i) =
      C.comp (T.univ.liftEl σ A) (C.pair δ a) ∧
    HEq (C.tmSub C.snd (C.comp (T.small.sigmaSplit A B) i)) b :=
  let γ := C.comp σ δ
  let l := T.univ.liftEl σ A
  let ea := (C.tySub_comp (T.univ.el A) σ δ).symm.trans
      (congrArg (fun X ↦ C.tySub X δ) (T.univ.el_sub A σ))
  let a₀ := C.castTm ea.symm a
  have ha : C.comp l (C.pair δ a) = C.pair γ a₀ :=
    C.pair_unique _ _ _ (by erw [← C.assoc, T.univ.liftEl_fst, C.assoc, C.pair_fst])
      (((Pull.liftElVar (U := T.univ) (X := A) (σ := σ) rfl).comp (Pull.var δ a)).tm.trans
        (C.castTm_heq _ _).symm)
  let d := (congrArg (C.tySub (T.univ.el B)) ha.symm).trans
    ((C.tySub_comp _ _ _).symm.trans (congrArg (fun X ↦ C.tySub X _) (Universe.decode eb)))
  let b₀ := C.castTm d.symm b
  let e := (C.tySub_id _).trans ea
  have ek : C.tySub (branch T A B γ) (C.liftAs C.id _ _ e) =
      branch T (T.univ.sub A σ) B' δ :=
    (C.tySub_comp _ _ _).trans ((congrArg (C.tySub _) (lift_twice T A)).trans
      ((C.tySub_comp _ _ _).symm.trans (congrArg (fun X ↦ C.tySub X _) (Universe.decode eb))))
  have h := packed_pull (T := T) (A := A) (B := B) (σ := γ) (ρ := δ) e ek
    ((Pull.ident a).castL ea.symm) ((Pull.ident b).castL d.symm)
  have he := C.pair_unique γ (packed T A B γ a₀ b₀) i ei
    (hi.trans (h.tm.symm.trans (C.tmSub_id _)))
  have hs := (congrArg (C.comp (T.small.sigmaSplit A B)) he).trans (split_packed T A B γ a₀ b₀)
  ⟨(congrArg (C.comp C.fst) hs).trans ((C.pair_fst _ _).trans ha.symm),
   ((Pull.var _ b₀).changeSub hs.symm).tm.trans (C.castTm_heq _ _)⟩

theorem collect_on {H L : T.Family Γ} {O : T.univ.Code Γ}
    (e : T.fixSize O = L) (u : C.Tm _ (T.hom H L))
    (i : C.Sub Δ (C.ext _ (T.univ.el H))) :
    HEq (C.tmSub C.snd (C.comp (T.applySub (T.collect e u)) (C.comp (T.ex.pairSub H) i)))
      (C.tmSub (T.plug u) i) :=
  have k := Pull.app_sub (T.collect e u) (C.pair_fst _ _) (Pull.var (T.two H) (T.ex.pair H))
  have p : Pull (T.ex.pairSub H) (T.plug (T.collect e u)) (T.plug u) :=
    (show Pull (T.ex.pairSub H) (T.plug (T.collect e u)) (T.branch e u) from
      (congrArg (Pull (T.ex.pairSub H) (T.plug (T.collect e u)))
        (T.ex.rec_beta T.functions H O (T.branch e u))).mp k).ofCastR
  ((Pull.var _ (T.plug (T.collect e u))).comp (p.comp (Pull.sub _ i))).tm

theorem collect_base {H L : T.Family Γ} {O : T.univ.Code Γ}
    (e : T.fixSize O = L) (u : C.Tm _ (T.hom H L))
    (i : C.Sub Δ (C.ext _ (T.univ.el H))) :
    C.comp C.fst (C.comp (T.applySub (T.collect e u)) (C.comp (T.ex.pairSub H) i)) =
      C.comp C.fst (C.comp C.fst i) := by
  erw [← C.assoc, C.pair_fst, ← C.assoc, ExistentialSizeQuantifier.pairSub, C.pair_fst, C.assoc]

theorem lift_extends_as {δ : C.Sub Δ Γ} {ε : C.Sub Γ Δ}
    (h : C.comp δ ε = C.id) (k : C.comp ε δ = C.id)
    {Z : T.univ.Code Γ} {W : T.univ.Code Δ} (e : T.univ.sub Z δ = W) :
    T.Extends (T.univ.liftElAs δ Z W e) :=
  match W, e with | _, rfl => T.lift_extends h k Z

abbrev leftBase (Q : T.univ.Code (C.ext _ (T.univ.el (T.fixSize A)))) :=
  C.comp (@C.fst _ (T.univ.el (T.fixSize A))) (@C.fst _ (T.univ.el Q))

theorem compare_sums
    {Q W : T.univ.Code (C.ext _ (T.univ.el (T.fixSize A)))}
    {H L : T.Family (C.ext Γ (T.univ.el A))}
    (eh : T.univ.sub H (interchange T.size A) = Q)
    (ew : T.univ.sub B (T.univ.liftEl (@C.fst Γ (T.size.type Γ)) A) = W)
    (e : T.fixSize (T.small.sigma A B) = T.small.sigma (T.fixSize A) W)
    (d : T.fixSize B = L)
    (f : C.Tm _ (T.hom (T.small.sigma (T.fixSize A) Q) (T.small.sigma (T.fixSize A) W)))
    (g : C.Tm _ (T.hom H L))
    (h : T.Invertible (T.collect d g))
    (a : C.Tm _ (shape T (T.fixSize A) (leftBase T A Q))) (ea : C.pair (leftBase T A Q) a = C.fst)
    (b : C.Tm _ (C.tySub (T.univ.el W) (C.pair (leftBase T A Q) a)))
    (hf : ∀ i : C.Sub (C.ext _ (T.univ.el Q))
        (C.ext _ (carrier T (T.fixSize A) Q)), C.comp (T.small.sigmaSplit (T.fixSize A) Q) i = C.id →
      HEq (C.tmSub (T.plug f) i) (packed T _ W _ a b))
    (hg : HEq (C.tmSub (T.plug g) (T.univ.liftElAs _ H Q eh)) b) :
    T.Invertible (T.collect e f) :=
  (pack_iso T (T.fixSize A) Q).elim fun i hi ↦
  (pack_iso T A B).elim fun j hj ↦
    let l := T.univ.liftElAs _ H Q eh
    let k := C.comp (T.ex.pairSub H) l
    let m := C.comp (T.ex.pairSub (T.small.sigma (T.fixSize A) Q)) i
    let u := C.comp (T.applySub (T.collect e f)) m
    let v := C.comp (T.applySub (T.collect d g)) k
    have hu := (collect_base T e f i).trans (congrArg (C.comp C.fst) hi.2.1)
    have hv := (collect_base T d g l).trans
      ((congrArg (C.comp C.fst) (T.univ.liftElAs_fst _ _ _ eh)).trans
        ((C.assoc _ _ _).symm.trans (congrArg (fun z ↦ C.comp z C.fst) (interchange_fst T.size A))))
    have p := split_after T A B ew a b u hu ((collect_on T e f i).trans (hf i hi.2.2.1))
    have ev : C.comp (T.small.sigmaSplit A B) u = v :=
      C.sub_ext (p.1.trans ((congrArg (C.comp _) ea).trans hv.symm))
        (p.2.trans ((collect_on T d g l).trans hg).symm)
    have eq : u = C.comp j v :=
      (C.id_comp u).symm.trans ((congrArg (fun z ↦ C.comp z u) hj.2.2.2.symm).trans
        ((C.assoc _ _ _).trans (congrArg (C.comp j) ev)))
    have hl := lift_extends_as T (interchange_inverse T.size A) (inverse_interchange T.size A) eh
    T.fiber_test (T.collect e f) (T.collect d g) h
      ((CoreTheory.Extends.existential _).comp hi.1) hj.1
      ((CoreTheory.Extends.existential _).comp hl) C.fst hj.2.1 eq ⟨_,rfl⟩ ⟨_,rfl⟩

end Poly
end LaarakkerOttenVanDenBerg2026.V2.Theory
