import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Descent

/-! The existential adjunction on morphisms, with a change of source. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace CoreTheory
variable (T : CoreTheory C) {A : T.Family Γ} {A' : T.Family Δ}
    {B W : T.univ.Code Γ} {B' W' : T.univ.Code Δ}

abbrev toOrd (y : C.Tm Γ (T.shom A (T.fixSize B))) : C.Tm Γ (T.hom (T.ex.code A) B) :=
  T.collect rfl (T.atSize y)

abbrev toSized (A : T.Family Γ) (f : C.Tm Γ (T.hom (T.ex.code A) B)) :
    C.Tm Γ (T.shom A (T.fixSize B)) :=
  T.absorb (T.functions.lam (C.castTm (T.weakenTy B).symm
    (T.functions.app (T.functions.sub f (T.two A)) (T.ex.pair A))))

theorem ord_sub (ea : T.univ.sub A (T.size.lift σ) = A') (eb : T.univ.sub B σ = B')
    {y : C.Tm Γ (T.shom A (T.fixSize B))} {y' : C.Tm Δ (T.shom A' (T.fixSize B'))}
    (hy : Pull σ y y') : Pull σ (T.toOrd y) (T.toOrd y') :=
  T.collect_sub ea eb (hy.evalSize ea (T.sub_fixed eb))

theorem sized_sub (ea : T.univ.sub A (T.size.lift σ) = A') (eb : T.univ.sub B σ = B')
    {f : C.Tm Γ (T.hom (T.ex.code A) B)} {f' : C.Tm Δ (T.hom (T.ex.code A') B')}
    (hf : Pull σ f f') : Pull σ (T.toSized A f) (T.toSized A' f') :=
  let l := T.univ.liftElAs (T.size.lift σ) A A' ea
  have e : C.comp (T.two A) l = C.comp σ (T.two A') := by
    rw [two, ExistentialSizeQuantifier.base, C.assoc, T.univ.liftElAs_fst, ← C.assoc,
      T.size.lift_fst, C.assoc]
  have k := (Pull.fn f (T.two A)).unComp e (hf.comp (Pull.fn f' (T.two A')))
  have t := k.app (Pull.ex_pair T.exTermSubstitution ea)
    ((C.tySub_comp _ _ _).trans ((congrArg (C.tySub _) e).trans
      ((C.tySub_comp _ _ _).symm.trans (congrArg (fun X ↦ C.tySub X _) (Universe.decode eb)))))
  Pull.absorb ea (T.sub_fixed eb) (Pull.lam (Universe.decode ea) (Universe.decode (T.sub_fixed eb))
    (((t.castL (T.weakenTy B).symm).castR (T.weakenTy B').symm).changeSub
      (T.univ.liftElAs_eq_liftAs _ _ _ ea)))

theorem branch_sized (A : T.Family Γ) (f : C.Tm Γ (T.hom (T.ex.code A) B)) :
    T.branch (X := B) rfl (T.atSize (T.toSized A f)) =
      T.functions.app (T.functions.sub f (T.two A)) (T.ex.pair A) := by
  unfold branch atSize toSized absorb
  erw [Sized.eval_ofAt, T.functions.generic_beta]
  exact eq_of_heq ((C.castTm_heq _ _).trans (C.castTm_heq _ _))

theorem ord_sized (A : T.Family Γ) (f : C.Tm Γ (T.hom (T.ex.code A) B)) :
    Joined T (T.toOrd (T.toSized A f)) f :=
  Joined.on_generators (Extends.existential A) ⟨_, rfl⟩
    (Joined.of_eq ((T.ex.rec_beta T.functions A B _).trans (T.branch_sized A f)))

theorem sized_ord (y : C.Tm Γ (T.shom A (T.fixSize B))) : T.toSized A (T.toOrd y) = y :=
  have k := (T.branch_sized A (T.toOrd y)).trans (T.ex.rec_beta T.functions A B _)
  have e : T.atSize (T.toSized A (T.toOrd y)) = T.atSize y :=
    FunctionTypes.ext (eq_of_heq ((C.castTm_heq _ _).symm.trans
      ((heq_of_eq k).trans (C.castTm_heq _ _))))
  (Sized.ofAt_eval _ _ _ _ T.functionProducts _).symm.trans
    ((congrArg T.absorb e).trans (Sized.ofAt_eval _ _ _ _ T.functionProducts _))


abbrev adjTy (A : T.Family Γ) (B : T.univ.Code Γ) (σ : C.Sub Δ Γ) :=
  T.shom_sub (A := A) (σ := σ) rfl (T.sub_fixed (A := B) rfl)

abbrev forward (A : T.Family Γ) (B : T.univ.Code Γ)
    (u : C.Tm Γ (T.hom (T.ex.code A) W)) : Arr T (T.hom W B) (T.shom A (T.fixSize B)) :=
  let π := @C.fst Γ (T.hom W B)
  let a := T.univ.sub A (T.size.lift π)
  let u' := C.castTm (T.hom_sub (T.sub_ex (L := A) (σ := π) rfl) (B := W) rfl)
    (C.tmSub u π)
  let f := C.castTm (SmallHom.type_sub T.univ T.functions W B π) C.snd
  T.functions.lam (C.castTm (T.adjTy A B π).symm (T.toSized a (T.functions.compose f u')))

theorem forward_value (A : T.Family Γ) (u : C.Tm Γ (T.hom (T.ex.code A) W))
    (f : C.Tm Γ (T.hom W B)) :
    T.functions.app (T.forward A B u) f = T.toSized A (T.functions.compose f u) :=
  let π := @C.fst Γ (T.hom W B)
  have e (Z : T.univ.Code Γ) : T.univ.sub (T.univ.sub Z π) (C.termSub f) = Z := by
    rw [T.univ.sub_comp, C.termSub_fst, T.univ.sub_id]
  have ea := family_triangle (C.termSub_fst f) (T.family_id A)
  have hu := ((Pull.sub u π).unComp (C.termSub_fst f) (Pull.ident u)).castL
    (T.hom_sub (T.sub_ex (L := A) (σ := π) rfl) (B := W) rfl)
  have hf := (Pull.varAt f).castL (SmallHom.type_sub T.univ T.functions W B π)
  have k := T.sized_sub ea (e B) (hf.compose hu (Universe.decode (T.sub_ex ea))
    (Universe.decode (e W)) (Universe.decode (e B)))
  eq_of_heq ((T.functions.beta _ f).trans (k.castL (T.adjTy A B π).symm).tm)


abbrev ordDisplay (A : T.Family Γ) (B : T.univ.Code Γ) :=
  let π := @C.fst Γ (T.shom A (T.fixSize B))
  C.castTm (T.hom_sub (B := B) (T.sub_ex (L := A) (σ := π) rfl) rfl).symm
    (T.toOrd (C.castTm (T.adjTy A B π) C.snd))

theorem ord_pair {A : T.Family Γ} {B : T.univ.Code Γ}
    (σ : C.Sub Δ Γ) (y : C.Tm Δ (T.shom (T.univ.sub A (T.size.lift σ)) (T.fixSize (T.univ.sub B σ)))) :
    Pull (C.pair σ (C.castTm (T.adjTy A B σ).symm y)) (T.ordDisplay A B) (T.toOrd y) :=
  let π := @C.fst Γ (T.shom A (T.fixSize B))
  let x := C.castTm (T.adjTy A B σ).symm y
  have ea := family_triangle (ρ := π) (C.pair_fst σ x)
    (show T.univ.sub A (T.size.lift σ) = _ from rfl)
  have eb := T.sub_over (X := B) (τ := σ) rfl rfl x
  (T.ord_sub ea eb (((Pull.var σ x).castL (T.adjTy A B π)).ofCastR)).castL _

theorem ord_cover (A : T.Family Γ) (B : T.univ.Code Γ) :
    CwF.Covers (C.pair C.fst (T.ordDisplay A B)) :=
  let π := @C.fst Γ (T.hom (T.ex.code A) B)
  let a := T.univ.sub A (T.size.lift π)
  let e := T.hom_sub (B := B) (T.sub_ex (L := A) (σ := π) rfl) rfl
  let f := C.castTm e C.snd
  let y := T.toSized a f
  let s := C.pair C.fst (T.ordDisplay A B)
  let j := C.pair π (C.castTm (T.adjTy A B π).symm y)
  have k : C.comp C.fst (C.comp s j) = π := by rw [← C.assoc, C.pair_fst, C.pair_fst]
  T.cover_section j k ((T.ord_sized a f).back
    ((C.body_pull _ k).align ((Pull.var _ (T.ordDisplay A B)).comp (T.ord_pair π y)))
    ((Pull.ident _).castR e))

theorem forward_split (A : T.Family Γ) (B : T.univ.Code Γ)
    {u : C.Tm Γ (T.hom (T.ex.code A) W)} {v : C.Tm Γ (T.hom W (T.ex.code A))}
    (p : Joined T (T.functions.compose u v) (T.functions.identity _)) :
    T.SplitMono (T.forward A B u) :=
  let π := @C.fst Γ (T.hom W B)
  let ρ := @C.fst Γ (T.shom A (T.fixSize B))
  let a := T.univ.sub A (T.size.lift π)
  let e {Ω : C.Ctx} (σ : C.Sub Ω Γ) := T.sub_ex (L := A) (σ := σ) rfl
  let d {Ω : C.Ctx} (σ : C.Sub Ω Γ) := SmallHom.type_sub T.univ T.functions W B σ
  let f := C.castTm (d π) C.snd
  let eu := T.hom_sub (B := W) (e π) rfl
  let ev {Ω : C.Ctx} (σ : C.Sub Ω Γ) := T.hom_sub (A := W) rfl (e σ)
  let u' := C.castTm eu (C.tmSub u π)
  let v' := C.castTm (ev π) (C.tmSub v π)
  let y := T.toSized a (T.functions.compose f u')
  let x := C.castTm (T.adjTy A B π).symm y
  let g := C.castTm (T.hom_sub (B := B) (e ρ) rfl) (T.ordDisplay A B)
  let w := C.castTm (ev ρ) (C.tmSub v ρ)
  let b := C.castTm (d ρ).symm (T.functions.compose g w)
  have hu := (Pull.sub u π).castR eu
  have hv := (Pull.sub v π).castR (ev π)
  have hp := p.reindex (hu.compose hv (T.univ.el_sub _ _) (Universe.decode (e π))
      (T.univ.el_sub _ _)) (Pull.identity _ (T.univ.el_sub _ _))
  have hk := ((T.ord_sized a (T.functions.compose f u')).pre v').trans
    ((Joined.of_eq (T.functions.assoc f u' v')).trans ((hp.post f).trans
      (Joined.of_eq (T.functions.comp_id f))))
  have hw := ((Pull.sub v ρ).unComp (C.pair_fst π x) hv).castL (ev ρ)
  have hg := (T.ord_pair π y).castL (T.hom_sub (B := B) (e ρ) rfl)
  have he (Z : T.univ.Code Γ) := T.sub_over (X := Z) (τ := π) rfl rfl x
  have l := family_triangle (ρ := ρ) (C.pair_fst π x)
    (show T.univ.sub A (T.size.lift π) = _ from rfl)
  have hb := (hg.compose hw (Universe.decode (he W)) (Universe.decode (T.sub_ex l))
    (Universe.decode (he B))).castL (d ρ).symm
  have h := hk.back ((Pull.evalSub T.functions b x).align hb) ((Pull.ident _).castR (d π))
  ⟨T.functions.lam b, Joined.funext ((Joined.of_eq
    ((T.functions.comp_at _ _ π C.snd).trans
      (congrArg (T.functions.app (T.functions.sub (T.functions.lam b) π))
        (T.functions.generic_beta _)))).trans
    (h.trans (Joined.of_eq (T.functions.id_at π C.snd).symm)))⟩


theorem match_sized {f : C.Tm Γ (T.hom (T.ex.code A) B)}
    {y : C.Tm Γ (T.shom A (T.fixSize B))} (p : Joined T f (T.toOrd y)) :
    Joined T (T.toSized A f) y :=
  let i := T.functions.identity (T.univ.el (T.ex.code A))
  have k (g : C.Tm Γ (T.hom (T.ex.code A) B)) :=
    (T.forward_value A i g).trans (congrArg (T.toSized A) (T.functions.comp_id g))
  (Joined.of_eq (k f).symm).trans ((p.ap (T.forward A B i)).trans
    (Joined.of_eq ((k _).trans (T.sized_ord y))))

theorem shift_right {X : C.Ty Γ} (sm : T.Small X) {x y : C.Tm Γ X}
    (p : Joined T x y) (z : C.Tm Γ X) :
    T.Retract (T.identities.id X z x) (T.identities.id X z y) :=
  sm.elim fun A e ↦ by
    subst X
    exact
      let π := @C.fst Γ (T.univ.el A)
      let d := T.small.id (T.univ.sub A π) (C.castTm (T.univ.el_sub A π) (C.tmSub z π))
        (C.castTm (T.univ.el_sub A π) C.snd)
      have aux (w : C.Tm Γ (T.univ.el A)) : Pull (C.termSub w)
          (C.castTm (T.univ.type_sub π).symm d) (T.small.id A z w) :=
        have ew : T.univ.sub (T.univ.sub A π) (C.termSub w) = A := by
          rw [T.univ.sub_comp, C.termSub_fst, T.univ.sub_id]
        (T.id_code_pull ew (((Pull.sub z π).unComp
          (C.termSub_fst w) (Pull.ident z)).castL _) ((Pull.varAt w).castL _)).castL _
      (p.through (aux x) (aux y)).elim fun q ↦
        (T.small.el_id A z x) ▸ (T.small.el_id A z y) ▸
          (show T.Retract (T.univ.el (T.small.id A z x)) (T.univ.el (T.small.id A z y))
            from ⟨_, _, (T.decode_inverse q).1⟩)

theorem transpose_retract (A : T.Family Γ) (u : C.Tm Γ (T.hom (T.ex.code A) W))
    {v : C.Tm Γ (T.hom W (T.ex.code A))}
    (p : Joined T (T.functions.compose u v) (T.functions.identity _))
    (f g : C.Tm Γ (T.hom W B)) (x y : C.Tm Γ (T.shom A (T.fixSize B)))
    (l : Joined T (T.functions.compose f u) (T.toOrd x))
    (r : Joined T (T.functions.compose g u) (T.toOrd y)) :
    T.Retract (T.identities.id _ f g) (T.identities.id _ x y) :=
  have k (a : C.Tm Γ (T.hom W B)) (b : C.Tm Γ (T.shom A (T.fixSize B)))
      (h : Joined T (T.functions.compose a u) (T.toOrd b)) :=
    (Joined.of_eq (T.forward_value A u a)).trans (T.match_sized h)
  (T.path_retract _ (T.forward_split A B p) f g).trans
    ((T.shift_path ⟨_,rfl⟩ (k f x l) _).trans (T.shift_right ⟨_,rfl⟩ (k g y r) x))


end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
