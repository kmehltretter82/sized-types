import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Polynomial
import Solutions.LaarakkerOttenVanDenBerg2026.InductiveInfrastructure

/-! Inverses up to internal paths for the structure maps in Theorems 11 and 23. -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {T : CoreTheory C}

open InternalEquivalence ArrowLifting QuantifierAdjunction

namespace CoreTheory

variable (T : CoreTheory C) {X Y Z : C.Ty Γ}

/-- Cancellation through composition uses the inner path under pre- and postcomposition. -/
theorem compose_cancel {f : Arr T X Y} {g : Arr T Y Z} {r : Arr T Y X} {s : Arr T Z Y}
    (l : Joined T (T.functions.compose r f) (T.functions.identity X))
    (k : Joined T (T.functions.compose s g) (T.functions.identity Y)) :
    Joined T (T.functions.compose (T.functions.compose r s) (T.functions.compose g f))
      (T.functions.identity X) :=
  let step := ((k.pre f).post r)
  let a := (T.functions.assoc r s (T.functions.compose g f)).trans
    (congrArg (T.functions.compose r) (T.functions.assoc s g f).symm)
  let b := congrArg (T.functions.compose r) (T.functions.id_comp f)
  (Joined.of_eq a).trans (step.trans ((Joined.of_eq b).trans l))

theorem compose_invertible {f : Arr T X Y} {g : Arr T Y Z}
    (hf : T.Invertible f) (hg : T.Invertible g) :
    T.Invertible (T.functions.compose g f) :=
  hf.elim fun r hr ↦ hg.elim fun s hs ↦
    ⟨T.functions.compose r s, T.compose_cancel hr.1 hs.1, T.compose_cancel hs.2 hr.2⟩

theorem selected_inverse {σ : C.Sub Δ Γ} {U V : C.Ty Δ}
    {f : Arr T X Y} (p : C.Tm Γ (isEquiv T.functions T.products T.identities
      T.sums T.identityElimination f)) (ex : C.tySub X σ = U) (ey : C.tySub Y σ = V)
    {g : Arr T V U} (hg : Pull σ (T.sums.fst p) g) : T.Invertible g :=
  let forward := (Pull.sub f σ).castR (arrTy T ex ey)
  let k := T.inverse_sub p ex ey forward hg
  ⟨_, k.2, k.1⟩


variable (D : WildEndofunctor T.univ T.functions T.identities Γ)
    (A : T.Family Γ)

theorem spec_fst :
    C.comp (C.comp (@C.fst Γ (T.fam (Δ := Γ))) C.id) (T.spec A) = C.id :=
  (congrArg (fun x ↦ C.comp x (T.spec A)) (C.comp_id _)).trans
    (SizedFamily.extend_fst T.size T.products C.id A)

theorem spec_size :
    C.comp (C.comp (@C.fst Γ (T.fam (Δ := Γ))) C.fst)
      (T.size.lift (T.spec A)) = C.fst :=
  (C.assoc _ _ _).trans ((congrArg (C.comp _) (T.size.lift_fst (T.spec A))).trans
    ((C.assoc _ _ _).symm.trans ((congrArg (fun x ↦ C.comp x C.fst)
      (SizedFamily.extend_fst T.size T.products C.id A)).trans (C.id_comp _))))

theorem ex_inverse (h : T.WeaklyCommutesExists D) :
    T.Invertible (existsInverse T D.toInternalFunctorData h A) :=
  let e := SizedFamily.generic_sub_extend T.size T.products C.id A
  let src := T.sub_ex (T.obj_at D (T.spec_size A) (T.subDia e))
  let dst := T.obj_at D (T.spec_fst A) (T.sub_ex e)
  T.selected_inverse (T.products.unlam h) (Universe.decode src) (Universe.decode dst)
    ((Pull.sub _ (T.spec A)).castR (T.hom_sub dst src))

theorem all_sub {σ : C.Sub Δ Γ} {A : T.Family Γ} {B : T.Family Δ}
    (e : T.univ.sub A (T.size.lift σ) = B) :
    T.univ.sub (T.all.code A) σ = T.all.code B :=
  (T.allSubstitution.code_sub A σ).trans (congrArg T.all.code e)

theorem all_inverse (h : T.WeaklyCommutesAll D) :
    T.Invertible (allInverse T D.toInternalFunctorData h A) :=
  let e := SizedFamily.generic_sub_extend T.size T.products C.id A
  let boxeq := (T.size.box_sub T.small T.all T.sizeSubstitution T.smallSubstitution
    T.allSubstitution (T.gen (Δ := Γ)) (T.spec A)).trans (congrArg (T.size.box T.small T.all) e)
  let src := T.obj_at D (T.spec_fst A) (T.all_sub e)
  let dst := T.all_sub (T.obj_at D (T.spec_size A) boxeq)
  T.selected_inverse (T.products.unlam h) (Universe.decode src) (Universe.decode dst)
    ((Pull.sub _ (T.spec A)).castR (T.hom_sub dst src))

theorem ex_preserves_path {A B : T.Family Γ} {f g : C.Tm _ (T.hom A B)}
    (p : Joined T f g) : Joined T (T.ex.map T.functions A B f) (T.ex.map T.functions A B g) :=
  let e (x : C.Tm _ (T.hom A B)) : T.atSize (T.absorb x) = x :=
    Sized.eval_ofAt _ _ _ _ T.functionProducts x
  have q : Joined T (T.atSize (T.absorb f)) (T.atSize (T.absorb g)) :=
    (Joined.of_eq (e f)).trans (p.trans (Joined.of_eq (e g).symm))
  let r := (T.shom_path q).quantify
  let k := T.ex.map T.functions A B
  (Joined.of_eq (congrArg k (e f).symm)).trans (r.trans (Joined.of_eq (congrArg k (e g))))

theorem ex_cancel {A B : T.Family Γ} {f : C.Tm _ (T.hom A B)} {g : C.Tm _ (T.hom B A)}
    (p : Joined T (T.functions.compose g f) (T.functions.identity _)) :
    Joined T (T.functions.compose (T.ex.map T.functions B A g) (T.ex.map T.functions A B f))
      (T.functions.identity _) :=
  (T.exists_comp A B A g f).symm.trans
    ((T.ex_preserves_path (A := A) (B := A) p).trans (T.exists_identity A))

open EncodingFixpoints in
theorem mu_invertible (h : T.WeaklyCommutesExists D) :
    T.Invertible (muAlgebra T D h).structureMap :=
  let p := sizedMu_path T D
  let m := (T.muSized D).carrier
  let n := D.obj C.fst (T.dia m)
  let k := T.decode_inverse p
  let r := T.reverseArrow p
  let f := T.decodeArrow p
  have inv : T.Invertible (T.ex.map T.functions n m r) :=
    ⟨T.ex.map T.functions m n f, T.ex_cancel (A := n) (B := m) k.2,
      T.ex_cancel (A := m) (B := n) k.1⟩
  T.compose_invertible (T.ex_inverse D m h) inv

section Universal
variable {A B E : T.Family Γ}

abbrev allMap (f : C.Tm _ (T.hom A B)) :=
  T.all.map T.functions T.allSubstitution A B f

abbrev look (A : T.Family Γ) (σ : C.Sub Δ Γ)
    (x : C.Tm Δ (C.tySub (T.univ.el (T.all.code A)) σ)) :=
  T.all.unlam (C.castTm (T.allTy_sub A σ) x)

theorem all_at (f : C.Tm _ (T.hom A B)) (σ : C.Sub Δ Γ)
    (x : C.Tm Δ (C.tySub (T.univ.el (T.all.code A)) σ)) :
    T.look B σ (T.functions.app (T.functions.sub (T.allMap f) σ) x) =
      T.functions.app (SmallHom.sub T.univ T.functions f (T.size.lift σ)) (T.look A σ x) :=
  let π := @C.fst Γ (T.univ.el (T.all.code A))
  let δ := C.pair σ x
  let ea := family_triangle (T := T) (A := A) (C.pair_fst σ x) rfl
  let eb := family_triangle (T := T) (A := B) (C.pair_fst σ x) rfl
  let i := T.look A π C.snd
  let v := T.functions.app (SmallHom.sub T.univ T.functions f (T.size.lift π)) i
  let u := T.functions.app (T.functions.sub (T.allMap f) σ) x
  let hv := Pull.evalSub T.functions (C.castTm (T.allTy_sub B π).symm (T.all.lam v)) x
  let hi := T.all_natural ea _ _ (((Pull.var σ x).castL (T.allTy_sub A π)).castR
    (T.allTy_sub A σ))
  let ho := T.all_natural eb _ _ (hv.ofCastL.castR (T.allTy_sub B σ))
  let k := (T.size.lift_comp π δ).trans (congrArg (fun s ↦ T.size.lift s) (C.pair_fst σ x))
  let hf := (Pull.small f (T.size.lift π)).unComp k (Pull.small f (T.size.lift σ))
  have hl : Pull (T.size.lift δ) (T.all.unlam (T.all.lam v)) (T.look B σ u) := ho
  have hr : Pull (T.size.lift δ) v
      (T.functions.app (SmallHom.sub T.univ T.functions f (T.size.lift σ)) (T.look A σ x)) :=
    hf.app hi (Universe.decode eb)
  hl.unique (show Pull (T.size.lift δ) (T.all.unlam (T.all.lam v)) _ from
    (T.all.beta v).symm ▸ hr)

theorem all_cancel {f : C.Tm _ (T.hom A B)} {g : C.Tm _ (T.hom B A)}
    (p : Joined T (T.functions.compose g f) (T.functions.identity _)) :
    Joined T (T.functions.compose (T.allMap g) (T.allMap f)) (T.functions.identity _) :=
  let σ := @C.fst Γ (T.univ.el (T.all.code A))
  let τ := T.size.lift σ
  let a := T.look A σ C.snd
  let v := T.functions.app (T.functions.sub (T.allMap f) σ) C.snd
  let f' := SmallHom.sub T.univ T.functions f τ
  let g' := SmallHom.sub T.univ T.functions g τ
  let ex := T.univ.el_sub A τ
  let ey := T.univ.el_sub B τ
  let q := p.reindex ((Pull.small g τ).compose (Pull.small f τ) ex ey ex)
    (Pull.identity _ ex)
  let r := q.applyTo a
  let eg := T.comp_value g' f' a
  let eid := T.id_value a
  let k := (T.all_at g σ v).trans (congrArg (T.functions.app g') (T.all_at f σ C.snd))
  have j : Joined T (T.look A σ (T.functions.app (T.functions.sub (T.allMap g) σ) v)) a :=
    (Joined.of_eq k).trans ((Joined.of_eq eg.symm).trans
      (r.trans (Joined.of_eq eid)))
  have m : Joined T (T.functions.app (T.functions.sub (T.allMap g) σ) v) C.snd :=
    T.restore_path (T.allTy_sub A σ) (Joined.all j)
  Joined.funext ((Joined.of_eq (T.functions.comp_at _ _ σ C.snd)).trans
    (m.trans (Joined.of_eq (T.functions.id_at σ C.snd).symm)))

end Universal

open EncodingFixpoints in
theorem nu_invertible (h : T.WeaklyCommutesAll D) :
    T.Invertible (nuCoalgebra T D h).structureMap :=
  let p := sizedNu_path T D
  let m := sizedNu T.size T.products T.functions T.small T.all T.recursion D
  let n := D.obj C.fst (T.size.box T.small T.all m)
  let k := T.decode_inverse p
  let r := T.reverseArrow p
  let f := T.decodeArrow p
  have inv : T.Invertible (T.allMap (A := m) (B := n) f) :=
    ⟨T.allMap (A := n) (B := m) r, T.all_cancel (A := m) (B := n) k.1,
      T.all_cancel (A := n) (B := m) k.2⟩
  T.compose_invertible inv (T.all_inverse D m h)


end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
