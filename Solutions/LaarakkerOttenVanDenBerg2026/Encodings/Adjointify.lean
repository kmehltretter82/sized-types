import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Inverses

/-! Half-adjoint coherence from a two-sided inverse. For any path q in the image of
f, lift ap g q through ap (g ∘ f), then cancel ap g using the split path lemma.
This determines the left homotopy from the right one at the generic point. -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {T : CoreTheory C}

open InternalEquivalence ArrowLifting
namespace CoreTheory
variable (T : CoreTheory C) {X Y : C.Ty Γ} {σ : C.Sub Δ Γ}

def SplitEpi (f : Arr T X Y) : Prop :=
  ∃ g : Arr T Y X, Joined T (T.functions.compose f g) (T.functions.identity Y)

abbrev epiType (f : Arr T X Y) :=
  let G := T.functions.arr Y X
  let π := @C.fst Γ G
  let g := C.castTm (T.functions.arr_sub Y X π) C.snd
  T.sums.sigma G (T.identities.id _
    (T.functions.compose (T.functions.sub f π) g) (T.functions.identity (C.tySub Y π)))

theorem epi_at {X' Y' : C.Ty Δ} {f : Arr T X Y} {f' : Arr T X' Y'}
    (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y') (hf : Pull σ f f') :
    C.tySub (T.epiType f) σ = T.epiType f' :=
  let eg := arrTy T ey ex
  let hg := ((Pull.liftVar eg).castL (T.functions.arr_sub Y X _)).castR
    (T.functions.arr_sub Y' X' _)
  let ky := Pull.lifted eg ey
  let he := Pull.idTy T.identities
    ((hf.liftFn eg).compose hg ky (Pull.lifted eg ex) ky) (Pull.identity _ ky)
  (T.sums.sigma_sub_as _ _ _ _ eg).trans (congrArg (T.sums.sigma _) he)

theorem epi_iff (f : Arr T X Y) : Nonempty (C.Tm Γ (T.epiType f)) ↔ T.SplitEpi f :=
  let π := @C.fst Γ (T.functions.arr Y X)
  let l := C.castTm (T.functions.arr_sub Y X π) C.snd
  let E := T.identities.id _ (T.functions.compose (T.functions.sub f π) l)
    (T.functions.identity (C.tySub Y π))
  have e (g : Arr T Y X) : C.tySub E (C.termSub g) =
      T.identities.id _ (T.functions.compose f g) (T.functions.identity Y) :=
    Pull.idTy T.identities
      (((Pull.fn f π).unComp (C.termSub_fst g) (Pull.ident f)).compose
        ((Pull.varAt g).castL _) (C.tySub_fst_termSub Y g)
        (C.tySub_fst_termSub X g) (C.tySub_fst_termSub Y g))
      (Pull.identity _ (C.tySub_fst_termSub Y g))
  ⟨fun h ↦ h.elim fun z ↦ ⟨_, ⟨C.castTm (e (T.sums.fst z)) (T.sums.snd z)⟩⟩,
    fun h ↦ h.elim fun g k ↦ k.elim fun q ↦ ⟨T.sums.pair g (C.castTm (e g).symm q)⟩⟩

theorem epi_of_id {W : C.Ty Γ} (u : Arr T X W) (e : X = W)
    (p : Joined T (T.functions.app (T.functions.sub u C.fst) C.snd)
      (C.castTm (congrArg (fun V ↦ C.tySub V C.fst) e) C.snd)) : T.SplitEpi u :=
  match W, e, u, p with
  | _, rfl, v, h =>
    let k : Joined T v (T.functions.identity X) :=
      Joined.funext (h.trans (Joined.of_eq (T.functions.id_at C.fst C.snd).symm))
    ⟨T.functions.identity X, (Joined.of_eq (T.functions.comp_id v)).trans k⟩

theorem epi_id_image (x y : C.Tm Γ X) :
    T.SplitEpi (T.apArrow (T.functions.identity X) x y) :=
  let I := T.identities
  let P := I.id X x y
  let π := @C.fst Γ P
  let f := T.functions.identity X
  let a := C.tmSub x π
  let b := C.tmSub y π
  let q := C.castTm (I.id_sub x y π) C.snd
  let k := T.ap_id a b q
  let h := Pull.identity T.functions (σ := π) (X := X) rfl
  let et := Pull.idTy I (h.app (Pull.sub x π) rfl) (h.app (Pull.sub y π) rfl)
  let he := (Pull.fn _ π).align (T.apArrow_pull f x y h (Pull.sub x π) (Pull.sub y π) rfl)
  let hq := (Pull.ident (@C.snd Γ P)).castR (I.id_sub _ _ _)
  let hl := he.app hq ((C.tySub_id _).trans et)
  T.epi_of_id _ (T.path_id_ty x y) (k.back
    ((T.apArrow_app _ a b q) ▸ hl) ((hq.castL _).castR _))

theorem epi_homotopic_id (x y : C.Tm Γ X) {f : Arr T X X}
    (p : Joined T f (T.functions.identity X)) : T.SplitEpi (T.apArrow f x y) :=
  let π := @C.fst Γ (T.functions.arr X X)
  let g := C.castTm (T.functions.arr_sub X X π) C.snd
  let E := T.epiType (T.apArrow g (C.tmSub x π) (C.tmSub y π))
  have e (k : Arr T X X) : C.tySub E (C.termSub k) = T.epiType (T.apArrow k x y) :=
    let hu := (Pull.varAt k).castL (T.functions.arr_sub X X π)
    let hx := (Pull.sub x π).unComp (C.termSub_fst k) (Pull.ident x)
    let hy := (Pull.sub y π).unComp (C.termSub_fst k) (Pull.ident y)
    let et := C.tySub_fst_termSub X k
    T.epi_at (Pull.idTy T.identities hx hy) (Pull.idTy T.identities (hu.app hx et) (hu.app hy et))
      (T.apArrow_pull g _ _ hu hx hy et)
  p.symm.elim fun q ↦ ((T.epi_iff _).mpr (T.epi_id_image x y)).elim fun b ↦
    (T.epi_iff _).mp ⟨C.castTm (e f) (InternalPath.transport T.identities
      T.identityElimination E q (C.castTm (e _).symm b))⟩

theorem left_at {f : Arr T X Y} {g : Arr T Y X}
    (l : Joined T (T.functions.compose g f) (T.functions.identity X)) (x : C.Tm Γ X) :
    Joined T (T.functions.app g (T.functions.app f x)) x :=
  (Joined.of_eq (T.comp_value g f x).symm).trans
    ((l.applyTo x).trans (Joined.of_eq (T.id_value x)))

theorem cancel_split {f : Arr T X Y} (s : T.SplitMono f) {x y : C.Tm Γ X}
    (p : Joined T (T.functions.app f x) (T.functions.app f y)) : Joined T x y :=
  s.elim fun g l ↦ (T.left_at l x).symm.trans ((p.ap g).trans (T.left_at l y))

theorem lift_path {f : Arr T X Y} {g : Arr T Y X} (k : T.CancelsUpToPath f g)
    (x y : C.Tm Γ X) (q : C.Tm Γ (T.identities.id Y (T.functions.app f x) (T.functions.app f y))) :
    ∃ p : C.Tm Γ (T.identities.id X x y), Joined T (T.pathImage f x y p) q :=
  let v := T.pathImage g _ _ q
  let e := T.comp_path_ty f x y g
  let w := C.castTm e v
  (T.epi_homotopic_id x y k.1).elim fun s hs ↦
    let p := T.functions.app s w
    let u := T.pathImage f x y p
    let a := T.functions.app f x
    let b := T.functions.app f y
    let m := T.apArrow g a b
    let l := T.left_at hs w
    let r := (T.ap_comp f x y g p).symm.trans
      ((Joined.of_eq (T.apArrow_app (T.functions.compose g f) x y p).symm).trans l)
    have h : Joined T (T.pathImage g a b u) v := T.restore_path e r
    have j : Joined T (T.functions.app m u) (T.functions.app m q) :=
      (Joined.of_eq (T.apArrow_app g a b u)).trans
        (h.trans (Joined.of_eq (T.apArrow_app g a b q).symm))
    ⟨p, T.cancel_split (T.split_path g ⟨f, k.2⟩ a b) j⟩

theorem left_sub {f : Arr T X Y} {g : Arr T Y X}
    (l : Joined T (T.functions.compose g f) (T.functions.identity X))
    (σ : C.Sub Δ Γ) :
    Joined T (T.functions.compose (T.functions.sub g σ) (T.functions.sub f σ))
      (T.functions.identity _) :=
  l.reindex ((Pull.fn g σ).compose (Pull.fn f σ) rfl rfl rfl)
    (Pull.identity T.functions rfl)

/-- A filler in the path space of f gives the triangle, without equality reflection. -/
theorem adjointify {f : Arr T X Y} (h : T.Invertible f) :
    Nonempty (C.Tm Γ (isEquiv T.functions T.products T.identities T.sums
      T.identityElimination f)) :=
  h.elim fun g k ↦
    let π := @C.fst Γ X
    let u := T.functions.sub f π
    let v := T.functions.sub g π
    let a := T.functions.app u C.snd
    let b := T.functions.app v a
    let r := T.left_at (T.left_sub k.2 (@C.fst Γ Y)) C.snd
    r.elim fun e ↦
      let ε : C.Tm Γ (homotopyType T.functions T.products T.identities g f) :=
        T.products.lam e
      let q := homotopyAt T.functions T.products T.identities g f ε π a
      have m : T.CancelsUpToPath u v := ⟨T.left_sub k.1 π, T.left_sub k.2 π⟩
      (T.lift_path m b C.snd q).elim fun p l ↦
        let η : C.Tm Γ (homotopyType T.functions T.products T.identities f g) :=
          T.products.lam p
        let z := congrArg (T.pathImage u b C.snd) (T.products.beta p)
        ((Joined.of_eq z).trans l).elim fun c ↦
          have t : C.Tm Γ (coherenceType T.functions T.products T.identities
              T.identityElimination f g η ε) := T.products.lam c
          ⟨C.castTm (C.tySub_id _) (assembleAt T.products T.sums T.identitySubstitution
            (C.tySub_id X) (C.tySub_id Y) (Pull.ident f) g η ε t)⟩

open EncodingFixpoints
variable (D : WildEndofunctor T.univ T.functions T.identities Γ)

theorem mu_isEquiv (h : T.WeaklyCommutesExists D) :
    Nonempty (C.Tm Γ (isEquiv T.functions T.products T.identities T.sums
      T.identityElimination (muAlgebra T D h).structureMap)) :=
  T.adjointify (T.mu_invertible D h)

theorem nu_isEquiv (h : T.WeaklyCommutesAll D) :
    Nonempty (C.Tm Γ (isEquiv T.functions T.products T.identities T.sums
      T.identityElimination (nuCoalgebra T D h).structureMap)) :=
  T.adjointify (T.nu_invertible D h)


end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
