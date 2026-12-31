import Solutions.LaarakkerOttenVanDenBerg2026.ExistentialSubstitution

/-! # Checking the internal composition law by evaluating the two generic arrows -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}
    {X Y Z : C.Ty Γ} {X' Y' Z' : C.Ty Δ}

theorem Pull.align {a : C.Tm Γ X} {b : C.Tm Δ X'} {c : C.Tm Δ Y'}
    (h : Pull σ a b) (k : Pull σ a c) : Pull C.id b c :=
  (h.unComp (C.comp_id _) k)

theorem Joined.back {a b : C.Tm Γ X} {c d : C.Tm Γ Y}
    (h : Joined T c d) (ha : Pull C.id a c) (hb : Pull C.id b d) : Joined T a b := by
  have e := (C.tySub_id _).symm.trans ha.ty
  subst Y
  rw [ha.atId, hb.atId]
  exact h

namespace ArrowLifting

abbrev Arr (T : CoreTheory C) (X Y : C.Ty Γ) := C.Tm Γ (T.functions.arr X Y)

def Unary (T : CoreTheory C) (σ : C.Sub Δ Γ) (u : Arr T X Y)
    (F : C.Tm Δ X' → C.Tm Δ Y') : Prop :=
  ∀ v : Arr T X' Y', Pull σ u v → ∀ x, T.functions.app v x = F x

def Binary (T : CoreTheory C) (σ : C.Sub Δ Γ) (u : Arr T X (T.functions.arr Y Z))
    (F : C.Tm Δ X' → C.Tm Δ Y' → C.Tm Δ Z') : Prop :=
  ∀ v : Arr T X' (T.functions.arr Y' Z'), Pull σ u v →
    ∀ x y, T.functions.app (T.functions.app v x) y = F x y

theorem Unary.atId {u : Arr T X Y} {F : C.Tm Γ X → C.Tm Γ Y}
    (h : Unary T C.id u F) (x : C.Tm Γ X) : T.functions.app u x = F x :=
  h u (Pull.ident _) x

theorem arrTy (T : CoreTheory C) (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y') :
    C.tySub (T.functions.arr X Y) σ = T.functions.arr X' Y' :=
  (T.functions.arr_sub _ _ _).trans (congrArg₂ T.functions.arr ex ey)

theorem Unary.eval {u : Arr T X Y} {F : C.Tm Δ X' → C.Tm Δ Y'}
    (h : Unary T σ u F) (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y')
    {A B : C.Ty Δ} {v : Arr T A B} (hv : Pull σ u v)
    {x : C.Tm Δ A} {x' : C.Tm Δ X'} (hx : Pull C.id x x') (eb : C.tySub B C.id = Y') :
    Pull C.id (T.functions.app v x) (F x') := by
  have k := (Pull.sub u σ).castR (arrTy T ex ey)
  rw [← h _ k x']
  exact (hv.align k).app hx eb

theorem Binary.eval {u : Arr T X (T.functions.arr Y Z)}
    {F : C.Tm Δ X' → C.Tm Δ Y' → C.Tm Δ Z'}
    (h : Binary T σ u F) (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y')
    (ez : C.tySub Z σ = Z') {A B D : C.Ty Δ} {v : Arr T A (T.functions.arr B D)}
    (hv : Pull σ u v) {x : C.Tm Δ A} {x' : C.Tm Δ X'} (hx : Pull C.id x x')
    {y : C.Tm Δ B} {y' : C.Tm Δ Y'} (hy : Pull C.id y y')
    (ed : C.tySub D C.id = Z') : Pull C.id (T.functions.app (T.functions.app v x) y) (F x' y') := by
  have k := (Pull.sub u σ).castR (arrTy T ex (arrTy T ey ez))
  rw [← h _ k x' y']
  exact ((hv.align k).app hx (arrTy T hy.ty ed)).app hy ed

abbrev twice (X Y : C.Ty Γ) := C.comp (@C.fst Γ X) (@C.fst _ (C.tySub Y (@C.fst Γ X)))

def curry (T : CoreTheory C)
    (b : C.Tm _ (C.tySub (C.tySub Z (@C.fst Γ X)) (@C.fst _ (C.tySub Y (@C.fst Γ X))))) :
    Arr T X (T.functions.arr Y Z) :=
  T.functions.lam (C.castTm (T.functions.arr_sub Y Z C.fst).symm (T.functions.lam b))

abbrev fstTy (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y') (x : C.Tm Δ X') :
    C.tySub (C.tySub Y (@C.fst Γ X)) (extend σ ex x) = Y' :=
  (C.tySub_fst_pair _ _ _ _).trans ey

abbrev both (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y') (x : C.Tm Δ X') (y : C.Tm Δ Y') :=
  extend (extend σ ex x) (fstTy ex ey x) y

theorem curry_eval (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y') (ez : C.tySub Z σ = Z')
    {b : C.Tm _ (C.tySub (C.tySub Z (@C.fst Γ X)) (@C.fst _ (C.tySub Y (@C.fst Γ X))))}
    {v : Arr T X' (T.functions.arr Y' Z')} (h : Pull σ (curry T b) v)
    (x : C.Tm Δ X') (y : C.Tm Δ Y') :
    Pull (both ex ey x y) b (T.functions.app (T.functions.app v x) y) :=
  (h.beta ex (arrTy T ey ez) x).ofCastL.beta (fstTy ex ey x) (fstTy ex ez x) y

variable {A B D R S W : C.Ty Γ} {a : Arr T A R} {b : Arr T B S} {c : Arr T D W}
    {l : Arr T B (T.functions.arr A D)} {r : Arr T S (T.functions.arr R W)}

def Preserved (T : CoreTheory C) (σ : C.Sub Δ Γ)
    (a : Arr T A R) (b : Arr T B S) (c : Arr T D W)
    (l : Arr T B (T.functions.arr A D)) (r : Arr T S (T.functions.arr R W)) : Prop :=
  ∃ (A' B' D' R' S' W' : C.Ty Δ)
    (u : C.Tm Δ A' → C.Tm Δ R') (v : C.Tm Δ B' → C.Tm Δ S')
    (w : C.Tm Δ D' → C.Tm Δ W') (L : C.Tm Δ B' → C.Tm Δ A' → C.Tm Δ D')
    (M : C.Tm Δ S' → C.Tm Δ R' → C.Tm Δ W'),
    C.tySub A σ = A' ∧ C.tySub B σ = B' ∧ C.tySub D σ = D' ∧
    C.tySub R σ = R' ∧ C.tySub S σ = S' ∧ C.tySub W σ = W' ∧
    Unary T σ a u ∧ Unary T σ b v ∧ Unary T σ c w ∧ Binary T σ l L ∧ Binary T σ r M ∧
    ∀ g f, Joined T (w (L g f)) (M (v g) (u f))

theorem twiceTy {X : C.Ty Γ} {X' : C.Ty (C.ext (C.ext Γ B) (C.tySub A C.fst))}
    (e : C.tySub X (twice B A) = X') :
    C.tySub (C.tySub X (@C.fst Γ B)) (@C.fst _ (C.tySub A (@C.fst Γ B))) = X' :=
  (C.tySub_comp _ _ _).trans e

theorem sub_binary (u : Arr T X (T.functions.arr Y Z)) (σ : C.Sub Δ Γ) :
    Pull σ u (subBinary T u σ) := (Pull.fn _ _).castR _

theorem compose_law (h : Preserved T (twice B A) a b c l r) :
    Nonempty (C.Tm Γ (compositionType T A B D R S W a b c l r)) := by
  obtain ⟨A', B', D', R', S', W', u, v, w, L, M, ea, eb, ed, er, es, ew,
    ha, hb, hc, hl, hr, law⟩ := h
  let p := @C.fst Γ B
  let q := @C.fst _ (C.tySub A p)
  let g := C.tmSub (@C.snd Γ B) q
  let f := @C.snd _ (C.tySub A p)
  have eg := (Pull.ident g).castR (twiceTy eb)
  have ef := (Pull.ident f).castR (twiceTy ea)
  have ad := hl.eval eb ea ed ((sub_binary l p).comp (sub_binary _ q)) eg ef
    ((C.tySub_id _).trans (twiceTy ed))
  have bg := hb.eval eb es ((Pull.fn b p).comp (Pull.fn _ q)) eg ((C.tySub_id _).trans (twiceTy es))
  have af := ha.eval ea er ((Pull.fn a p).comp (Pull.fn _ q)) ef ((C.tySub_id _).trans (twiceTy er))
  have lhs := hc.eval ed ew ((Pull.fn c p).comp (Pull.fn _ q)) ad ((C.tySub_id _).trans (twiceTy ew))
  have rhs := hr.eval es er ew ((sub_binary r p).comp (sub_binary _ q)) bg af
    ((C.tySub_id _).trans (twiceTy ew))
  obtain ⟨k⟩ := (law _ _).back lhs rhs
  exact ⟨T.products.lam (T.products.lam k)⟩

end ArrowLifting
end LaarakkerOttenVanDenBerg2026.V2.Theory
