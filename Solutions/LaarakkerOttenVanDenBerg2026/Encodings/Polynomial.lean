import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Coordinates

/-! The two internal functor laws for the mission's literal polynomial data. -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {T : CoreTheory C}

namespace Poly

variable {X Y : C.Ty Γ} {X' Y' : C.Ty Δ} {σ : C.Sub Δ Γ}

theorem lift_square (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y') :
    C.comp (C.lift C.fst Y) (C.liftAs _ _ _ (Pull.lifted ex ey)) =
    C.comp (C.liftAs σ _ _ ey) (C.lift C.fst Y') := by
  apply C.sub_ext
  · rw [← C.assoc, C.lift_fst, C.assoc, C.liftAs_fst, ← C.assoc, C.liftAs_fst,
      ← C.assoc, C.liftAs_fst, C.assoc, C.assoc, C.lift_fst]
  · exact (((Pull.liftVar (σ := @C.fst Γ X) (A := Y) rfl).comp
      (Pull.liftVar (Pull.lifted ex ey))).tm).trans
        (((Pull.liftVar ey).comp (Pull.liftVar (σ := @C.fst Δ X') (A := Y') rfl)).tm).symm

section Reindex

variable {A : T.univ.Code Γ} {A' : T.univ.Code Δ}
    {B : T.univ.Code (C.ext Γ (T.univ.el A))}
    {B' : T.univ.Code (C.ext Δ (T.univ.el A'))}
    {R S : T.univ.Code Γ} {R' S' : T.univ.Code Δ}
    (ea : T.univ.sub A σ = A')
    (eb : T.univ.sub B (T.univ.liftElAs σ A A' ea) = B')

include eb in
theorem branch_pull (e : C.tySub X σ = X') :
    C.tySub (branch T A B (@C.fst Γ X))
      (C.liftAs _ _ _ (Pull.lifted e (Universe.decode ea))) =
        branch T A' B' (@C.fst Δ X') :=
  let ty := (congrArg (C.tySub (T.univ.el B))
    (T.univ.liftElAs_eq_liftAs σ A A' ea).symm).trans (Universe.decode eb)
  (C.tySub_comp _ _ _).trans ((congrArg (C.tySub _) (lift_square e (Universe.decode ea))).trans
    ((C.tySub_comp _ _ _).symm.trans (congrArg (fun Z ↦ C.tySub Z (C.lift (@C.fst Δ X') (T.univ.el A'))) ty)))

include eb in
theorem slots_sub (er : T.univ.sub R σ = R') :
    T.univ.sub (slots T A B R) (T.univ.liftElAs σ A A' ea) = slots T A' B' R' :=
  (T.small.arrow_sub T.smallSubstitution _ _ _).trans
    (congrArg₂ T.small.arrow eb ((T.univ.sub_comp _ _ _).trans
      ((congrArg (T.univ.sub R) (T.univ.liftElAs_fst _ _ _ _)).trans
        ((T.univ.sub_comp _ _ _).symm.trans (congrArg (fun Z ↦ T.univ.sub Z C.fst) er)))))

include eb in
theorem obj_pull (er : T.univ.sub R σ = R') :
    C.tySub (obj T A B R) σ = obj T A' B' R' :=
  Universe.decode ((T.small.sigma_sub_as T.smallSubstitution _ _ _ _ ea).trans
    (congrArg (T.small.sigma A') (slots_sub ea eb er)))

include eb in
theorem input_pull (e : C.tySub X σ = X') {a : C.Tm _ (shape T A (@C.fst Γ X))}
    {a' : C.Tm _ (shape T A' (@C.fst Δ X'))} (ha : Pull (C.liftAs _ _ _ e) a a') :
    C.tySub (input T A B C.fst a) (C.liftAs _ _ _ e) = input T A' B' C.fst a' :=
  let τ := C.liftAs _ _ _ e
  let i := T.univ.liftElAs σ A A' ea
  have hh : Pull i C.snd C.snd :=
    (Pull.liftVar (Universe.decode ea)).changeSub (T.univ.liftElAs_eq_liftAs σ A A' ea).symm
  have sq : C.comp (C.pair C.fst a) τ = C.comp i (C.pair C.fst a') :=
    C.sub_ext (((C.assoc _ _ _).symm.trans ((congrArg (fun x ↦ C.comp x τ)
      (C.pair_fst _ _)).trans (C.liftAs_fst _ _ _ e))).trans
        ((C.assoc _ _ _).symm.trans ((congrArg (fun x ↦ C.comp x (C.pair C.fst a'))
          (T.univ.liftElAs_fst _ _ _ ea)).trans ((C.assoc _ _ _).trans
            (congrArg (C.comp σ) (C.pair_fst _ _))))).symm)
      (((Pull.var C.fst a).comp ha).tm.trans (hh.comp (Pull.var C.fst a')).tm.symm)
  (C.tySub_comp _ _ _).trans ((congrArg (C.tySub _) sq).trans
    ((C.tySub_comp _ _ _).symm.trans (congrArg (fun Z ↦ C.tySub Z (C.pair C.fst a'))
      (Universe.decode eb))))

include eb in
theorem components (er : T.univ.sub R σ = R') :
    let τ := C.liftAs _ _ _ (obj_pull ea eb er)
    Pull τ (root T A B R C.fst C.snd) (root T A' B' R' C.fst C.snd) ∧
    Pull τ (child T A B R C.fst C.snd) (child T A' B' R' C.fst C.snd) :=
  let e := obj_pull ea eb er
  let τ := C.liftAs _ _ _ e
  let hp := ((Pull.liftVar e).castL (decoding T A (slots T A B R) C.fst)).castR
    (decoding T A' (slots T A' B' R') C.fst)
  let hh := DependentSums.projections T.sumSubstitution hp
    (Pull.lifted e (Universe.decode ea)) (branch_pull ea (slots_sub ea eb er) e)
  let ei := input_pull ea eb e hh.1
  let eo := Pull.lifted e (Universe.decode er)
  have hv : Pull τ (T.sums.snd (decoded T A (slots T A B R) C.fst C.snd))
      (T.sums.snd (decoded T A' (slots T A' B' R') C.fst C.snd)) :=
    let ux := (DependentSums.second_ty _ _ _ _).trans
      (slot_type T A B R (C.pair_fst _ (root T A B R C.fst C.snd)))
    let uy := (DependentSums.second_ty _ _ _ _).trans
      (slot_type T A' B' R' (C.pair_fst _ (root T A' B' R' C.fst C.snd)))
    ⟨(congrArg (fun Z ↦ C.tySub Z τ) ux).trans ((T.functions.arr_sub _ _ τ).trans
      ((congrArg₂ T.functions.arr ei eo).trans uy.symm)), hh.2⟩
  ⟨hh.1, ((hv.castL _).castL _).castR _ |>.castR _⟩

theorem evaluated (f : SmallHom T.univ T.functions R S) :
    T.functions.app (T.functions.sub (action T A B R S f) C.fst) C.snd =
      point T A B S C.fst (root T A B R C.fst C.snd)
        (T.functions.compose (T.functions.sub f C.fst) (child T A B R C.fst C.snd)) :=
  (congrArg (T.functions.app (T.functions.sub (action T A B R S f) C.fst))
    (point_eta T A B R C.fst C.snd).symm).trans (action_at _ _ _ _ _ _ _ _ _)

include eb in
theorem action_pull (er : T.univ.sub R σ = R') (es : T.univ.sub S σ = S')
    {f : SmallHom T.univ T.functions R S} {f' : SmallHom T.univ T.functions R' S'}
    (hf : Pull σ f f') : Pull σ (action T A B R S f) (action T A' B' R' S' f') :=
  let e := obj_pull ea eb er
  let k := obj_pull ea eb es
  let z := components ea eb er
  let h := (hf.liftFn e).compose z.2 (input_pull ea eb e z.1)
    (Pull.lifted e (Universe.decode er)) (Pull.lifted e (Universe.decode es))
  let p := (h.castL (slot_type T A B S (C.pair_fst _ (root T A B R C.fst C.snd))).symm).castR
    (slot_type T A' B' S' (C.pair_fst _ (root T A' B' R' C.fst C.snd))).symm
  let out := packed_pull (Pull.lifted e (Universe.decode ea))
    (branch_pull ea (slots_sub ea eb es) e) z.1 p
  Pull.of_generic e k ((evaluated (A := A) (B := B) f).symm ▸
    (evaluated (A := A') (B := B') f').symm ▸ out)

end Reindex

variable (T : CoreTheory C) (A : T.univ.Code Γ) (B : T.univ.Code (C.ext Γ (T.univ.el A)))

abbrev data :=
  Polynomial.data T.small T.functions T.functionProducts T.smallSubstitution A B

theorem reindexed {δ : C.Sub Θ Γ} {τ : C.Sub Δ Θ} {ρ : C.Sub Δ Γ}
    (e : C.comp δ τ = ρ) :
    let ea := (T.univ.sub_comp A δ τ).trans (congrArg (T.univ.sub A) e)
    T.univ.sub (T.univ.sub B (T.univ.liftEl δ A))
      (T.univ.liftElAs τ _ _ ea) = T.univ.sub B (T.univ.liftEl ρ A) :=
  match ρ, e with
  | _, rfl => (T.univ.sub_comp _ _ _).trans (congrArg (T.univ.sub B)
      (T.univ.liftEl_comp_as A δ τ))

open GenericArrow in
theorem map_eq (σ : C.Sub Δ Γ) (R S : T.univ.Code Δ) (f : SmallHom T.univ T.functions R S) :
    (data T A B).map σ R S f = action T (T.univ.sub A σ)
      (T.univ.sub B (T.univ.liftEl σ A)) R S f :=
  let π := projection T.univ T.functions Γ
  let τ := specialize T.univ T.functions Γ σ R S f
  let e := projection_sub T.univ T.functions Γ σ R S f
  let ea := (T.univ.sub_comp A π τ).trans (congrArg (T.univ.sub A) e)
  let er := source_sub T.univ T.functions Γ σ R S f
  let es := target_sub T.univ T.functions Γ σ R S f
  have hf : Pull τ (term T.univ T.functions Γ) f :=
    ⟨T.hom_sub er es, (C.castTm_heq _ _).symm.trans (term_sub T.univ T.functions Γ σ R S f)⟩
  let h := action_pull ea (reindexed T A B e) er es hf
  eq_of_heq ((C.castTm_heq (Polynomial.genericMap_type_sub T.small T.functions
    T.smallSubstitution A B σ R S f) _).trans h.tm)

theorem map_id (σ : C.Sub Δ Γ) (R : T.univ.Code Δ) :
    (data T A B).map σ R R (T.functions.identity _) = T.functions.identity _ :=
  (map_eq T A B σ R R _).trans (action_id T _ _ _)

theorem map_comp (σ : C.Sub Δ Γ) (R S V : T.univ.Code Δ)
    (g : SmallHom T.univ T.functions S V) (f : SmallHom T.univ T.functions R S) :
    (data T A B).map σ R V (T.functions.compose g f) =
      T.functions.compose ((data T A B).map σ S V g) ((data T A B).map σ R S f) :=
  (map_eq T A B σ R V _).trans ((action_comp T _ _ R S V g f).trans
    (congrArg₂ T.functions.compose (map_eq T A B σ S V g).symm (map_eq T A B σ R S f).symm))

private def pathOfEq {Z : C.Ty Δ} {a b : C.Tm Δ Z} (h : a = b) :
    C.Tm Δ (T.identities.id Z a b) :=
  h ▸ T.identities.refl a

open GenericComposition in
/-- Both encoding theorems use exactly this action and the same law witnesses. -/
def polynomialFunctor : WildEndofunctor T.univ T.functions T.identities Γ where
  toInternalFunctorData := data T A B
  map_id := pathOfEq T (map_id T A B C.fst (T.univ.generic Γ))
  map_comp := pathOfEq T (map_comp T A B
    (projection T.univ T.functions Γ)
    (source T.univ T.functions Γ)
    (middle T.univ T.functions Γ)
    (target T.univ T.functions Γ)
    (GenericComposition.second T.univ T.functions Γ)
    (GenericComposition.first T.univ T.functions Γ))

theorem polynomialFunctor_data :
    (polynomialFunctor T A B).toInternalFunctorData =
      Polynomial.data T.small T.functions T.functionProducts T.smallSubstitution A B := rfl

/-- The outstanding commutation obligations refer to the prescribed maps. -/
def ExistsCommutation (T : CoreTheory C) : Prop :=
  ∀ (Γ : C.Ctx) (A : T.univ.Code Γ) (B : T.univ.Code (C.ext Γ (T.univ.el A))),
    Nonempty (T.WeaklyCommutesExists (polynomialFunctor T A B))

def AllCommutation (T : CoreTheory C) : Prop :=
  ∀ (Γ : C.Ctx) (A : T.univ.Code Γ) (B : T.univ.Code (C.ext Γ (T.univ.el A))),
    Nonempty (T.WeaklyCommutesAll (polynomialFunctor T A B))

theorem inductive_corollary (commutes : ExistsCommutation T)
    (encode : ∀ (Γ : C.Ctx) (D : WildEndofunctor T.univ T.functions T.identities Γ)
      (h : T.WeaklyCommutesExists D), T.InductiveEncoding D h) :
    T.PolynomialInductiveEncodings :=
  fun Γ A B ↦
    (commutes Γ A B).elim fun h ↦
      ⟨polynomialFunctor T A B, rfl, h, encode Γ _ h⟩

theorem coinductive_corollary (commutes : AllCommutation T)
    (encode : ∀ (Γ : C.Ctx) (D : WildEndofunctor T.univ T.functions T.identities Γ)
      (h : T.WeaklyCommutesAll D), T.CoinductiveEncoding D h) :
    T.PolynomialCoinductiveEncodings :=
  fun Γ A B ↦
    (commutes Γ A B).elim fun h ↦
      ⟨polynomialFunctor T A B, rfl, h, encode Γ _ h⟩


end Poly
end LaarakkerOttenVanDenBerg2026.V2.Theory
