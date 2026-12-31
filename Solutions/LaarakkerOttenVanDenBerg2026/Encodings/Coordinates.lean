import Solutions.LaarakkerOttenVanDenBerg2026.ArrowPaths
import Solutions.LaarakkerOttenVanDenBerg2026.SigmaPath

/-! Dependent pairs over arbitrary context substitutions. -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {T : CoreTheory C}

namespace Pull

theorem sigmaIntro {S : DependentSums C} (ss : DependentSumSubstitution S)
    {σ : C.Sub Δ Γ} {A : C.Ty Γ} {A' : C.Ty Δ}
    {B : C.Ty (C.ext Γ A)} {B' : C.Ty (C.ext Δ A')}
    {a : C.Tm Γ A} {a' : C.Tm Δ A'}
    {b : C.Tm Γ (C.tySub B (C.termSub a))} {b' : C.Tm Δ (C.tySub B' (C.termSub a'))}
    (ea : C.tySub A σ = A') (eb : C.tySub B (C.liftAs σ _ _ ea) = B')
    (ha : Pull σ a a') (hb : HEq (C.tmSub b σ) b') :
    Pull σ (S.pair a b) (S.pair a' b') := by
  subst A' B'
  cases eq_of_heq ha.tm
  exact ⟨S.sigma_sub A B σ, ss.pair_sub a b σ b' hb⟩

end Pull

namespace Poly
variable (T : CoreTheory C) (A : T.univ.Code Γ) (B : T.univ.Code (C.ext Γ (T.univ.el A)))
    (σ : C.Sub Δ Γ)

abbrev carrier := T.univ.el (T.small.sigma A B)
abbrev shape := C.tySub (T.univ.el A) σ
abbrev branch := C.tySub (T.univ.el B) (C.lift σ (T.univ.el A))

theorem decoding :
    C.tySub (carrier T A B) σ = T.sums.sigma (shape T A σ) (branch T A B σ) :=
  (congrArg (fun X ↦ C.tySub X σ) (T.small.el_sigma A B)).trans (T.sums.sigma_sub _ _ σ)

abbrev packed (a : C.Tm Δ (shape T A σ))
    (b : C.Tm Δ (C.tySub (T.univ.el B) (C.pair σ a))) :=
  T.small.sigmaPairAt A B σ a b

def decoded (p : C.Tm Δ (C.tySub (carrier T A B) σ)) := C.castTm (decoding T A B σ) p

abbrev label (p : C.Tm Δ (C.tySub (carrier T A B) σ)) := T.sums.fst (decoded T A B σ p)

def value (p : C.Tm Δ (C.tySub (carrier T A B) σ)) :=
  C.castTm (DependentSums.second_ty _ (T.univ.el B) σ _) (T.sums.snd (decoded T A B σ p))

theorem packed_eta (p : C.Tm Δ (C.tySub (carrier T A B) σ)) :
    packed T A B σ (label T A B σ p) (value T A B σ p) = p :=
  let q := decoded T A B σ p
  let h := DependentSums.second_ty (T.univ.el A) (T.univ.el B) σ (T.sums.fst q)
  have he : C.castTm h.symm (value T A B σ p) = T.sums.snd q :=
    eq_of_heq ((C.castTm_heq h.symm _).trans (C.castTm_heq h _))
  eq_of_heq ((C.castTm_heq _ _).trans ((C.castTm_heq _ _).trans
    ((heq_of_eq ((congrArg (T.sums.pair (T.sums.fst q)) he).trans (T.sums.eta q))).trans
      (C.castTm_heq (decoding T A B σ) p))))

theorem split_packed (a : C.Tm Δ (shape T A σ))
    (b : C.Tm Δ (C.tySub (T.univ.el B) (C.pair σ a))) :
    C.comp (T.small.sigmaSplit A B) (C.pair σ (packed T A B σ a b)) =
      C.pair (C.pair σ a) b :=
  let q := C.pair σ (packed T A B σ a b)
  let d := C.castExt (T.small.el_sigma A B)
  let c := C.castTm (DependentSums.second_ty _ (T.univ.el B) σ a).symm b
  let p := T.sums.pair a c
  have e : C.comp C.fst (C.comp d q) = σ :=
    (C.assoc _ _ _).symm.trans ((congrArg (fun τ ↦ C.comp τ q)
      (C.castExt_fst _)).trans (C.pair_fst _ _))
  have hd : Pull d C.snd C.snd :=
    ⟨(C.tySub_comp _ _ _).trans ((congrArg (C.tySub _) (C.castExt_fst _)).trans
      (congrArg (fun X ↦ C.tySub X C.fst) (T.small.el_sigma A B).symm)), C.castExt_snd _⟩
  have hp : Pull (C.comp d q) C.snd p := (hd.comp (Pull.var _ _)).ofCastR.ofCastR
  (C.assoc _ d q).trans ((T.sums.split_at _ _ T.sumSubstitution e p hp).trans
    (C.pair_unique _ _ _ ((C.pair_fst _ _).trans (congrArg (C.pair σ) (T.sums.fst_pair a c)))
      ((T.sums.unpack_snd _ _ σ p).tm.trans
        ((T.sums.snd_pair a c).trans (C.castTm_heq _ _)))))

variable {T A B σ} {A' : T.univ.Code Θ} {B' : T.univ.Code (C.ext Θ (T.univ.el A'))}
    {ρ : C.Sub Λ Θ} {τ : C.Sub Λ Δ}

theorem packed_pull {a : C.Tm Δ (shape T A σ)} {a' : C.Tm Λ (shape T A' ρ)}
    {b : C.Tm Δ (C.tySub (T.univ.el B) (C.pair σ a))}
    {b' : C.Tm Λ (C.tySub (T.univ.el B') (C.pair ρ a'))}
    (ea : C.tySub (shape T A σ) τ = shape T A' ρ)
    (eb : C.tySub (branch T A B σ) (C.liftAs τ _ _ ea) = branch T A' B' ρ)
    (ha : Pull τ a a') (hb : Pull τ b b') :
    Pull τ (packed T A B σ a b) (packed T A' B' ρ a' b') :=
  let hc := (hb.castL (DependentSums.second_ty _ (T.univ.el B) σ a).symm).castR
    (DependentSums.second_ty _ (T.univ.el B') ρ a').symm
  let h := Pull.sigmaIntro T.sumSubstitution ea eb ha hc.tm
  ((h.castL (T.sums.sigma_sub _ _ σ).symm).castR (T.sums.sigma_sub _ _ ρ).symm).castL
    (congrArg (fun X ↦ C.tySub X σ) (T.small.el_sigma A B).symm) |>.castR
    (congrArg (fun X ↦ C.tySub X ρ) (T.small.el_sigma A' B').symm)

variable (T A B) (X : T.univ.Code Γ)
abbrev slots := T.small.arrow B (T.univ.sub X C.fst)
abbrev obj := carrier T A (slots T A B X)
abbrev input (σ : C.Sub Δ Γ) (a : C.Tm Δ (shape T A σ)) :=
  C.tySub (T.univ.el B) (C.pair σ a)
abbrev output (σ : C.Sub Δ Γ) := C.tySub (T.univ.el X) σ

theorem slot_type {i : C.Sub Δ (C.ext Γ (T.univ.el A))}
    (e : C.comp C.fst i = σ) :
    C.tySub (T.univ.el (slots T A B X)) i =
      T.functions.arr (C.tySub (T.univ.el B) i) (output T X σ) :=
  (congrArg (fun Z ↦ C.tySub Z i) (T.small.el_arrow T.functionProducts B
    (T.univ.sub X C.fst))).trans ((T.functions.arr_sub _ _ i).trans
      (congrArg (T.functions.arr _) ((congrArg (fun Z ↦ C.tySub Z i)
        (T.univ.el_sub X C.fst).symm).trans
          ((C.tySub_comp _ _ _).trans (congrArg (C.tySub _) e)))))

abbrev point (σ : C.Sub Δ Γ) (a : C.Tm Δ (shape T A σ))
    (h : C.Tm Δ (T.functions.arr (input T A B σ a) (output T X σ))) :=
  packed T A (slots T A B X) σ a (C.castTm (slot_type T A B X (C.pair_fst _ _)).symm h)

abbrev root (σ : C.Sub Δ Γ) (p : C.Tm Δ (C.tySub (obj T A B X) σ)) :=
  label T A (slots T A B X) σ p

def child (σ : C.Sub Δ Γ) (p : C.Tm Δ (C.tySub (obj T A B X) σ)) :=
  C.castTm (slot_type T A B X (C.pair_fst _ _)) (value T A (slots T A B X) σ p)

theorem point_eta (σ : C.Sub Δ Γ) (p : C.Tm Δ (C.tySub (obj T A B X) σ)) :
    point T A B X σ (root T A B X σ p) (child T A B X σ p) = p :=
  (congrArg (packed T A (slots T A B X) σ (root T A B X σ p))
    (eq_of_heq ((C.castTm_heq _ _).trans (C.castTm_heq _ _)))).trans
      (packed_eta T A _ σ p)

abbrev base := C.comp (@C.fst Γ (T.univ.el A))
  (@C.fst _ (T.univ.el (slots T A B X)))

abbrev first := C.castTm (C.tySub_comp (T.univ.el A) C.fst
  (@C.fst _ (T.univ.el (slots T A B X)))) (C.tmSub C.snd C.fst)

theorem first_pair : C.pair (base T A B X) (first T A B X) = C.fst :=
  (C.pair_unique _ _ _ rfl (C.castTm_heq _ _).symm).symm

abbrev second := C.castTm (slot_type T A B X (σ := base T A B X)
  (i := C.fst) rfl) C.snd

abbrev action (Y : T.univ.Code Γ) (f : SmallHom T.univ T.functions X Y) :=
  Polynomial.action T.small T.functions T.functionProducts A B X Y f

variable (Y : T.univ.Code Γ) (σ : C.Sub Δ Γ)
    (a : C.Tm Δ (shape T A σ))
    (h : C.Tm Δ (T.functions.arr (input T A B σ a) (output T X σ)))

abbrev env := C.pair (C.pair σ a)
  (C.castTm (slot_type T A B X (C.pair_fst _ _)).symm h)

theorem env_base : C.comp (base T A B X) (env T A B X σ a h) = σ := by
  rw [base, C.assoc, env, C.pair_fst, C.pair_fst]

theorem action_at (f : SmallHom T.univ T.functions X Y) :
    T.functions.app (T.functions.sub (action T A B X Y f) σ) (point T A B X σ a h) =
      point T A B Y σ a (T.functions.compose (T.functions.sub f σ) h) :=
  let β := base T A B X
  let δ := env T A B X σ a h
  let e := env_base T A B X σ a h
  let ea := (C.tySub_comp (T.univ.el A) β δ).trans (congrArg (C.tySub _) e)
  have eb : C.tySub (branch T A (slots T A B Y) β) (C.liftAs δ _ _ ea) =
      branch T A (slots T A B Y) σ :=
    (C.tySub_comp _ _ _).trans (congrArg (C.tySub _) (C.lift_triangle _ e))
  have ha : Pull δ (first T A B X) a := (Pull.var σ a).over.castL _
  have hh : Pull δ (second T A B X) h := (Pull.var _ _).ofCastR.castL _
  have hf : Pull δ (T.functions.sub f β) (T.functions.sub f σ) :=
    (Pull.fn f β).unComp e (Pull.fn f σ)
  let ei := (C.tySub_comp (T.univ.el B) C.fst δ).trans (congrArg (C.tySub _) (C.pair_fst _ _))
  let ex := (C.tySub_comp (T.univ.el X) β δ).trans (congrArg (C.tySub _) e)
  let ey := (C.tySub_comp (T.univ.el Y) β δ).trans (congrArg (C.tySub _) e)
  let k := (hf.compose hh ei ex ey).castL (slot_type T A B Y (σ := β) (i := C.fst) rfl).symm
  let b := (k.castL (congrArg (C.tySub _) (first_pair T A B X).symm)).castR
    (slot_type T A B Y (C.pair_fst σ a)).symm
  let out := packed_pull ea eb ha b
  let s := split_packed T A (slots T A B X) σ a (C.castTm (slot_type T A B X
    (C.pair_fst σ a)).symm h)
  let u := (Pull.sub _ (T.small.sigmaSplit A (slots T A B X))).unComp s out
  (Pull.evalSub T.functions _ _).ofCastL.unique u

theorem action_id :
    action T A B X X (T.functions.identity _) = T.functions.identity _ := by
  apply FunctionTypes.ext
  erw [T.functions.id_at, ← point_eta T A B X C.fst C.snd, action_at,
    (Pull.fn (T.functions.identity (T.univ.el X)) C.fst).unique (Pull.identity _ rfl),
    T.functions.id_comp]
  rfl

theorem action_comp (Z : T.univ.Code Γ)
    (g : SmallHom T.univ T.functions Y Z) (f : SmallHom T.univ T.functions X Y) :
    action T A B X Z (T.functions.compose g f) =
      T.functions.compose (action T A B Y Z g) (action T A B X Y f) := by
  apply FunctionTypes.ext
  erw [T.functions.comp_at, ← point_eta T A B X C.fst C.snd, action_at, action_at, action_at,
    (Pull.fn (T.functions.compose g f) C.fst).unique
      ((Pull.fn g _).compose (Pull.fn f _) rfl rfl rfl), T.functions.assoc]

end Poly
end LaarakkerOttenVanDenBerg2026.V2.Theory
