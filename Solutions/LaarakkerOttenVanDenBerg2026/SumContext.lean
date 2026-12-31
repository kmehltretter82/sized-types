import Solutions.LaarakkerOttenVanDenBerg2026.SmallElimination

/-! # A dependent sum variable is equivalent to its two variables

We derive the context isomorphism using the projection substitution
rules and sigma eta. This keeps the small elimination argument independent
of a choice of generic pair.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx}

namespace CwF
variable (C : CwF.{u,v,w,t}) {Γ Δ Θ : C.Ctx}

theorem lift_triangle (A : C.Ty Γ) {σ : C.Sub Δ Γ} {τ : C.Sub Θ Δ} {ρ : C.Sub Θ Γ}
    (e : C.comp σ τ = ρ) :
    C.comp (C.lift σ A) (C.liftAs τ (C.tySub A σ) (C.tySub A ρ)
      ((C.tySub_comp _ _ _).trans (congrArg (C.tySub A) e))) = C.lift ρ A := by
  apply C.sub_ext
  · rw [← C.assoc, C.lift_fst, C.assoc, C.liftAs_fst, ← C.assoc, e, C.lift_fst]
  · exact (C.tmSub_comp C.snd _ _).symm.trans
      ((C.tmSub_heq (C.tySub_lift σ A) (C.lift_snd σ A) _).trans
        ((C.liftAs_snd _ _ _ _).trans (C.lift_snd _ _).symm))

end CwF

namespace DependentSums
variable {S : DependentSums C} (SS : DependentSumSubstitution S)
    {A : C.Ty Γ} {B : C.Ty (C.ext Γ A)} {A' : C.Ty Δ} {B' : C.Ty (C.ext Δ A')}

include SS in
theorem projections {σ : C.Sub Δ Γ} {p : C.Tm Γ (S.sigma A B)}
    {p' : C.Tm Δ (S.sigma A' B')} (h : Pull σ p p') (e : C.tySub A σ = A')
    (k : C.tySub B (C.liftAs σ A A' e) = B') :
    Pull σ (S.fst p) (S.fst p') ∧ HEq (C.tmSub (S.snd p) σ) (S.snd p') := by
  subst A' B'
  have he := ((Pull.sub p σ).castR (S.sigma_sub A B σ)).unique h
  subst p'
  exact ⟨⟨rfl, heq_of_eq (SS.fst_sub _ _)⟩, SS.snd_sub _ _⟩

variable (S : DependentSums C) (A : C.Ty Γ) (B : C.Ty (C.ext Γ A))

abbrev At (σ : C.Sub Δ Γ) := C.Tm Δ (S.sigma (C.tySub A σ) (C.tySub B (C.lift σ A)))

theorem second_ty (σ : C.Sub Δ Γ) (a : C.Tm Δ (C.tySub A σ)) :
    C.tySub (C.tySub B (C.lift σ A)) (C.termSub a) = C.tySub B (C.pair σ a) := by
  rw [C.tySub_comp, C.lift_termSub]

def unpack (σ : C.Sub Δ Γ) (p : S.At A B σ) : C.Sub Δ (C.ext (C.ext Γ A) B) :=
  C.pair (C.pair σ (S.fst p)) (C.castTm (second_ty A B σ _) (S.snd p))

theorem unpack_snd (σ : C.Sub Δ Γ) (p : S.At A B σ) :
    Pull (S.unpack A B σ p) C.snd (S.snd p) :=
  ⟨(C.tySub_fst_pair _ _ _ _).trans (second_ty A B σ _).symm,
    (C.pair_snd _ _).trans (C.castTm_heq _ _)⟩

theorem unpack_inj (σ : C.Sub Δ Γ) {p q : S.At A B σ}
    (h : S.unpack A B σ p = S.unpack A B σ q) : p = q := by
  have e := congrArg (fun s ↦ C.comp C.fst s) h
  dsimp only [unpack] at e
  rw [C.pair_fst, C.pair_fst] at e
  have ef := Pull.var σ (S.fst p)
  rw [e] at ef
  have es := S.unpack_snd A B σ p
  rw [h] at es
  have he := ef.unique (Pull.var σ (S.fst q))
  have hs := es.tm.symm.trans (S.unpack_snd A B σ q).tm
  refine (S.eta p).symm.trans (Eq.trans ?_ (S.eta q))
  exact (show ∀ {a b : C.Tm Δ (C.tySub A σ)}
    {u : C.Tm Δ (C.tySub (C.tySub B (C.lift σ A)) (C.termSub a))}
    {v : C.Tm Δ (C.tySub (C.tySub B (C.lift σ A)) (C.termSub b))},
    a = b → HEq u v → S.pair a u = S.pair b v from by
      rintro a _ u _ rfl hv
      cases hv
      rfl) he hs

theorem unpack_natural (ss : DependentSumSubstitution S)
    {σ : C.Sub Δ Γ} {τ : C.Sub Θ Δ} {ρ : C.Sub Θ Γ} (e : C.comp σ τ = ρ)
    {p : S.At A B σ} {q : S.At A B ρ} (h : Pull τ p q) :
    C.comp (S.unpack A B σ p) τ = S.unpack A B ρ q := by
  obtain ⟨hf, hs⟩ := projections ss h
    ((C.tySub_comp _ _ _).trans (congrArg (C.tySub A) e))
    ((C.tySub_comp _ _ _).trans (congrArg (C.tySub B) (C.lift_triangle A e)))
  apply C.sub_ext
  · rw [← C.assoc, unpack, unpack, C.pair_fst, C.pair_fst]
    apply C.pair_unique
    · rw [← C.assoc, C.pair_fst, e]
    · exact ((Pull.var σ _).comp hf).tm
  · have u := S.unpack_snd A B σ p
    exact (C.tmSub_comp C.snd _ _).symm.trans
      ((C.tmSub_heq u.ty u.tm τ).trans (hs.trans (S.unpack_snd A B ρ q).tm.symm))

theorem split_at (ss : DependentSumSubstitution S)
    {σ : C.Sub Δ Γ} {τ : C.Sub Δ (C.ext Γ (S.sigma A B))} (e : C.comp C.fst τ = σ)
    (p : S.At A B σ) (h : Pull τ C.snd p) :
    C.comp (S.split A B) τ = S.unpack A B σ p :=
  S.unpack_natural A B ss e (h.castL (S.sigma_sub A B C.fst))

theorem split_mono (ss : DependentSumSubstitution S)
    {i j : C.Sub Δ (C.ext Γ (S.sigma A B))}
    (e : C.comp (S.split A B) i = C.comp (S.split A B) j) : i = j := by
  have hb := congrArg (fun s ↦ C.comp (C.comp C.fst C.fst) s) e
  rw [← C.assoc, ← C.assoc, S.split_base] at hb
  have hi := (Pull.sub C.snd i).castR
    ((C.tySub_comp _ _ _).trans ((congrArg (C.tySub _) hb).trans (S.sigma_sub A B _)))
  have hj := (Pull.sub C.snd j).castR ((C.tySub_comp _ _ _).trans (S.sigma_sub A B _))
  rw [S.split_at A B ss hb _ hi, S.split_at A B ss rfl _ hj] at e
  exact C.sub_ext hb (hi.tm.trans ((heq_of_eq (S.unpack_inj A B _ e)).trans hj.tm.symm))

theorem split_iso (ss : DependentSumSubstitution S) :
    ∃ i : C.Sub (C.ext (C.ext Γ A) B) (C.ext Γ (S.sigma A B)),
      C.comp (S.split A B) i = C.id ∧ C.comp i (S.split A B) = C.id := by
  let σ := C.comp (@C.fst Γ A) (@C.fst (C.ext Γ A) B)
  let a := C.castTm (C.tySub_comp A C.fst C.fst) (C.tmSub C.snd (@C.fst _ B))
  have ea : C.pair σ a = C.fst :=
    (C.pair_unique _ _ _ rfl (C.castTm_heq _ _).symm).symm
  let b := C.castTm ((second_ty A B σ a).trans (congrArg (C.tySub B) ea)).symm C.snd
  let p := S.pair a b
  let i := C.pair σ (C.castTm (S.sigma_sub A B σ).symm p)
  have he : C.comp (S.split A B) i = C.id := by
    rw [S.split_at A B ss (C.pair_fst _ _) p
      ⟨(C.tySub_fst_pair _ _ _ _).trans (S.sigma_sub A B σ),
        (C.pair_snd _ _).trans (C.castTm_heq _ _)⟩]
    apply C.sub_ext
    · rw [unpack, C.pair_fst, C.comp_id]
      exact (congrArg (C.pair σ) (S.fst_pair a b)).trans ea
    · exact (S.unpack_snd A B σ p).tm.trans
        ((S.snd_pair a b).trans ((C.castTm_heq _ _).trans (C.tmSub_id C.snd).symm))
  refine ⟨i, he, S.split_mono A B ss ?_⟩
  rw [← C.assoc, he, C.id_comp, C.comp_id]

end DependentSums
end LaarakkerOttenVanDenBerg2026.V2.Theory
