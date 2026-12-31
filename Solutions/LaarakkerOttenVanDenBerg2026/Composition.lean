import Solutions.LaarakkerOttenVanDenBerg2026.SizedPull

/-! # Evaluation of the two curried composition operators -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

namespace ArrowLifting
variable {X Y Z : C.Ty Γ} {X' Y' Z' : C.Ty Δ}

theorem both_base (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y')
    (x : C.Tm Δ X') (y : C.Tm Δ Y') :
    C.comp (twice X Y) (both ex ey x y) = σ := by
  rw [twice, C.assoc, both, extend, C.pair_fst, extend, C.pair_fst]

theorem both_fst (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y')
    (x : C.Tm Δ X') (y : C.Tm Δ Y') :
    Pull (both ex ey x y) (C.tmSub C.snd C.fst) x :=
  (newest ex x).over

theorem both_snd (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y')
    (x : C.Tm Δ X') (y : C.Tm Δ Y') :
    Pull (both ex ey x y) C.snd y := newest _ y

theorem ty_twice {τ : C.Sub Δ (C.ext (C.ext Γ X) (C.tySub Y C.fst))}
    (e : C.comp (twice X Y) τ = σ) (ez : C.tySub Z σ = Z') :
    C.tySub (C.tySub (C.tySub Z (@C.fst Γ X)) C.fst) τ = Z' := by
  rw [C.tySub_comp Z, C.tySub_comp]
  exact (congrArg (C.tySub Z) e).trans ez

theorem function_binary (T : CoreTheory C)
    (ex : C.tySub X σ = X') (ey : C.tySub Y σ = Y') (ez : C.tySub Z σ = Z') :
    Binary T σ (functionComposition T X Y Z)
      (fun (g : Arr T Y' Z') (f : Arr T X' Y') ↦ T.functions.compose g f) := by
  intro v hv g f
  let ea := arrTy T ex ey
  let eb := arrTy T ey ez
  let p := @C.fst Γ (T.functions.arr Y Z)
  let q := @C.fst _ (C.tySub (T.functions.arr X Y) p)
  have he := both_base eb ea g f
  have hg := ((newest eb g).castL (T.functions.arr_sub Y Z p)).over
    (x := C.castTm (fstTy eb ea g).symm f)
  have hg' := hg.castL (T.functions.arr_sub _ _ q)
  have hf := (both_snd eb ea g f).castL
    ((congrArg (fun V ↦ C.tySub V q) (T.functions.arr_sub X Y p)).trans (T.functions.arr_sub _ _ q))
  have hs := hg'.compose hf (ty_twice he ex) (ty_twice he ey) (ty_twice he ez)
  exact (curry_eval eb ea (arrTy T ex ez) hv g f).ofCastL.unique hs

theorem family_triangle {A : T.Family Γ} {A' : T.Family Δ} {Λ : C.Ctx}
    {ρ : C.Sub Λ Γ} {δ : C.Sub Δ Λ} (e : C.comp ρ δ = σ)
    (h : T.univ.sub A (T.size.lift σ) = A') :
    T.univ.sub (T.univ.sub A (T.size.lift ρ)) (T.size.lift δ) = A' := by
  have el : C.comp (T.size.lift ρ) (T.size.lift δ) = T.size.lift σ := by
    apply T.size.hom_ext
    · rw [← C.assoc, T.size.lift_fst, C.assoc, T.size.lift_fst, ← C.assoc, e, T.size.lift_fst]
    · rw [← T.size.sub_comp, T.size.generic_sub_lift, T.size.generic_sub_lift, T.size.generic_sub_lift]
  rw [T.univ.sub_comp, el, h]

theorem sized_binary {A B D : T.Family Γ} {A' B' D' : T.Family Δ}
    (ea : T.univ.sub A (T.size.lift σ) = A') (eb : T.univ.sub B (T.size.lift σ) = B')
    (ed : T.univ.sub D (T.size.lift σ) = D') :
    Binary T σ (sizedComposition T A B D)
      (fun (g : C.Tm Δ (T.shom B' D')) (f : C.Tm Δ (T.shom A' B')) ↦ T.scomp g f) := by
  intro v hv g f
  let ex := T.shom_sub eb ed
  let ey := T.shom_sub ea eb
  let ρ := twice (T.shom B D) (T.shom A B)
  have he := both_base ex ey g f
  have hg := ((both_fst ex ey g f).castL (C.tySub_comp _ _ _)).castL
    (Sized.homType_sub _ _ _ T.smallSubstitution T.allSubstitution B D ρ)
  have hf := ((both_snd ex ey g f).castL (C.tySub_comp _ _ _)).castL
    (Sized.homType_sub _ _ _ T.smallSubstitution T.allSubstitution A B ρ)
  have hs := hg.scomp hf (family_triangle he ea) (family_triangle he eb) (family_triangle he ed)
  exact (curry_eval ex ey (T.shom_sub ea ed) hv g f).ofCastL.ofCastL.unique hs

end ArrowLifting
end LaarakkerOttenVanDenBerg2026.V2.Theory
