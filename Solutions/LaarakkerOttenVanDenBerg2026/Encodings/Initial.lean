import Solutions.LaarakkerOttenVanDenBerg2026.Encodings.Square

/-! Initiality for the specified ordinary encoding. -/
namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ Λ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}

open EncodingFixpoints
namespace CoreTheory
variable (T : CoreTheory C) (D : WildEndofunctor T.univ T.functions T.identities Γ)

theorem at_parameter (h : T.WeaklyCommutesExists D) {A : T.Family Γ} {A' : T.Family Δ}
    (ea : T.univ.sub A (T.size.lift σ) = A') :
    ∃ v : C.Tm Δ (T.inverseTy D A' σ),
      Pull σ (existsInverse T D.toInternalFunctorData h A) v ∧
        T.CancelsUpToPath (T.canonical D σ A') v :=
  let π := @C.fst Γ (T.fam (Δ := Γ))
  let δ := C.comp (T.spec A) σ
  have eg := T.generic_spec A ea
  have e : C.comp π δ = σ := by rw [← C.assoc, SizedFamily.extend_fst, C.id_comp]
  have es := size_base e T
  have et : C.comp (C.comp π C.id) δ = σ := by rw [C.comp_id, e]
  have eu := T.obj_at D et (T.sub_ex eg)
  have ev := T.obj_at D es (T.subDia eg)
  have hm := T.map_at D es (T.subDia eg) (T.sub_fixed (T.sub_ex eg)) (T.drop_sub _ eg)
  have ew : T.fixSize (D.obj (C.comp π C.id) (T.ex.code (T.gen (Δ := Γ)))) =
      D.obj (C.comp π C.fst) (T.fixSize (T.ex.code T.gen)) := by
    rw [fixSize, D.obj_sub, C.comp_id]
  have hc : Pull δ (T.genericExistsMap D.toInternalFunctorData) (T.canonical D σ A') :=
    T.collect_sub (e := ew) (e' := D.obj_sub σ (T.ex.code A') C.fst) ev eu hm
  let k := T.products.unlam h
  have hv := (Pull.sub (T.sums.fst k) δ).castR (T.hom_sub eu (T.sub_ex ev))
  have ee := SizedFamily.generic_sub_extend T.size T.products C.id A
  have a := T.obj_at D (T.spec_fst A) (T.sub_ex ee)
  have b := T.sub_ex (T.obj_at D (T.spec_size A) (T.subDia ee))
  ⟨_, ((Pull.sub (T.sums.fst k) (T.spec A)).castR (T.hom_sub a b)).unComp rfl hv,
    T.inverse_sub k (Universe.decode (T.sub_ex ev)) (Universe.decode eu) hc hv⟩

abbrev muOrd (h : T.WeaklyCommutesExists D) (σ : C.Sub Δ Γ) : AlgebraOver D σ :=
  C.id_comp σ ▸ (muAlgebra T D h).over.sub σ

theorem mu_sized_sub (σ : C.Sub Δ Γ) :
    T.univ.sub (T.muSized D).carrier (T.size.lift σ) = (T.muOver D σ).carrier ∧
    Pull σ (T.muSized D).structureMap (T.muOver D σ).structureMap :=
  (show ∀ {ρ : C.Sub Δ Γ} (e : C.comp C.id σ = ρ),
    let M : Sized.AlgebraOver T D ρ := e ▸ (T.muSized D).sub σ
    T.univ.sub (T.muSized D).carrier (T.size.lift σ) = M.carrier ∧
    Pull σ (T.muSized D).structureMap M.structureMap from
      fun {_} e ↦ match e with | rfl => ⟨rfl, T.sized_pull (T.muSized D) σ⟩) (C.id_comp σ)

theorem mu_ord_sub (h : T.WeaklyCommutesExists D) (σ : C.Sub Δ Γ) :
    T.univ.sub (muAlgebra T D h).carrier σ = (T.muOrd D h σ).carrier ∧
    Pull σ (muAlgebra T D h).structureMap (T.muOrd D h σ).structureMap :=
  (show ∀ {ρ : C.Sub Δ Γ} (e : C.comp C.id σ = ρ),
    let M : AlgebraOver D ρ := e ▸ (muAlgebra T D h).over.sub σ
    T.univ.sub (muAlgebra T D h).carrier σ = M.carrier ∧
    Pull σ (muAlgebra T D h).structureMap M.structureMap from
      fun {_} e ↦ match e with | rfl => ⟨rfl, T.algebra_pull (muAlgebra T D h).over σ⟩) (C.id_comp σ)

theorem alg_equal {A B : AlgebraOver D σ} (e : A.carrier = B.carrier)
    (k : HEq A.structureMap B.structureMap) : A = B :=
  match A, B, e, k with | ⟨_,_⟩, ⟨_,_⟩, rfl, HEq.rfl => rfl


theorem mu_center (h : T.WeaklyCommutesExists D) : T.HasCenter (T.muHom D h) :=
  let τ := T.algBase D
  let M := T.muOver D τ
  let m := (T.muSized D).carrier
  have ha := T.mu_sized_sub D τ
  have hb := T.mu_ord_sub D h τ
  (T.at_parameter D h ha.1).elim fun v hv ↦
    have ed := T.obj_at D (size_base (σ := C.id) (τ := τ) (C.id_comp τ) T) (T.subDia ha.1)
    have he := T.obj_at D (σ := @C.fst Γ (T.size.type Γ)) (τ := T.size.lift τ)
      (T.size.lift_fst τ) (T.subDia ha.1)
    have hd : D.obj (C.comp C.id (@C.fst Γ (T.size.type Γ))) (T.dia m) =
        D.obj C.fst (T.dia m) := by rw [C.id_comp]
    let r := T.reverseArrow (sizedMu_path T D)
    have hr : T.atSize (T.muSized D).structureMap =
        C.castTm (congrArg (fun X ↦ T.hom X m) hd).symm r :=
      Sized.eval_ofAt _ _ _ _ T.functionProducts _
    have ht : Pull (T.size.lift τ) r (T.atSize M.structureMap) :=
      (show Pull (T.size.lift τ) (C.castTm (congrArg (fun X ↦ T.hom X m) hd).symm r)
        (T.atSize M.structureMap) from hr ▸ ha.2.evalSize ed ha.1).ofCastL
    have hp := Pull.ex_map T.exTermSubstitution he ha.1 ht
    have k := hp.compose hv.1 (Universe.decode (T.obj_at D (C.id_comp τ) (T.sub_ex ha.1)))
      (Universe.decode (T.sub_ex he)) (Universe.decode (T.sub_ex ha.1))
    have eq := T.alg_equal D (A := T.muOrd D h τ) (B := T.quantified D M v)
      (hb.1.symm.trans (T.sub_ex ha.1)) (hb.2.tm.symm.trans k.tm)
    (congrArg (fun L ↦ T.HasCenter (AlgebraOver.homType T.sums L D.genericAlgebra)) eq).mpr
      (T.quantified_center D M D.genericAlgebra hv.2 (T.sizedMuHom_contractible D))

theorem mu_comparison : T.MuComparison :=
  fun _ F h ↦ (T.retract_iff_contractible (T.sizedMuHom_contractible F)).mpr (T.mu_center F h)

theorem inductive_encoding (h : T.WeaklyCommutesExists D) : T.InductiveEncoding D h :=
  (T.encoding_iff_retract D h).mpr (T.mu_comparison Γ D h)

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
