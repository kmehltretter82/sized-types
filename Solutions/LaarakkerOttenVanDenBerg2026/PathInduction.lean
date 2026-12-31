import Solutions.LaarakkerOttenVanDenBerg2026.Transport

/-! # Based path induction in a contextual theory -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}
open InternalPath
namespace IdentityTypes
variable (I : IdentityTypes C) {X : C.Ty Γ} (x : C.Tm Γ X)

abbrev proj : C.Sub (I.pathContext x) Γ := C.comp C.fst C.fst
abbrev start := C.tmSub x (I.proj x)
abbrev endpoint : C.Tm _ (C.tySub X (I.proj x)) :=
  C.castTm (C.tySub_comp X C.fst (@C.fst _ (I.basedPath x))) (C.tmSub C.snd C.fst)

theorem generic_ty : C.tySub (I.basedPath x) C.fst =
    I.id (C.tySub X (I.proj x)) (I.start x) (I.endpoint x) :=
  Pull.idTy I ⟨C.tySub_comp _ _ _, C.tmSub_comp _ _ _⟩
    ((Pull.sub _ _).castR (C.tySub_comp _ _ _))

abbrev witness := C.castTm (I.generic_ty x) C.snd

variable {y : C.Tm Γ X} (p : C.Tm Γ (I.id X x y))

theorem proj_at : C.comp (I.proj x) (I.pathSub x y p) = C.id := by
  erw [proj, C.assoc, I.pathSub_fst, C.termSub_fst]

theorem start_at : Pull (I.pathSub x y p) (I.start x) x :=
  (Pull.sub x _).unComp (I.proj_at x p) (Pull.ident x)

theorem endpoint_at : Pull (I.pathSub x y p) (I.endpoint x) y :=
  (Pull.varAt y).over.castL _

theorem witness_at : Pull (I.pathSub x y p) (I.witness x) p :=
  (I.pathSub_snd _ _ p).castL _

end IdentityTypes

namespace CoreTheory
variable (T : CoreTheory C) {X : C.Ty Γ} {x y : C.Tm Γ X}

theorem path_induction (p : C.Tm Γ (T.identities.id X x y))
    {M : C.Ty (T.identities.pathContext x)} {Y Z : C.Ty Γ}
    (d : C.tySub M (T.identities.pathSub x x (T.identities.refl x)) = Y)
    (e : C.tySub M (T.identities.pathSub x y p) = Z)
    (b : Nonempty (C.Tm Γ Y)) : Nonempty (C.Tm Γ Z) :=
  b.elim fun r ↦ ⟨C.castTm e (T.identityElimination.elim x M (C.castTm d.symm r) y p)⟩

abbrev decodeArrow {A B : T.univ.Code Γ} (p : C.Tm Γ (T.identities.id _ A B)) :=
  T.univ.pathArrow T.identities T.identityElimination T.functions p

abbrev reverseArrow {A B : T.univ.Code Γ} (p : C.Tm Γ (T.identities.id _ A B)) :=
  T.decodeArrow (InternalPath.symm T.identities T.identityElimination p)

theorem reverse_refl (x : C.Tm Γ X) :
    InternalPath.symm T.identities T.identityElimination (T.identities.refl x) = T.identities.refl x := by
  unfold InternalPath.symm
  rw [transport_refl]
  exact eq_of_heq ((C.castTm_heq _ _).trans (C.castTm_heq _ _))

theorem decode_refl (A : T.univ.Code Γ) :
    T.decodeArrow (T.identities.refl A) = T.functions.identity (T.univ.el A) := by
  have e : T.univ.pathSub T.identities (T.identities.refl A) (@C.fst Γ (T.univ.el A)) =
      T.identities.refl (T.univ.sub A C.fst) :=
    ((Pull.sub _ _).castR _).unique ((Pull.code rfl).refl _)
  unfold decodeArrow Universe.pathArrow Universe.transport
  erw [e, transport_refl]
  apply congrArg T.functions.lam
  exact eq_of_heq ((C.castTm_heq _ _).trans ((C.castTm_heq _ _).trans
    ((C.castTm_heq _ _).trans (C.castTm_heq _ _))))

theorem decode_inverse {A B : T.univ.Code Γ} (p : C.Tm Γ (T.identities.id _ A B)) :
    T.CancelsUpToPath (T.decodeArrow p) (T.reverseArrow p) := by
  let I := T.identities
  let π := I.proj A
  let a := T.univ.sub A π
  let b := C.castTm (T.univ.type_sub π) (I.endpoint A)
  let q := C.castTm (I.id_congr (T.univ.type_sub π)
    (C.castTm_heq _ _).symm (C.castTm_heq _ _).symm :
      I.id _ (I.start A) (I.endpoint A) = I.id _ a b) (I.witness A)
  have aux {Y : T.univ.Code Γ} (r : C.Tm Γ (I.id _ A Y)) :
      let δ := I.pathSub A Y r
      Pull δ (T.functions.compose (T.reverseArrow q) (T.decodeArrow q))
        (T.functions.compose (T.reverseArrow r) (T.decodeArrow r)) ∧
      Pull δ (T.functions.identity (T.univ.el a)) (T.functions.identity (T.univ.el A)) ∧
      Pull δ (T.functions.compose (T.decodeArrow q) (T.reverseArrow q))
        (T.functions.compose (T.decodeArrow r) (T.reverseArrow r)) ∧
      Pull δ (T.functions.identity (T.univ.el b)) (T.functions.identity (T.univ.el Y)) := by
    have ha : Pull (I.pathSub A Y r) a A := (I.start_at A r).castL _
    have hb : Pull (I.pathSub A Y r) b Y := (I.endpoint_at A r).castL _
    have hp : Pull (I.pathSub A Y r) q r := (I.witness_at A r).castL _
    have u := Pull.pathArrow T.identitySubstitution T.functions ha.code_eq hb.code_eq hp
    have v := Pull.pathArrow T.identitySubstitution T.functions hb.code_eq ha.code_eq
      (Pull.reverse T.identitySubstitution ha hb hp)
    have ea := Universe.decode ha.code_eq
    have eb := Universe.decode hb.code_eq
    exact ⟨v.compose u ea eb ea, Pull.identity _ ea, u.compose v eb ea eb, Pull.identity _ eb⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := aux (I.refl A)
  obtain ⟨k₁,k₂,k₃,k₄⟩ := aux p
  have he : T.reverseArrow (I.refl A) = T.functions.identity (T.univ.el A) := by
    unfold reverseArrow
    erw [T.reverse_refl, T.decode_refl]
  constructor
  · apply T.path_induction p (Pull.idTy I h₁ h₂) (Pull.idTy I k₁ k₂)
    erw [he, T.decode_refl, T.functions.comp_id]
    exact ⟨I.refl _⟩
  · apply T.path_induction p (Pull.idTy I h₃ h₄) (Pull.idTy I k₃ k₄)
    erw [he, T.decode_refl, T.functions.comp_id]
    exact ⟨I.refl _⟩

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
