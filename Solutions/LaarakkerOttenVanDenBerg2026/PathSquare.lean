import Solutions.LaarakkerOttenVanDenBerg2026.PathInduction

/-! # Completing a path square by changing its first endpoint -/

namespace LaarakkerOttenVanDenBerg2026.V2.Theory
open InternalEquivalence ArrowLifting QuantifierAdjunction
universe u v w t
variable {C : CwF.{u,v,w,t}} {Γ Δ Θ : C.Ctx} {σ : C.Sub Δ Γ} {T : CoreTheory C}
open InternalPath
variable {X : C.Ty Γ} {a b c : C.Tm Γ X} {X' : C.Ty Δ} {a' b' c' : C.Tm Δ X'}

namespace CoreTheory
variable (T : CoreTheory C)

def changeStart (e : C.Tm Γ (T.identities.id X a b)) (h : C.Tm Γ (T.identities.id X a c)) :
    C.Tm Γ (T.identities.id X b c) :=
  C.castTm (reverseFamily_sub T.identities c b)
    (transport T.identities T.identityElimination (reverseFamily T.identities c) e
      (C.castTm (reverseFamily_sub T.identities c a).symm h))

theorem change_refl (h : C.Tm Γ (T.identities.id X a c)) :
    T.changeStart (T.identities.refl a) h = h := by
  unfold changeStart
  rw [transport_refl]
  exact eq_of_heq ((C.castTm_heq _ _).trans (C.castTm_heq _ _))

theorem concat_refl (h : C.Tm Γ (T.identities.id X a c)) :
    T.concat h (T.identities.refl c) = h := by
  unfold concat
  rw [transport_refl]
  exact eq_of_heq ((C.castTm_heq _ _).trans (C.castTm_heq _ _))

end CoreTheory

namespace Pull

theorem changeStart {e : C.Tm Γ (T.identities.id X a b)} {h : C.Tm Γ (T.identities.id X a c)}
    {e' : C.Tm Δ (T.identities.id X' a' b')} {h' : C.Tm Δ (T.identities.id X' a' c')}
    (ha : Pull σ a a') (hb : Pull σ b b') (hc : Pull σ c c') (he : Pull σ e e') (hh : Pull σ h h') :
    Pull σ (T.changeStart e h) (T.changeStart e' h') := by
  let I := T.identities
  have hm := idTy I (liftVar ha.ty) ((sub c C.fst).unComp
    (C.liftAs_fst _ _ _ ha.ty) (hc.comp (sub _ C.fst)))
  have hu := (hh.castL (reverseFamily_sub I c a).symm).castR (reverseFamily_sub I c' a').symm
  exact ((movePath T.identitySubstitution ha hb he
    (B := reverseFamily I c) (B' := reverseFamily I c') hm hu).castL _).castR _

theorem concat {p : C.Tm Γ (T.identities.id X a b)} {q : C.Tm Γ (T.identities.id X b c)}
    {p' : C.Tm Δ (T.identities.id X' a' b')} {q' : C.Tm Δ (T.identities.id X' b' c')}
    (ha : Pull σ a a') (hb : Pull σ b b') (hc : Pull σ c c') (hp : Pull σ p p') (hq : Pull σ q q') :
    Pull σ (T.concat p q) (T.concat p' q') := by
  let I := T.identities
  have hm := idTy I ((sub a C.fst).unComp
    (C.liftAs_fst _ _ _ hb.ty) (ha.comp (sub _ C.fst))) (liftVar hb.ty)
  have hu := (hp.castL (I.basedPath_sub a b).symm).castR (I.basedPath_sub a' b').symm
  exact ((movePath T.identitySubstitution hb hc hq
    (B := I.basedPath a) (B' := I.basedPath a') hm hu).castL _).castR _

end Pull

namespace CoreTheory
variable (T : CoreTheory C)

theorem change_self (h : C.Tm Γ (T.identities.id X a c)) :
    Joined T (T.changeStart h h) (T.identities.refl c) := by
  let I := T.identities
  have aux {z : C.Tm Γ X} (p : C.Tm Γ (I.id X a z)) :=
    Pull.idTy I (Pull.changeStart (T := T) (I.start_at a p) (I.endpoint_at a p) (I.endpoint_at a p)
      (I.witness_at a p) (I.witness_at a p)) ((I.endpoint_at a p).refl I)
  apply T.path_induction h (aux (I.refl a)) (aux h)
  erw [T.change_refl]
  exact ⟨I.refl _⟩

abbrev lawTy {X : C.Ty Γ} (a : C.Tm Γ X) {b c : C.Tm Γ X}
    (q : C.Tm Γ (T.identities.id X b c)) :=
  let I := T.identities
  let π := @C.fst Γ (I.id X a c)
  let h := C.castTm (I.id_sub a c π) C.snd
  let u := C.castTm (I.id_sub b c π) (C.tmSub q π)
  T.products.pi (I.id X a c)
    (I.id _ (T.changeStart (T.concat h (InternalPath.symm I T.identityElimination u)) h) u)

theorem law_sub {q : C.Tm Γ (T.identities.id X b c)} {q' : C.Tm Δ (T.identities.id X' b' c')}
    (ha : Pull σ a a') (hb : Pull σ b b') (hc : Pull σ c c') (hq : Pull σ q q') :
    C.tySub (T.lawTy a q) σ = T.lawTy a' q' := by
  let I := T.identities
  have e := Pull.idTy I ha hc
  let δ := C.liftAs σ _ _ e
  have wk {Y : C.Ty Γ} {Y' : C.Ty Δ} {u : C.Tm Γ Y} {u' : C.Tm Δ Y'} (h : Pull σ u u') :
      Pull δ (C.tmSub u C.fst) (C.tmSub u' C.fst) :=
    (Pull.sub _ _).unComp (C.liftAs_fst _ _ _ e) (h.comp (Pull.sub _ _))
  have hu := ((wk hq).castL (I.id_sub _ _ _)).castR (I.id_sub _ _ _)
  have hh := ((Pull.liftVar e).castL (I.id_sub _ _ _)).castR (I.id_sub _ _ _)
  have hr := Pull.reverse T.identitySubstitution (wk hb) (wk hc) hu
  have ht := Pull.concat (T := T) (wk ha) (wk hc) (wk hb) hh hr
  have hw := Pull.changeStart (T := T) (wk ha) (wk hb) (wk hc) ht hh
  exact (T.products.pi_sub_as _ _ _ _ e).trans
    (congrArg (T.products.pi _) (Pull.idTy I hw hu))

theorem square_cancel (q : C.Tm Γ (T.identities.id X b c))
    (h : C.Tm Γ (T.identities.id X a c)) :
    Joined T (T.changeStart (T.concat h (InternalPath.symm T.identities T.identityElimination q)) h) q := by
  let I := T.identities
  have aux {z : C.Tm Γ X} (p : C.Tm Γ (I.id X b z)) :=
    T.law_sub ((Pull.sub a (I.proj b)).unComp (I.proj_at b p) (Pull.ident a))
      (I.start_at b p) (I.endpoint_at b p) (I.witness_at b p)
  have base : Nonempty (C.Tm Γ (T.lawTy a (I.refl b))) := by
    let π := @C.fst Γ (I.id X a b)
    have he : C.castTm (I.id_sub b b π) (C.tmSub (I.refl b) π) = I.refl (C.tmSub b π) :=
      ((Pull.sub _ _).castR _).unique ((Pull.sub b π).refl I)
    unfold lawTy
    dsimp only
    erw [he, T.reverse_refl, T.concat_refl]
    obtain ⟨d⟩ := T.change_self (C.castTm (I.id_sub a b π) C.snd)
    exact ⟨T.products.lam d⟩
  obtain ⟨u⟩ := T.path_induction q (aux (I.refl b)) (aux q) base
  let π := @C.fst Γ (I.id X a c)
  have wk {Y : C.Ty Γ} (v : C.Tm Γ Y) := (Pull.sub v π).unComp (C.termSub_fst h) (Pull.ident v)
  have hu := (wk q).castL (I.id_sub _ _ _)
  have hh := (Pull.varAt h).castL (I.id_sub _ _ _)
  have hv := Pull.reverse T.identitySubstitution (wk b) (wk c) hu
  have ht := Pull.concat (T := T) (wk a) (wk c) (wk b) hh hv
  have hw := Pull.changeStart (T := T) (wk a) (wk b) (wk c) ht hh
  exact ⟨C.castTm (Pull.idTy I hw hu) (C.tmSub (T.products.unlam u) (C.termSub h))⟩

end CoreTheory
end LaarakkerOttenVanDenBerg2026.V2.Theory
