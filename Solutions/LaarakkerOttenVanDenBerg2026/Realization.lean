import Solutions.LaarakkerOttenVanDenBerg2026.Quantifiers
import Solutions.LaarakkerOttenVanDenBerg2026.Extensionality

/-! # Pointwise realization rules for the interpreted type formers -/

namespace LaarakkerOttenVanDenBerg2026.V2.Interpretation
namespace Realization
open Kleene
noncomputable section

variable {Γ Δ : Assembly.{1}} {A B : Ty Γ}

def Holds (t : Tm Γ A) (γ : Γ.Carrier) (n : ℕ) :=
  (decode A γ).realises n (t.toFun γ)

theorem cast {t : Tm Γ A} {γ : Γ.Carrier} {n : ℕ} (e : A = B) :
    Holds (cwf.castTm e t) γ n ↔ Holds t γ n := by
  cases e
  rfl

theorem pi_rule {D : Ty (cwf.ext Γ A)} (t : Tm Γ (products.pi A D))
    (γ : Γ.Carrier) (n : ℕ) :
    Holds t γ n ↔ ∀ a m, (decode A γ).realises m a →
      ∃ k ∈ Kleene.app n m, Holds (products.unlam t) ⟨γ, a⟩ k :=
  (TypeObj.piRealizerIso (A γ) (fun a ↦ D ⟨γ, a⟩)).realises_iff n _

theorem lam_rule {D : Ty (cwf.ext Γ A)} (t : Tm _ D)
    (γ : Γ.Carrier) (n : ℕ) :
    Holds (products.lam t) γ n ↔ ∀ a m, (decode A γ).realises m a →
      ∃ k ∈ Kleene.app n m, Holds t ⟨γ, a⟩ k := by
  erw [pi_rule, products.beta]

abbrev Family (Γ : Assembly.{1}) := universeRules.Code (cwf.ext Γ (sizes.type Γ))

theorem all_rule {D : Family Γ} (t : Tm Γ (universeRules.el (universal.code D)))
    (γ : Γ.Carrier) (n : ℕ) :
    Holds t γ n ↔ ∀ (i : Omega1) (m : ℕ),
      ∃ k ∈ Kleene.app n m, Holds (universal.unlam t) ⟨γ, i⟩ k :=
  ((allIso D γ).realises_iff n (t.toFun γ)).trans
    ⟨fun h i m ↦ h i m trivial, fun h i m _ ↦ h i m⟩

theorem all_lam {D : Family Γ} (t : Tm _ (universeRules.el D))
    (γ : Γ.Carrier) (n : ℕ) :
    Holds (universal.lam t) γ n ↔ ∀ (i : Omega1) (m : ℕ),
      ∃ k ∈ Kleene.app n m, Holds t ⟨γ, i⟩ k := by
  erw [all_rule, universal.beta]

def Computes (f : Tm Γ (functions.arr A B)) (r : ℕ → ℕ) :=
  ∀ (γ : Γ.Carrier) (a : (decode A γ).Carrier) n,
    (decode A γ).realises n a →
    Holds (unlam (A := A) (B := fun p ↦ B p.1) f) ⟨γ, a⟩ (r n)

theorem abs {t : Tm (cwf.ext Γ A) (cwf.tySub B cwf.fst)} {r : ℕ → ℕ}
    (ht : ∀ (γ : Γ.Carrier) (a : (decode A γ).Carrier) n,
      (decode A γ).realises n a → Holds t ⟨γ, a⟩ (r n)) :
    Computes (functions.lam t) r := by
  unfold Computes
  erw [unlam_lam]
  exact ht

theorem call {f : Tm Γ (functions.arr A B)} {r : ℕ → ℕ} (hf : Computes f r)
    {σ : cwf.Sub Δ Γ} {t : Tm Δ (cwf.tySub A σ)} {δ : Δ.Carrier} {n : ℕ}
    (ht : Holds t δ n) :
    Holds (functions.app (functions.sub f σ) t) δ (r n) :=
  hf (σ.toFun δ) (t.toFun δ) n ht

theorem allLt (D : Family Γ) :
    Computes (Theory.Parametricity.allLtMap sizes functions smallConstructors universal
      sizeSubstitution smallSubstitution universalSubstitution D) Bounds.AllLt.restrict := by
  apply abs
  intro γ a n hn
  erw [cast, Theory.SizeRules.forallBound, all_lam]
  refine fun i m ↦ ⟨compCode kCode n, by simp [Bounds.AllLt.restrict], ?_⟩
  erw [all_lam]
  intro j l
  obtain ⟨x, hx, hr⟩ := (all_rule
    (D := universeRules.sub D (sizes.lift (@cwf.fst Γ (universeRules.el (universal.code D)))))
    (@cwf.snd Γ (universeRules.el (universal.code D))) ⟨γ, a⟩ n).mp hn j l
  refine ⟨_, Bounds.comp_mem hx app_kCode, ?_⟩
  erw [cast, lam_rule]
  exact fun _ _ _ ↦ ⟨x, by simp, hr⟩

theorem split_aux (D : Ty (cwf.ext Γ A)) (γ : Γ.Carrier)
    (x : (decode (sums.sigma A D) γ).Carrier) (n : ℕ)
    (hx : (decode (sums.sigma A D) γ).realises n x) :
    let p := (sums.split A D).toFun ⟨γ, x⟩
    (decode A p.1.1).realises n.unpair.1 p.1.2 ∧
    (decode D p.1).realises n.unpair.2 p.2 :=
  ((TypeObj.sigmaRealizerIso (A γ) (fun a ↦ D ⟨γ, a⟩)).realises_iff n x).mp hx

theorem split_cast {P : Ty Γ} (D : Ty (cwf.ext Γ A)) (e : P = sums.sigma A D)
    (γ : Γ.Carrier) (x : (decode P γ).Carrier) (n : ℕ)
    (hx : (decode P γ).realises n x) :
    let p := (cwf.comp (sums.split A D) (cwf.castExt e)).toFun ⟨γ, x⟩
    (decode A p.1.1).realises n.unpair.1 p.1.2 ∧
    (decode D p.1).realises n.unpair.2 p.2 := by
  subst P
  exact split_aux D γ x n hx

theorem forgetFirst (P Q : universeRules.Code Γ) :
    Computes (smallConstructors.forgetFirst functions P Q) (fun n ↦ n.unpair.2) :=
  abs fun γ x n h ↦ (cast _).mpr
    (split_cast _ (smallConstructors.el_sigma P (universeRules.sub Q cwf.fst)) γ x n h).2

theorem sub {t : Tm Γ A} {σ : cwf.Sub Δ Γ} {δ : Δ.Carrier} {n : ℕ} :
    Holds (cwf.tmSub t σ) δ n ↔ Holds t (σ.toFun δ) n := Iff.rfl

theorem pair {D : Ty (cwf.ext Γ A)} {a : Tm Γ A}
    {b : Tm Γ (cwf.tySub D (cwf.termSub a))} {γ : Γ.Carrier} {m n : ℕ}
    (ha : Holds a γ m) (hb : Holds b γ n) :
    Holds (sums.pair a b) γ (Nat.pair m n) :=
  (TypeObj.sigmaRealizerIso (A γ) (fun x ↦ D ⟨γ, x⟩)).inv_realises _ _
    (by simp only [Assembly.extend, Nat.unpair_pair]; exact ⟨ha, hb⟩)

theorem allSigma (P : universeRules.Code Γ)
    (Q : Family (cwf.ext Γ (universeRules.el P))) :
    Computes (Theory.Parametricity.allSigmaMap sizes functions smallConstructors
      universal universalSubstitution P Q) Bounds.AllSigma.distribute := by
  refine abs fun γ x n h ↦ ?_
  erw [cast, sub, cast, all_lam]
  intro i m
  obtain ⟨ha, hb⟩ := split_cast _ (smallConstructors.el_sigma P (universal.code Q)) γ x n h
  obtain ⟨y, hy, hv⟩ := (all_rule
    (D := universeRules.sub Q (sizes.lift (@cwf.fst _ (universeRules.el (universal.code Q)))))
    (@cwf.snd _ (universeRules.el (universal.code Q)))
    ((smallConstructors.sigmaSplit P (universal.code Q)).toFun ⟨γ, x⟩) n.unpair.2).mp hb i m
  exact ⟨_, Bounds.AllSigma.dist_mem (n := n) hy, (cast _).mpr
    ((cast _).mpr ((cast _).mpr (pair ((cast _).mpr ha)
      ((cast _).mpr ((cast _).mpr hv)))))⟩

end
end Realization
end LaarakkerOttenVanDenBerg2026.V2.Interpretation
