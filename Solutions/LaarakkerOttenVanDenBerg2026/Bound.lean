import Definitions.Def_LaarakkerOttenVanDenBerg2026_ModelRevision2

/-! # Countable bounds for the existential quantifier

For each small argument type there are only countably many triples consisting
of an argument and a pair of realizers. Select a witness for each relation
that ever holds. Their successors have countable supremum. This bounds all
generating relations at once, even for nonmonotone size families.
-/

namespace LaarakkerOttenVanDenBerg2026.V2
namespace Bounds

theorem countable_bound {ι : Type} [Countable ι] (f : ι → Omega1) :
    ∃ i : Omega1, ∀ a, (sizeSucc (f a)).val ≤ i.val :=
  ⟨⟨⨆ a, (sizeSucc (f a)).val,
      Ordinal.card_iSup_le Cardinal.mk_le_aleph0 (fun a ↦ (sizeSucc (f a)).property)⟩,
    fun a ↦ Ordinal.le_iSup (fun b ↦ (sizeSucc (f b)).val) a⟩

theorem small_countable (A : PER) : Countable A.Quotient :=
  Function.Surjective.countable
    (show Function.Surjective (fun n : {n // A.rel n n} ↦ A.classOf n n.property) from
      fun x ↦ (A.realised x).elim fun n h ↦ ⟨⟨n, h.choose⟩, h.choose_spec⟩)

theorem uniform_bound (A : PER) (B : A.Quotient → Omega1 → PER) :
    ∃ i : Omega1, ∀ (a : A.Quotient) (m n : ℕ),
      (∃ j, (B a j).rel m n) ↔
      ∃ j, (sizeSucc j).val ≤ i.val ∧ (B a j).rel m n := by
  let _ := small_countable A
  let R := {p : A.Quotient × ℕ × ℕ // ∃ j, (B p.1 j).rel p.2.1 p.2.2}
  obtain ⟨i, hi⟩ := countable_bound (fun p : R ↦ p.property.choose)
  exact ⟨i, fun a m n ↦ ⟨fun h ↦ ⟨h.choose, hi ⟨(a, m, n), h⟩, h.choose_spec⟩,
    fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩⟩

/-- A map on realizing numbers respects the reflected PER if it preserves
all pairs realizing one element, before any quotient is taken. -/
theorem lift_trunc {X : Assembly.{1}} {Y : PER} (f : ℕ → ℕ)
    (h : ∀ (x : X.Carrier) m n, X.realises m x → X.realises n x → Y.rel (f m) (f n))
    {m n : ℕ} (hmn : (truncatePER X).rel m n) : Y.rel (f m) (f n) := by
  obtain ⟨q, ⟨x, hx, hm⟩, ⟨y, hy, hn⟩⟩ := hmn
  have he := Quot.eq.mp (hx.trans hy.symm)
  clear hx hy
  induction he generalizing m n with
  | rel a b hab => exact hab.elim fun _ e ↦ Y.trans (h a _ _ hm e.1) (h b _ _ e.2 hn)
  | refl a => exact h a _ _ hm hn
  | symm _ _ _ ih => exact Y.symm (ih hn hm)
  | trans _ b _ _ _ ih jk => exact (X.realised b).elim fun _ hk ↦ Y.trans (ih hm hk) (jk hk hn)

theorem ex_intro {B : Omega1 → PER} {m n : ℕ} (j : Omega1)
    (h : (B j).rel m.unpair.2 n.unpair.2) : (sizeExistsPER B).rel m n :=
  let x := ULift.up ((B j).classOf _ ((B j).refl_left h))
  ⟨Quot.mk _ ⟨j, x⟩, ⟨⟨j, x⟩, rfl, trivial, (B j).realises_self _ _⟩,
    ⟨⟨j, x⟩, rfl, trivial, ((B j).realises_classOf_iff _).mpr ((B j).symm h)⟩⟩

def boundedEx (B : Omega1 → PER) (i : Omega1) : PER :=
  sizeExistsPER fun j ↦ smallSigmaPER (sizeLePER (sizeSucc j) i) (fun _ ↦ B j)

def insert (n : ℕ) := Nat.pair n.unpair.1 (Nat.pair 0 n.unpair.2)
def forget (n : ℕ) := Nat.pair n.unpair.1 n.unpair.2.unpair.2

theorem ex_cases {B : Omega1 → PER} {Y : PER} (f : ℕ → ℕ)
    (h : ∀ j (m n : ℕ), (B j).rel m.unpair.2 n.unpair.2 → Y.rel (f m) (f n))
    {m n : ℕ} (e : (sizeExistsPER B).rel m n) : Y.rel (f m) (f n) :=
  lift_trunc (X := Assembly.extend sizeAssembly (fun j ↦ perAssembly (B j))) f (fun x m n hm hn ↦ h x.1 m n ((B x.1).rel_of_realises hm.2 hn.2)) e

@[simp] theorem forget_insert (n : ℕ) : forget (insert n) = n := by
  simp [forget, insert]

theorem forget_map {B : Omega1 → PER} {i : Omega1} {m n : ℕ}
    (h : (boundedEx B i).rel m n) : (sizeExistsPER B).rel (forget m) (forget n) :=
  ex_cases (B := fun j ↦ smallSigmaPER (sizeLePER (sizeSucc j) i) (fun _ ↦ B j))
    forget (fun j a b e ↦ ex_intro j (by
      simpa only [forget, Nat.unpair_pair] using e.choose_spec.2.2)) h

private theorem replace_guard {j i : Omega1} {a : (sizeLePER j i).Quotient} {m : ℕ}
    (h : (sizeLePER j i).realises m a) (n : ℕ) : (sizeLePER j i).realises n a :=
  ⟨h.choose, (((sizeLePER j i).classOf_eq_iff (m := n) (n := m) h.choose h.choose).mpr h.choose).trans h.choose_spec⟩

private theorem restore {B : PER} {i j : Omega1} {m : ℕ}
    (h : (smallSigmaPER (sizeLePER j i) (fun _ ↦ B)).rel m m) :
    (smallSigmaPER (sizeLePER j i) (fun _ ↦ B)).rel (Nat.pair 0 m.unpair.2) m := by
  obtain ⟨a, ha, hb, hr⟩ := h
  exact ⟨a, replace_guard ha _, hb, by simpa only [Nat.unpair_pair] using hr⟩

theorem insert_forget {B : Omega1 → PER} {i : Omega1} {m : ℕ}
    (h : (boundedEx B i).rel m m) : (boundedEx B i).rel (insert (forget m)) m := by
  obtain ⟨_, ⟨⟨j, x⟩, _, _, hx⟩, _⟩ := h
  exact ex_intro (B := fun k ↦ smallSigmaPER (sizeLePER (sizeSucc k) i) (fun _ ↦ B k)) j
    (by simpa only [insert, forget, Nat.unpair_pair] using
      restore (B := B j) (i := i) (j := sizeSucc j) (m := m.unpair.2) hx.choose)

private theorem insert_rel {B : Omega1 → PER} {i j : Omega1} {m n : ℕ}
    (hj : (sizeSucc j).val ≤ i.val) (h : (B j).rel m.unpair.2 n.unpair.2) :
    (boundedEx B i).rel (insert m) (insert n) :=
  ex_intro (B := fun k ↦ smallSigmaPER (sizeLePER (sizeSucc k) i) (fun _ ↦ B k)) j
    (by simpa only [insert, Nat.unpair_pair] using
      (smallSigmaPER_pair_iff (sizeLePER (sizeSucc j) i) (fun _ ↦ B j)
        0 m.unpair.2 0 n.unpair.2).mpr ⟨hj, h⟩)

/-- One bound works for every argument and every related pair of
existential realizers. The computational translation does not use this bound. -/
theorem stabilize (A : PER) (B : A.Quotient → Omega1 → PER) :
    ∃ i : Omega1, ∀ (a : A.Quotient) (m n : ℕ),
      (sizeExistsPER (B a)).rel m n ↔ (boundedEx (B a) i).rel (insert m) (insert n) := by
  obtain ⟨i, hi⟩ := uniform_bound A B
  exact ⟨i, fun a m n ↦
    ⟨ex_cases insert (fun j x y h ↦ ((hi a _ _).mp ⟨j, h⟩).elim
      fun _ e ↦ insert_rel e.1 e.2),
      fun h ↦ by simpa only [forget_insert] using forget_map h⟩⟩

open Kleene

def insertCode : ℕ := pairCode fstCode (pairCode (constCode 0) sndCode)
def forgetCode : ℕ := pairCode fstCode (compCode sndCode sndCode)

theorem app_insert (n : ℕ) : app insertCode n = Part.some (insert n) := by
  simp [insertCode, insert]

theorem app_forget (n : ℕ) : app forgetCode n = Part.some (forget n) := by
  simp [forgetCode, forget]

def push (e : ℕ) := Nat.pair 0 (compCode insertCode e)
def pull (e : ℕ) := compCode forgetCode e.unpair.2

theorem push_computable : Computable push :=
  Computable.encode.comp ((Computable.const (0 : ℕ)).pair
    (compCode_computable.comp (Computable.const insertCode) Computable.id))

theorem pull_computable : Computable pull :=
  compCode_computable.comp (Computable.const forgetCode)
    (Computable.snd.comp Computable.unpair)

variable (A : PER) (B : A.Quotient → Omega1 → PER)

def piEx := smallPiPER A.realises (fun a ↦ sizeExistsPER (B a))
def exPi := sizeExistsPER (fun i ↦ smallPiPER A.realises (fun a ↦ boundedEx (B a) i))

theorem comp_mem {e m n : ℕ} (h : n ∈ app e m)
    {c : ℕ} {f : ℕ → ℕ} (hc : ∀ x, app c x = Part.some (f x)) :
    f n ∈ app (compCode c e) m := by
  rw [app_compCode]
  exact Part.mem_bind h (by rw [hc]; simp)

theorem push_rel {d e : ℕ} (h : (piEx A B).rel d e) :
    (exPi A B).rel (push d) (push e) := by
  obtain ⟨i, hi⟩ := stabilize A B
  refine ex_intro (B := fun j ↦ smallPiPER A.realises (fun a ↦ boundedEx (B a) j)) i ?_
  simp only [push, Nat.unpair_pair]
  exact fun a m n hm hn ↦
    let ⟨x, hx, y, hy, e⟩ := h a m n hm hn
    ⟨_, comp_mem hx app_insert, _, comp_mem hy app_insert, (hi a x y).mp e⟩

theorem pull_rel {d e : ℕ} (h : (exPi A B).rel d e) :
    (piEx A B).rel (pull d) (pull e) :=
  ex_cases (B := fun i ↦ smallPiPER A.realises (fun a ↦ boundedEx (B a) i)) pull
    (fun _ _ _ p a m n hm hn ↦
      let ⟨_, hx, _, hy, e⟩ := p a m n hm hn
      ⟨_, comp_mem hx app_forget, _, comp_mem hy app_forget, forget_map e⟩) h

theorem pull_push {d : ℕ} (h : (piEx A B).rel d d) :
    (piEx A B).rel (pull (push d)) d := by
  simp only [pull, push, Nat.unpair_pair]
  exact fun a m n hm hn ↦
    let ⟨x, hx, y, hy, e⟩ := h a m n hm hn
    ⟨_, comp_mem (comp_mem hx app_insert) app_forget, y, hy, by rw [forget_insert]; exact e⟩

theorem push_pull {d : ℕ} (h : (exPi A B).rel d d) :
    (exPi A B).rel (push (pull d)) d := by
  obtain ⟨_, ⟨⟨i, x⟩, _, _, hx⟩, _⟩ := h
  refine ex_intro (B := fun j ↦ smallPiPER A.realises (fun a ↦ boundedEx (B a) j)) i ?_
  simp only [push, pull, Nat.unpair_pair]
  exact fun a m n hm hn ↦
    let ⟨_, hu, v, hv, e⟩ := hx.choose a m n hm hn
    ⟨_, comp_mem (comp_mem hu app_forget) app_insert, v, hv,
      (boundedEx (B a) i).trans (insert_forget ((boundedEx (B a) i).refl_left e)) e⟩

namespace Maps

variable {R S : PER} (f : ℕ → ℕ)
  (h : ∀ {m n}, R.rel m n → S.rel (f m) (f n))

def map (a : R.Quotient) : S.Quotient :=
  Quotient.lift (fun n : {n // R.rel n n} ↦ S.classOf (f n.val) (h n.property))
    (fun _ _ e ↦ (S.classOf_eq_iff _ _).mpr (h e)) a

theorem realizes {a : R.Quotient} {n : ℕ} (e : R.realises n a) :
    S.realises (f n) (map f h a) := by
  obtain ⟨hn, rfl⟩ := e
  exact S.realises_self _ (h hn)

def hom (hf : Computable f) : PERHom R S where
  toFun := map f h
  tracked := (exists_index_of_computable hf).imp fun _ he _ n hn ↦
    ⟨f n, by rw [he]; simp, realizes f h hn⟩

theorem inverse (g : ℕ → ℕ) (k : ∀ {m n}, S.rel m n → R.rel (g m) (g n))
    (hf : Computable f) (hg : Computable g) (e : ∀ {n}, R.rel n n → R.rel (g (f n)) n) :
    PERHom.comp (hom f h hf) (hom g k hg) = PERHom.id R :=
  PERHom.ext fun x ↦ (R.realised x).elim fun _ hn ↦
    R.modest (realizes g k (realizes f h hn))
      (R.realises_of_rel (e (R.rel_of_realises hn hn)) hn)

end Maps

/-- K1 realizers for both directions are independent of the family and of
the countable ordinal chosen in the support argument. -/
def existsPiIso : CategoryTheory.Iso (piEx A B) (exPi A B) where
  hom := Maps.hom push (push_rel A B) push_computable
  inv := Maps.hom pull (pull_rel A B) pull_computable
  hom_inv_id := Maps.inverse push (push_rel A B) pull (pull_rel A B)
    push_computable pull_computable (pull_push A B)
  inv_hom_id := Maps.inverse pull (pull_rel A B) push (push_rel A B)
    pull_computable push_computable (push_pull A B)

end Bounds
end LaarakkerOttenVanDenBerg2026.V2
