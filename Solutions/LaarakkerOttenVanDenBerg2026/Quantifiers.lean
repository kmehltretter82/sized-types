import Solutions.LaarakkerOttenVanDenBerg2026.Bound

/-! # Realizer maps for the size-quantifier laws

The isomorphisms in this file concern PERs. Identifying their underlying
maps with the contextual arrows is a separate step.
-/

namespace LaarakkerOttenVanDenBerg2026.V2.Bounds
open Kleene
noncomputable section

namespace ExistsLt

variable (B : Omega1 → PER)
def twice := sizeExistsPER (boundedEx B)
def add (n : ℕ) := Nat.pair 0 (insert n)
def drop (n : ℕ) := forget n.unpair.2

private theorem pair_nat {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) :
    Computable (fun n ↦ Nat.pair (f n) (g n)) :=
  Computable.encode.comp (a.pair b)

private theorem left : Computable (fun n : ℕ ↦ n.unpair.1) :=
  Computable.fst.comp Computable.unpair

private theorem right : Computable (fun n : ℕ ↦ n.unpair.2) :=
  Computable.snd.comp Computable.unpair

theorem add_computable : Computable add :=
  pair_nat (Computable.const 0) (pair_nat left (pair_nat (Computable.const 0) right))

theorem drop_computable : Computable drop :=
  (pair_nat left (right.comp right)).comp right

theorem add_rel {m n : ℕ} (h : (sizeExistsPER B).rel m n) :
    (twice B).rel (add m) (add n) :=
  ex_cases add (fun j x y e ↦ ex_intro (B := boundedEx B) (sizeSucc j)
    (by simpa only [add, Nat.unpair_pair] using
      insert_rel (B := B) (j := j) (i := sizeSucc j) (m := x) (n := y) le_rfl e)) h

theorem drop_rel {m n : ℕ} (h : (twice B).rel m n) :
    (sizeExistsPER B).rel (drop m) (drop n) :=
  ex_cases (B := boundedEx B) drop (fun _ _ _ e ↦ forget_map e) h

theorem drop_add {m : ℕ} (h : (sizeExistsPER B).rel m m) :
    (sizeExistsPER B).rel (drop (add m)) m := by
  simpa only [drop, add, Nat.unpair_pair, forget_insert] using h

theorem add_drop {m : ℕ} (h : (twice B).rel m m) :
    (twice B).rel (add (drop m)) m := by
  obtain ⟨_, ⟨⟨j, x⟩, _, _, hx⟩, _⟩ := h
  exact ex_intro (B := boundedEx B) j (by
    simpa only [add, drop, Nat.unpair_pair] using
      insert_forget (B := B) (i := j) (m := m.unpair.2) hx.choose)

def iso : CategoryTheory.Iso (sizeExistsPER B) (twice B) where
  hom := Maps.hom add (add_rel B) add_computable
  inv := Maps.hom drop (drop_rel B) drop_computable
  hom_inv_id := Maps.inverse add (add_rel B) drop (drop_rel B)
    add_computable drop_computable (drop_add B)
  inv_hom_id := Maps.inverse drop (drop_rel B) add (add_rel B)
    drop_computable add_computable (add_drop B)

end ExistsLt

namespace AllLt

variable (B : Omega1 → PER)
def atSize (i j : Omega1) :=
  smallPiPER (sizeLePER (sizeSucc j) i).realises (fun _ ↦ B j)

def below (i : Omega1) := forallPER (atSize B i)
def twice := forallPER (below B)

def restrict (d : ℕ) := constCode (compCode kCode d)
def read (d : ℕ) :=
  applyCode (applyCode (applyCode (constCode d) (constCode 0)) idCode) (constCode 0)

theorem restrict_computable : Computable restrict :=
  constCode_computable.comp (compCode_computable.comp (Computable.const kCode) Computable.id)

theorem read_computable : Computable read :=
  applyCode_computable.comp (applyCode_computable.comp
    (applyCode_computable.comp constCode_computable (Computable.const _))
    (Computable.const _)) (Computable.const _)

theorem read_mem {d e f x n : ℕ} (he : e ∈ app d 0)
    (hf : f ∈ app e n) (hx : x ∈ app f 0) : x ∈ app (read d) n := by
  simp only [read, app_applyCode, app_constCode, app_idCode, Part.bind_some]
  exact Part.mem_bind (Part.mem_bind he hf) hx

theorem restrict_rel {d e : ℕ} (h : (forallPER B).rel d e) :
    (twice B).rel (restrict d) (restrict e) :=
  fun _ _ _ _ _ ↦ ⟨_, by simp [restrict], _, by simp [restrict],
    fun j m n _ _ ↦
      let ⟨_, hx, _, hy, e⟩ := h j m n trivial trivial
      ⟨_, comp_mem hx app_kCode, _, comp_mem hy app_kCode,
        fun _ _ _ _ _ ↦ ⟨_, by simp, _, by simp, e⟩⟩⟩

theorem read_rel {d e : ℕ} (h : (twice B).rel d e) :
    (forallPER B).rel (read d) (read e) :=
  fun j m n _ _ ↦
    let ⟨_, hp, _, hq, hpq⟩ := h (sizeSucc j) 0 0 trivial trivial
    let ⟨_, hf, _, hg, hfg⟩ := hpq j m n trivial trivial
    let R := sizeLePER (sizeSucc j) (sizeSucc j)
    let w := R.realises_self 0 (le_refl (sizeSucc j).val)
    let ⟨_, hx, _, hy, e⟩ := hfg _ 0 0 w w
    ⟨_, read_mem hp hf hx, _, read_mem hq hg hy, e⟩

theorem read_restrict {d : ℕ} (h : (forallPER B).rel d d) :
    (forallPER B).rel (read (restrict d)) d :=
  fun j m n _ _ ↦
    let ⟨x, hx, y, hy, e⟩ := h j m n trivial trivial
    ⟨x, read_mem (e := compCode kCode d) (by simp [restrict])
      (comp_mem hx app_kCode) (by simp), y, hy, e⟩

theorem restrict_read {d : ℕ} (h : (twice B).rel d d) :
    (twice B).rel (restrict (read d)) d := by
  intro i m n _ _
  obtain ⟨_, hp, q, hq, hpq⟩ := h i 0 n trivial trivial
  refine ⟨compCode kCode (read d), by simp [restrict], q, hq, fun j a b _ _ ↦ ?_⟩
  obtain ⟨_, hf, g, hg, hfg⟩ := hpq j a b trivial trivial
  obtain ⟨x, hx, _⟩ := read_rel B h j a a trivial trivial
  refine ⟨_, comp_mem hx app_kCode, g, hg, fun z r s hr hs ↦ ?_⟩
  obtain ⟨_, hu, v, hv, e⟩ := hfg z 0 s (replace_guard hr 0) hs
  exact ⟨_, by simp, v, hv, (Part.mem_unique (read_mem hp hf hu) hx) ▸ e⟩

def iso : CategoryTheory.Iso (forallPER B) (twice B) where
  hom := Maps.hom restrict (restrict_rel B) restrict_computable
  inv := Maps.hom read (read_rel B) read_computable
  hom_inv_id := Maps.inverse restrict (restrict_rel B) read (read_rel B)
    restrict_computable read_computable (read_restrict B)
  inv_hom_id := Maps.inverse read (read_rel B) restrict (restrict_rel B)
    read_computable restrict_computable (restrict_read B)

end AllLt

namespace AllSigma

variable (A : PER) (B : A.Quotient → Omega1 → PER)
def sigmaAll := smallSigmaPER A (fun a ↦ forallPER (B a))
def allSigma := forallPER (fun i ↦ smallSigmaPER A (fun a ↦ B a i))

def distribute (n : ℕ) := pairCode (constCode n.unpair.1) n.unpair.2
open Classical in
def value (p : Part ℕ) := if h : p.Dom then p.get h else 0

theorem value_of_mem {x : ℕ} {p : Part ℕ} (h : x ∈ p) : value p = x := by
  rw [Part.eq_some_iff.mpr h, value, dif_pos (show (Part.some x).Dom from trivial)]
  rfl

def collect (d : ℕ) :=
  Nat.pair (value (app d 0)).unpair.1 (compCode sndCode d)

theorem distribute_computable : Computable distribute :=
  pairCode_computable.comp (constCode_computable.comp (Computable.fst.comp Computable.unpair))
    (Computable.snd.comp Computable.unpair)

theorem dist_mem {n x k : ℕ} (h : x ∈ app n.unpair.2 k) :
    Nat.pair n.unpair.1 x ∈ app (distribute n) k := by
  simp only [distribute, app_pairCode, app_constCode, Part.bind_some]
  exact Part.mem_map _ h

theorem distribute_rel {m n : ℕ} (h : (sigmaAll A B).rel m n) :
    (allSigma A B).rel (distribute m) (distribute n) :=
  fun i r s _ _ ↦
    let ⟨a, ha, hb, e⟩ := h
    let ⟨x, hx, y, hy, hxy⟩ := e i r s trivial trivial
    ⟨_, dist_mem (n := m) hx, _, dist_mem (n := n) hy, by
      simp only [smallSigmaPER, Nat.unpair_pair]
      exact ⟨a, ha, hb, hxy⟩⟩

theorem collect_fst {d x : ℕ} (h : x ∈ app d 0) :
    (collect d).unpair.1 = x.unpair.1 := by
  simp only [collect, Nat.unpair_pair, value_of_mem h]

theorem collect_snd (d : ℕ) : (collect d).unpair.2 = compCode sndCode d := by
  simp only [collect, Nat.unpair_pair]

theorem collect_rel {d e : ℕ} (h : (allSigma A B).rel d e) :
    (sigmaAll A B).rel (collect d) (collect e) := by
  obtain ⟨x, hx, y, hy, a, ha, hb, _⟩ := h sizeZero 0 0 trivial trivial
  refine ⟨a, by rw [collect_fst hx]; exact ha, by rw [collect_fst hy]; exact hb, ?_⟩
  rw [collect_snd, collect_snd]
  intro i r s _ _
  obtain ⟨u, hu, v, hv, b, _, hvb, hrel⟩ := h i r s trivial trivial
  obtain ⟨x', hx', v', hv', c, hc, hvc, _⟩ := h i 0 s trivial trivial
  have hba := (A.modest hvb (Part.mem_unique hv' hv ▸ hvc)).trans
    (A.modest (Part.mem_unique hx' hx ▸ hc) ha)
  exact ⟨_, comp_mem hu app_sndCode, _, comp_mem hv app_sndCode, hba ▸ hrel⟩

theorem collect_distribute {n : ℕ} (h : (sigmaAll A B).rel n n) :
    (sigmaAll A B).rel (collect (distribute n)) n := by
  obtain ⟨a, ha, hb, e⟩ := h
  obtain ⟨_, hx, _⟩ := e sizeZero 0 0 trivial trivial
  refine ⟨a, by rw [collect_fst (dist_mem (n := n) hx), Nat.unpair_pair]; exact ha, hb, ?_⟩
  rw [collect_snd]
  exact fun i r s _ _ ↦
    let ⟨_, hu, v, hv, huv⟩ := e i r s trivial trivial
    ⟨_, comp_mem (dist_mem (n := n) hu) app_sndCode, v, hv, by rw [Nat.unpair_pair]; exact huv⟩

theorem distribute_collect {d : ℕ} (h : (allSigma A B).rel d d) :
    (allSigma A B).rel (distribute (collect d)) d := by
  intro i r s _ _
  obtain ⟨x, hx, y, hy, a, ha, hb, e⟩ := h i r s trivial trivial
  obtain ⟨z, hz, y', hy', b, hz', hb', _⟩ := h i 0 s trivial trivial
  have hba := A.modest (Part.mem_unique hy' hy ▸ hb') hb
  have hr : x.unpair.2 ∈ app (collect d).unpair.2 r := by
    rw [collect_snd]
    exact comp_mem hx app_sndCode
  refine ⟨_, dist_mem hr, y, hy, a, ?_, hb, ?_⟩
  · rw [Nat.unpair_pair, collect_fst hz, ← hba]
    exact hz'
  · rw [Nat.unpair_pair]
    exact e

/-- The selected value is used only on supported indices. Calling the
program at zero there always terminates. -/
theorem collect_track :
    ∃ c, ∀ (A : PER) (B : A.Quotient → Omega1 → PER) d, (allSigma A B).rel d d → collect d ∈ app c d := by
  obtain ⟨k, hk⟩ := exists_index_of_computable
    (compCode_computable.comp (Computable.const sndCode) Computable.id)
  refine ⟨pairCode (compCode fstCode (applyCode idCode (constCode 0))) k, ?_⟩
  intro A B d h
  obtain ⟨x, hx, _⟩ := h sizeZero 0 0 trivial trivial
  simp [collect, value, Part.eq_some_iff.mpr hx, hk]

def back : PERHom (allSigma A B) (sigmaAll A B) where
  toFun := Maps.map collect (collect_rel A B)
  tracked := collect_track.imp fun _ hc _ n hn ↦
    ⟨_, hc A B n ((allSigma A B).rel_of_realises hn hn), Maps.realizes _ (collect_rel A B) hn⟩

def iso : CategoryTheory.Iso (sigmaAll A B) (allSigma A B) where
  hom := Maps.hom distribute (distribute_rel A B) distribute_computable
  inv := back A B
  hom_inv_id := PERHom.ext fun x ↦ ((sigmaAll A B).realised x).elim fun _ hn ↦
    (sigmaAll A B).modest
      (Maps.realizes _ (collect_rel A B) (Maps.realizes _ (distribute_rel A B) hn))
      ((sigmaAll A B).realises_of_rel
        (collect_distribute A B ((sigmaAll A B).rel_of_realises hn hn)) hn)
  inv_hom_id := PERHom.ext fun x ↦ ((allSigma A B).realised x).elim fun _ hn ↦
    (allSigma A B).modest
      (Maps.realizes _ (distribute_rel A B) (Maps.realizes _ (collect_rel A B) hn))
      ((allSigma A B).realises_of_rel
        (distribute_collect A B ((allSigma A B).rel_of_realises hn hn)) hn)

end AllSigma
end
end LaarakkerOttenVanDenBerg2026.V2.Bounds
