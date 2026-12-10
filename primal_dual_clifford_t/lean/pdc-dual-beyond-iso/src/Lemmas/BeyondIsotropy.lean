import Lemmas.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Finset.Powerset

section BeyondIsotropy

universe u

open Matrix
open scoped Classical

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0
lemma boolToZ2_false : boolToZ2 false = 0 := rfl
lemma boolToZ2_true : boolToZ2 true = 1 := rfl
lemma boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by cases a <;> cases b <;> decide
lemma boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by cases a <;> cases b <;> decide
lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide
lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl
lemma zmod2_eq_one_of_ne_zero (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

lemma boolToZ2_foldl_xor (l : List Nat) (f : Nat → Bool) (init : Bool) :
    boolToZ2 (l.foldl (fun acc x => xor acc (f x)) init) =
      boolToZ2 init + ∑ t : Fin l.length, boolToZ2 (f l[t]) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, boolToZ2_xor, List.length_cons, Fin.sum_univ_succ, add_assoc]
    rfl

lemma boolToZ2_symTensorAt (cols : List Nat) (u v w : Nat) :
    boolToZ2 (symTensorAt cols u v w) =
      ∑ t : Fin cols.length,
        boolToZ2 (bitAt cols[t] u) * boolToZ2 (bitAt cols[t] v) * boolToZ2 (bitAt cols[t] w) := by
  unfold symTensorAt
  rw [boolToZ2_foldl_xor]
  simp only [boolToZ2_false, zero_add, boolToZ2_and]

lemma symTensorAt_comm12 (cols : List Nat) (u v w : Nat) :
    symTensorAt cols u v w = symTensorAt cols v u w := by
  unfold symTensorAt
  have h : ∀ init, cols.foldl (fun acc x => xor acc (bitAt x u && bitAt x v && bitAt x w)) init =
                   cols.foldl (fun acc x => xor acc (bitAt x v && bitAt x u && bitAt x w)) init := by
    induction cols with
    | nil => intro _; rfl
    | cons c cs ih => intro init; simp only [List.foldl_cons, Bool.and_comm (bitAt c u) (bitAt c v)]; exact ih _
  exact h false

lemma symTensorAt_comm23 (cols : List Nat) (u v w : Nat) :
    symTensorAt cols u v w = symTensorAt cols u w v := by
  unfold symTensorAt
  have h : ∀ init, cols.foldl (fun acc x => xor acc (bitAt x u && bitAt x v && bitAt x w)) init =
                   cols.foldl (fun acc x => xor acc (bitAt x u && bitAt x w && bitAt x v)) init := by
    induction cols with
    | nil => intro _; rfl
    | cons c cs ih =>
      intro init
      have hc : (bitAt c u && bitAt c v && bitAt c w) = (bitAt c u && bitAt c w && bitAt c v) := by
        cases bitAt c u <;> cases bitAt c v <;> cases bitAt c w <;> rfl
      simp only [List.foldl_cons, hc]
      exact ih _
  exact h false

def ind2 (x : ZMod 2) : Nat := if x = 0 then 0 else 1
def wt {ι : Type*} [Fintype ι] (v : ι → ZMod 2) : Nat := ∑ i : ι, ind2 (v i)

lemma ind2_add_le (a b : ZMod 2) : ind2 (a + b) ≤ ind2 a + ind2 b := by fin_cases a <;> fin_cases b <;> decide
lemma ind2_cast (a : ZMod 2) : (ind2 a : ZMod 2) = a := by fin_cases a <;> rfl
lemma ind2_outside_eq (a b : ZMod 2) : ind2 a + ind2 (a + b) = 2 * (if b = 0 then ind2 a else 0) + ind2 b := by fin_cases a <;> fin_cases b <;> decide
lemma ind2_outside_cast (a b : ZMod 2) : (if b = 0 then (ind2 a : ZMod 2) else 0) = a + a * b := by fin_cases a <;> fin_cases b <;> rfl
lemma ind2_le_one (a : ZMod 2) : ind2 a ≤ 1 := by fin_cases a <;> decide

lemma wt_eq_card_filter {ι : Type*} [Fintype ι] (v : ι → ZMod 2) :
    wt v = (Finset.univ.filter fun i => v i ≠ 0).card := by
  unfold wt ind2; rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => by by_cases h : v i = 0 <;> simp [h]

lemma wt_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ZMod 2) : wt v = 0 ↔ v = 0 := by
  rw [wt_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; ext i; exact not_not.mp (h (Finset.mem_univ i))
  · intro h i _; simp [h]

lemma wt_add_le {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) : wt (u + v) ≤ wt u + wt v := by
  unfold wt; rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ => ind2_add_le (u i) (v i)

lemma wt_cast_zmod2 {ι : Type*} [Fintype ι] (v : ι → ZMod 2) : (wt v : ZMod 2) = ∑ i : ι, v i := by
  unfold wt; push_cast; refine Finset.sum_congr rfl fun i _ => ind2_cast (v i)

lemma even_of_zmod2_eq_zero (n : Nat) (h : (n : ZMod 2) = 0) : Even n := by
  rcases Nat.even_or_odd n with he | ⟨k, rfl⟩
  · exact he
  · exfalso
    have : ((2 * k + 1 : Nat) : ZMod 2) = 1 := by
      push_cast; rw [show (2 : ZMod 2) = 0 by decide]; simp
    rw [this] at h; exact one_ne_zero h

lemma wt_le_card {ι : Type*} [Fintype ι] (v : ι → ZMod 2) : wt v ≤ Fintype.card ι := by
  rw [wt_eq_card_filter]; exact Finset.card_filter_le _ _

lemma card_ball_eq {ι : Type*} [Fintype ι] (t : Nat) :
    Fintype.card {e : ι → ZMod 2 // wt e ≤ t} =
      ∑ i ∈ Finset.range (t + 1), (Fintype.card ι).choose i := by
  let B : Finset (Finset ι) :=
    (Finset.range (t + 1)).biUnion (fun i => Finset.powersetCard i (Finset.univ : Finset ι))
  have hB_card : B.card = ∑ i ∈ Finset.range (t + 1), (Fintype.card ι).choose i := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.card_powersetCard, Finset.card_univ]
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun s hi hj => by
        rw [Finset.mem_powersetCard] at hi hj; exact hij (hi.2.symm.trans hj.2)
  rw [← hB_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun e => ⟨Finset.univ.filter (fun i => e.val i ≠ 0), by
        simp only [B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
        refine ⟨(Finset.univ.filter (fun i => e.val i ≠ 0)).card, ?_, Finset.subset_univ _, rfl⟩
        have := e.property; rw [wt_eq_card_filter] at this; omega⟩
      invFun := fun s => ⟨fun i => if i ∈ s.val then 1 else 0, by
        have hs := s.property
        simp only [B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard] at hs
        rcases hs with ⟨i, hi, _, hcard⟩
        rw [wt_eq_card_filter]
        have hflt : Finset.univ.filter (fun j => (if j ∈ s.val then (1 : ZMod 2) else 0) ≠ 0) = s.val := by
          ext j; simp
        rw [hflt, hcard]; omega⟩
      left_inv := fun e => by
        ext i; dsimp
        by_cases h : e.val i = 0
        · simp [h]
        · have h1 := zmod2_eq_one_of_ne_zero (e.val i) h; simp [h1]
      right_inv := fun s => by ext i; simp }

theorem hamming_sphere_packing {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (t : Nat)
    (hd : ∀ c ∈ C, c ≠ 0 → 2 * t + 1 ≤ wt c) :
    2 ^ Module.finrank (ZMod 2) C * (∑ i ∈ Finset.range (t + 1), (Fintype.card ι).choose i) ≤
      2 ^ Fintype.card ι := by
  let f : C × {e : ι → ZMod 2 // wt e ≤ t} → (ι → ZMod 2) := fun p => p.1.val + p.2.val
  have hf : Function.Injective f := by
    rintro ⟨⟨c1, hc1⟩, ⟨e1, he1⟩⟩ ⟨⟨c2, hc2⟩, ⟨e2, he2⟩⟩ hEq
    dsimp [f] at hEq
    have hdiff : c1 + c2 = e1 + e2 := by
      ext i
      have h1 : c1 i + e1 i = c2 i + e2 i := congrFun hEq i
      have h2 := congrArg (· + (c2 i + e1 i)) h1
      have ha : (c1 i + e1 i) + (c2 i + e1 i) = c1 i + c2 i := by
        calc (c1 i + e1 i) + (c2 i + e1 i) = (c1 i + c2 i) + (e1 i + e1 i) := by ring
          _ = c1 i + c2 i := by rw [zmod2_add_self, add_zero]
      have hb : (c2 i + e2 i) + (c2 i + e1 i) = e1 i + e2 i := by
        calc (c2 i + e2 i) + (c2 i + e1 i) = (e1 i + e2 i) + (c2 i + c2 i) := by ring
          _ = e1 i + e2 i := by rw [zmod2_add_self, add_zero]
      rw [ha, hb] at h2; exact h2
    have hmem : c1 + c2 ∈ C := C.add_mem hc1 hc2
    have hwt : wt (c1 + c2) ≤ 2 * t := by rw [hdiff]; have := wt_add_le e1 e2; omega
    have hcz : c1 + c2 = 0 := by by_contra hne; have := hd (c1 + c2) hmem hne; omega
    have hc_eq : c1 = c2 := by
      ext i; have h1 : c1 i + c2 i = 0 := congrFun hcz i
      have h2 := congrArg (· + c2 i) h1; simpa [add_assoc, zmod2_add_self] using h2
    subst hc_eq
    have he_eq : e1 = e2 := by
      ext i; have h1 : c1 i + e1 i = c1 i + e2 i := congrFun hEq i
      have h2 := congrArg (· + c1 i) h1
      have ha : c1 i + e1 i + c1 i = e1 i := by
        calc c1 i + e1 i + c1 i = e1 i + (c1 i + c1 i) := by ring
          _ = e1 i := by rw [zmod2_add_self, add_zero]
      have hb : c1 i + e2 i + c1 i = e2 i := by
        calc c1 i + e2 i + c1 i = e2 i + (c1 i + c1 i) := by ring
          _ = e2 i := by rw [zmod2_add_self, add_zero]
      rw [ha, hb] at h2; exact h2
    subst he_eq; rfl
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, card_ball_eq, Fintype.card_fun, ZMod.card] at hcard
  have hC : Fintype.card C = 2 ^ Module.finrank (ZMod 2) C := by
    have := Module.card_eq_pow_finrank (K := ZMod 2) (V := C); simpa [ZMod.card] using this
  rw [hC] at hcard; exact hcard

theorem hamming_sphere_packing_even {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (t : Nat)
    (hne_i : 0 < Fintype.card ι)
    (hd : ∀ c ∈ C, c ≠ 0 → 2 * t + 2 ≤ wt c) :
    2 ^ Module.finrank (ZMod 2) C * (∑ i ∈ Finset.range (t + 1), (Fintype.card ι - 1).choose i) ≤
      2 ^ (Fintype.card ι - 1) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp hne_i
  obtain ⟨i₀⟩ := hne
  let ι' := {i : ι // i ≠ i₀}
  let res : (ι → ZMod 2) →ₗ[ZMod 2] (ι' → ZMod 2) :=
    { toFun := fun v j => v j.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hwt_drop : ∀ v : ι → ZMod 2, wt v = wt (res v) + ind2 (v i₀) := by
    intro v; unfold wt res; simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hsplit : ∑ i : ι, ind2 (v i) =
        (∑ i ∈ Finset.univ.filter (fun i => i ≠ i₀), ind2 (v i)) + ind2 (v i₀) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
      congr 1; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext i; simp [Finset.mem_erase]
    rw [hsplit]; congr 1
    exact (Finset.sum_subtype (Finset.univ.filter (fun i => i ≠ i₀))
      (p := fun i => i ≠ i₀) (fun i => by simp) (fun i => ind2 (v i)))
  let C' := C.map res
  have hker : LinearMap.ker (res.domRestrict C) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro ⟨c, hc⟩ hmem; rw [LinearMap.mem_ker] at hmem
    have hres0 : res c = 0 := hmem
    have hwc : wt c ≤ 1 := by
      rw [hwt_drop c, hres0, (wt_eq_zero_iff 0).mpr rfl, zero_add]; exact ind2_le_one (c i₀)
    have hc0 : c = 0 := by by_contra hne; have := hd c hc hne; omega
    exact Subtype.ext hc0
  have hfin : Module.finrank (ZMod 2) C' = Module.finrank (ZMod 2) C := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (res.domRestrict C)
    rw [hker, finrank_bot, add_zero] at h1
    have hrng : LinearMap.range (res.domRestrict C) = C' := by ext y; simp [C', Submodule.mem_map]
    rw [← hrng, h1]
  have hd' : ∀ y ∈ C', y ≠ 0 → 2 * t + 1 ≤ wt y := by
    rintro y ⟨c, hc, rfl⟩ hy
    have hcne : c ≠ 0 := fun h => hy (by simp [h])
    have hwc := hd c hc hcne; have hdrop := hwt_drop c; have hle1 := ind2_le_one (c i₀); omega
  have hcard' : Fintype.card ι' = Fintype.card ι - 1 := by
    have := Fintype.card_subtype_compl (fun i : ι => i = i₀)
    simp only [Fintype.card_unique] at this; exact this
  have hsp := hamming_sphere_packing C' t hd'
  rwa [hfin, hcard'] at hsp

theorem exists_residual_code {ι : Type u} [Fintype ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2))
    (hk : 1 ≤ Module.finrank (ZMod 2) C)
    (d : Nat) (hd : ∀ c ∈ C, c ≠ 0 → d ≤ wt c) :
    ∃ (w₀ : Nat) (ι' : Type u) (_ : Fintype ι')
      (C' : Submodule (ZMod 2) (ι' → ZMod 2)),
      d ≤ w₀ ∧ w₀ ≤ Fintype.card ι ∧
      (∃ c₀ ∈ C, c₀ ≠ 0 ∧ wt c₀ = w₀) ∧
      Fintype.card ι' = Fintype.card ι - w₀ ∧
      Module.finrank (ZMod 2) C' = Module.finrank (ZMod 2) C - 1 ∧
      (∀ y ∈ C', y ≠ 0 → w₀ ≤ 2 * wt y) ∧
      ((∀ u ∈ C, ∀ v ∈ C, ∑ i : ι, u i * v i = 0) → ∀ y ∈ C', Even (wt y)) := by
  let Snz : Finset C := Finset.univ.filter fun c : C => c.val ≠ 0
  have hSnz_ne : Snz.Nonempty := by
    have hcard : Fintype.card C = 2 ^ Module.finrank (ZMod 2) C := by
      have := Module.card_eq_pow_finrank (K := ZMod 2) (V := C); simpa [ZMod.card] using this
    have hge2 : 2 ≤ Fintype.card C := by
      rw [hcard]; calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Module.finrank (ZMod 2) C := Nat.pow_le_pow_right (by omega) hk
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ c : C, c = 0 := by
      intro c; by_contra hne
      have hmem : c ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ c, fun h => hne (Subtype.ext h)⟩
      rw [hemp] at hmem; exact Finset.notMem_empty c hmem
    have hle1 : Fintype.card C ≤ 1 := by
      have hsub : (Finset.univ : Finset C) ⊆ {0} := fun c _ => by simp [hall c]
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := Finset.exists_min_image Snz (fun c : C => wt c.val) hSnz_ne
  have hc₀_ne : c₀.val ≠ 0 := (Finset.mem_filter.mp hc₀_mem).2
  let w₀ := wt c₀.val
  have hw₀_pos : 0 < w₀ := Nat.pos_iff_ne_zero.mpr (fun h0 => hc₀_ne ((wt_eq_zero_iff _).mp h0))
  let ι' : Type u := {i : ι // c₀.val i = 0}
  let res : (ι → ZMod 2) →ₗ[ZMod 2] (ι' → ZMod 2) :=
    { toFun := fun v j => v j.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let C' := C.map res
  have hwt_res : ∀ v : ι → ZMod 2, wt (res v) = ∑ i : ι, if c₀.val i = 0 then ind2 (v i) else 0 := by
    intro v; unfold wt res; simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun i => c₀.val i = 0)
      (p := fun i => c₀.val i = 0) (fun i => by simp) (fun i => ind2 (v i))).symm
  have hwt_id : ∀ v : ι → ZMod 2, wt v + wt (v + c₀.val) = 2 * wt (res v) + w₀ := by
    intro v; rw [hwt_res v]; dsimp only [w₀]; unfold wt
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ind2_outside_eq (v i) (c₀.val i)
  have hmin : ∀ c ∈ C, c ≠ 0 → w₀ ≤ wt c := by
    intro c hc hne; exact hc₀_min ⟨c, hc⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  have hker_card : Fintype.card (LinearMap.ker (res.domRestrict C)) = 2 := by
    have hpair : ∀ x : LinearMap.ker (res.domRestrict C), x.val = 0 ∨ x.val = c₀ := by
      intro ⟨x, hx⟩; rw [LinearMap.mem_ker] at hx; have hrx : res x.val = 0 := hx
      by_cases hx0 : x.val = 0
      · left; exact Subtype.ext hx0
      · by_cases hxc : x.val = c₀.val
        · right; exact Subtype.ext hxc
        · exfalso
          have hadd_ne : x.val + c₀.val ≠ 0 := by
            intro hsum; apply hxc; ext i
            have hi : x.val i + c₀.val i = 0 := congrFun hsum i
            have h2 := congrArg (· + c₀.val i) hi; simpa [add_assoc, zmod2_add_self] using h2
          have h1 := hmin x.val x.property hx0
          have h2 := hmin (x.val + c₀.val) (C.add_mem x.property c₀.property) hadd_ne
          have hid := hwt_id x.val; rw [hrx, (wt_eq_zero_iff 0).mpr rfl] at hid; omega
    have hc₀_ker : c₀ ∈ LinearMap.ker (res.domRestrict C) := by
      rw [LinearMap.mem_ker]; ext ⟨i, hi⟩; exact hi
    let zeroK : LinearMap.ker (res.domRestrict C) := ⟨0, Submodule.zero_mem _⟩
    let c0K : LinearMap.ker (res.domRestrict C) := ⟨c₀, hc₀_ker⟩
    have hneK : zeroK ≠ c0K := fun h => hc₀_ne (congrArg (fun z => z.val.val) h.symm)
    have huniv : (Finset.univ : Finset (LinearMap.ker (res.domRestrict C))) = {zeroK, c0K} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hpair x with h0 | hc
      · left; exact Subtype.ext h0
      · right; exact Subtype.ext hc
    change (Finset.univ : Finset (LinearMap.ker (res.domRestrict C))).card = 2
    rw [huniv, Finset.card_pair hneK]
  have hker_fin : Module.finrank (ZMod 2) (LinearMap.ker (res.domRestrict C)) = 1 := by
    have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (res.domRestrict C))
    rw [ZMod.card, hker_card] at hpow
    have h21 : 2 ^ 1 = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker (res.domRestrict C)) := by simpa using hpow
    exact (Nat.pow_right_injective (by omega : 1 < 2) h21).symm
  have hfin : Module.finrank (ZMod 2) C' = Module.finrank (ZMod 2) C - 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (res.domRestrict C)
    have hrng : LinearMap.range (res.domRestrict C) = C' := by ext y; simp [C', Submodule.mem_map]
    rw [hrng, hker_fin] at h1; omega
  have hcard' : Fintype.card ι' = Fintype.card ι - w₀ := by
    dsimp only [ι']
    have hcompl := Fintype.card_subtype_compl (fun i : ι => c₀.val i = 0)
    have hne_card : Fintype.card {i : ι // ¬ c₀.val i = 0} = w₀ := by
      rw [Fintype.card_subtype, ← wt_eq_card_filter]
    omega
  refine ⟨w₀, ι', inferInstance, C', hd c₀.val c₀.property hc₀_ne,
    wt_le_card c₀.val, ⟨c₀.val, c₀.property, hc₀_ne, rfl⟩, hcard', hfin, ?_, ?_⟩
  · rintro y ⟨c, hc, rfl⟩ hy
    have hc_ne : c ≠ 0 := fun h => hy (by simp [h])
    have hc_ne_c0 : c ≠ c₀.val := by intro h; subst h; apply hy; ext ⟨i, hi⟩; exact hi
    have hadd_ne : c + c₀.val ≠ 0 := by
      intro hsum; apply hc_ne_c0; ext i
      have hi : c i + c₀.val i = 0 := congrFun hsum i
      have h2 := congrArg (· + c₀.val i) hi; simpa [add_assoc, zmod2_add_self] using h2
    have h1 := hmin c hc hc_ne
    have h2 := hmin (c + c₀.val) (C.add_mem hc c₀.property) hadd_ne
    have hid := hwt_id c; omega
  · intro hso y hy; rcases hy with ⟨c, hc, rfl⟩
    apply even_of_zmod2_eq_zero; rw [hwt_res c]; push_cast
    have hsum : (∑ i : ι, (if c₀.val i = 0 then (ind2 (c i) : ZMod 2) else 0)) =
        (∑ i : ι, c i) + (∑ i : ι, c i * c₀.val i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ind2_outside_cast (c i) (c₀.val i)
    rw [hsum, hso c hc c₀.val c₀.property, add_zero]
    have hcc := hso c hc c hc
    have hsq : ∑ i : ι, c i = ∑ i : ι, c i * c i :=
      Finset.sum_congr rfl fun i _ => (zmod2_mul_self _).symm
    rw [hsq, hcc]

def hammingOk (n k d : Nat) : Bool :=
  if d == 0 then true
  else if d % 2 == 1 then
    let t := d / 2
    2 ^ k * ((List.range (t + 1)).foldl (fun acc i => acc + n.choose i) 0) ≤ 2 ^ n
  else
    1 ≤ n &&
    let t := (d - 2) / 2
    2 ^ k * ((List.range (t + 1)).foldl (fun acc i => acc + (n - 1).choose i) 0) ≤ 2 ^ (n - 1)

lemma foldl_choose_eq (n m : Nat) :
    (List.range m).foldl (fun acc i => acc + n.choose i) 0 = ∑ i ∈ Finset.range m, n.choose i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]

lemma hammingOk_of_code {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2)) (hk : 1 ≤ Module.finrank (ZMod 2) C) (d : Nat)
    (hd : ∀ c ∈ C, c ≠ 0 → d ≤ wt c) :
    hammingOk (Fintype.card ι) (Module.finrank (ZMod 2) C) d = true := by
  unfold hammingOk
  by_cases hd0 : d = 0
  · simp [hd0]
  · simp only [beq_iff_eq, hd0, ↓reduceIte]
    by_cases hodd : d % 2 = 1
    · simp only [hodd, ↓reduceIte, decide_eq_true_eq]; rw [foldl_choose_eq]
      apply hamming_sphere_packing C (d / 2); intro c hc hne; have := hd c hc hne; omega
    · simp only [hodd, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      have hne_i : 1 ≤ Fintype.card ι := by
        by_contra h0; have hc0 : Fintype.card ι = 0 := by omega
        have hle : Module.finrank (ZMod 2) C ≤ Module.finrank (ZMod 2) (ι → ZMod 2) := Submodule.finrank_le C
        rw [Module.finrank_pi, hc0] at hle; omega
      refine ⟨hne_i, ?_⟩; rw [foldl_choose_eq]
      apply hamming_sphere_packing_even C ((d - 2) / 2) (by omega); intro c hc hne; have := hd c hc hne; omega

def checkRes1Fail (n k d : Nat) : Bool :=
  (List.range (n + 1)).all fun w =>
    if w < d || w % 2 == 1 then true
    else !hammingOk (n - w) (k - 1) (2 * ((w + 3) / 4))

def checkRes2Fail (n1 k1 d1 : Nat) : Bool :=
  (List.range (n1 + 1)).all fun w1 =>
    if w1 < d1 || w1 % 2 == 1 then true
    else !hammingOk (n1 - w1) (k1 - 1) ((w1 + 1) / 2)

theorem gf2p4_code_ge_30 {ι : Type u} [Fintype ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2))
    (hk : Module.finrank (ZMod 2) C = 12)
    (hso : ∀ u ∈ C, ∀ v ∈ C, ∑ i : ι, u i * v i = 0)
    (hd : ∀ c ∈ C, c ≠ 0 → 10 ≤ wt c) :
    30 ≤ Fintype.card ι := by
  by_contra hlt
  have h1 : ∀ n ≤ 29, checkRes1Fail n 12 10 = true := by decide +kernel
  have hchk := h1 (Fintype.card ι) (by omega)
  obtain ⟨w₀, ι', _, C', hw_ge, hw_le, ⟨c₀, hc₀, _, hwt0⟩, hcard', hfin', hmin', heven'⟩ :=
    exists_residual_code C (by omega) 10 hd
  have hw_even : Even w₀ := by
    rw [← hwt0]; apply even_of_zmod2_eq_zero; rw [wt_cast_zmod2]
    have hsq : ∑ i : ι, c₀ i = ∑ i : ι, c₀ i * c₀ i := Finset.sum_congr rfl fun i _ => (zmod2_mul_self _).symm
    rw [hsq, hso c₀ hc₀ c₀ hc₀]
  have hd1 : ∀ y ∈ C', y ≠ 0 → 2 * ((w₀ + 3) / 4) ≤ wt y := by
    intro y hy hne; have h2 := hmin' y hy hne; rcases heven' hso y hy with ⟨m, hm⟩; omega
  have hok := hammingOk_of_code C' (by omega) (2 * ((w₀ + 3) / 4)) hd1
  rw [hcard', hfin', hk] at hok
  unfold checkRes1Fail at hchk; simp only [List.all_eq_true, List.mem_range] at hchk
  have hfail := hchk w₀ (by omega)
  have hmod0 : w₀ % 2 = 0 := by rcases hw_even with ⟨k, rfl⟩; omega
  have hnotlt : ¬ (w₀ < 10) := by omega
  simp [hnotlt, hmod0] at hfail
  rw [hfail] at hok; exact Bool.noConfusion hok

theorem gf2p5_code_ge_36 {ι : Type u} [Fintype ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2))
    (hk : Module.finrank (ZMod 2) C = 15)
    (hso : ∀ u ∈ C, ∀ v ∈ C, ∑ i : ι, u i * v i = 0)
    (hd : ∀ c ∈ C, c ≠ 0 → 12 ≤ wt c) :
    36 ≤ Fintype.card ι := by
  by_contra hlt
  by_cases h34 : Fintype.card ι ≤ 34
  · have hdir : ∀ n ≤ 34, hammingOk n 15 12 = false := by decide +kernel
    have hok := hammingOk_of_code C (by omega) 12 hd
    rw [hk, hdir (Fintype.card ι) h34] at hok; exact Bool.noConfusion hok
  · have h35 : Fintype.card ι = 35 := by omega
    obtain ⟨w₀, ι', _, C', hw_ge, hw_le, ⟨c₀, hc₀, _, hwt0⟩, hcard', hfin', hmin', heven'⟩ :=
      exists_residual_code C (by omega) 12 hd
    have hw_even : Even w₀ := by
      rw [← hwt0]; apply even_of_zmod2_eq_zero; rw [wt_cast_zmod2]
      have hsq : ∑ i : ι, c₀ i = ∑ i : ι, c₀ i * c₀ i := Finset.sum_congr rfl fun i _ => (zmod2_mul_self _).symm
      rw [hsq, hso c₀ hc₀ c₀ hc₀]
    have hd1 : ∀ y ∈ C', y ≠ 0 → 2 * ((w₀ + 3) / 4) ≤ wt y := by
      intro y hy hne; have h2 := hmin' y hy hne; rcases heven' hso y hy with ⟨m, hm⟩; omega
    by_cases hw12 : w₀ = 12
    · have hcard23 : Fintype.card ι' = 23 := by omega
      have hfin14 : Module.finrank (ZMod 2) C' = 14 := by omega
      have hd6 : ∀ y ∈ C', y ≠ 0 → 6 ≤ wt y := by intro y hy hne; have := hd1 y hy hne; omega
      obtain ⟨w₁, ι'', _, C'', hw1_ge, hw1_le, ⟨c₁, hc₁, _, hwt1⟩, hcard'', hfin'', hmin'', _⟩ :=
        exists_residual_code C' (by omega) 6 hd6
      have hw1_even : Even w₁ := by rw [← hwt1]; exact heven' hso c₁ hc₁
      have hd2 : ∀ z ∈ C'', z ≠ 0 → (w₁ + 1) / 2 ≤ wt z := by intro z hz hne; have := hmin'' z hz hne; omega
      have hok2 := hammingOk_of_code C'' (by omega) ((w₁ + 1) / 2) hd2
      rw [hcard'', hcard23, hfin'', hfin14] at hok2
      have hchk2 : checkRes2Fail 23 14 6 = true := by decide +kernel
      unfold checkRes2Fail at hchk2; simp only [List.all_eq_true, List.mem_range] at hchk2
      have hfail2 := hchk2 w₁ (by omega)
      have hmod1 : w₁ % 2 = 0 := by rcases hw1_even with ⟨k, rfl⟩; omega
      have hnotlt1 : ¬ (w₁ < 6) := by omega
      simp [hnotlt1, hmod1] at hfail2
      rw [hfail2] at hok2; exact Bool.noConfusion hok2
    · have hw14 : 14 ≤ w₀ := by rcases hw_even with ⟨k, rfl⟩; omega
      have hok1 := hammingOk_of_code C' (by omega) (2 * ((w₀ + 3) / 4)) hd1
      rw [hcard', h35, hfin', hk] at hok1
      have hchk1 : checkRes1Fail 35 15 14 = true := by decide +kernel
      unfold checkRes1Fail at hchk1; simp only [List.all_eq_true, List.mem_range] at hchk1
      have hfail1 := hchk1 w₀ (by omega)
      have hmod0 : w₀ % 2 = 0 := by rcases hw_even with ⟨k, rfl⟩; omega
      have hnotlt0 : ¬ (w₀ < 14) := by omega
      simp [hnotlt0, hmod0] at hfail1
      rw [hfail1] at hok1; exact Bool.noConfusion hok1

theorem tripartite_slice_rank_code
    (k : Nat) (hk_pos : 0 < k)
    (target cols : List Nat)
    (h_sig : HasSameSignature (3 * k) target cols)
    (h_tri : ∀ u v w : Fin (3 * k), u.val / k = v.val / k →
      symTensorAt target u.val v.val w.val = false)
    (h_nodiv : ∀ a b : Fin k → ZMod 2, a ≠ 0 → b ≠ 0 →
      ∃ l : Fin k, ∑ i : Fin k, ∑ j : Fin k,
        a i * b j * boolToZ2 (symTensorAt target i.val (k + j.val) (2 * k + l.val)) ≠ 0) :
    ∃ C : Submodule (ZMod 2) (Fin cols.length → ZMod 2),
      Module.finrank (ZMod 2) C = 3 * k ∧
      (∀ u ∈ C, ∀ v ∈ C, ∑ t : Fin cols.length, u t * v t = 0) ∧
      (∀ c ∈ C, c ≠ 0 → 2 * k + 2 ≤ wt c) := by
  let r := cols.length
  let m := 3 * k
  let A : Matrix (Fin r) (Fin m) (ZMod 2) :=
    Matrix.of fun t a => boolToZ2 (bitAt cols[t] a.val)
  have hS : ∀ u v w : Fin m,
      ∑ t : Fin r, A t u * A t v * A t w = boolToZ2 (symTensorAt target u.val v.val w.val) := by
    intro u v w; rw [← h_sig u v w, boolToZ2_symTensorAt]; rfl
  have h_pure : ∀ a b : Fin m, symTensorAt target a.val a.val b.val = false :=
    fun a b => h_tri a a b rfl
  have h_dot : ∀ a b : Fin m, ∑ t : Fin r, A t a * A t b = 0 := by
    intro a b
    have h1 : ∑ t : Fin r, A t a * A t b = ∑ t : Fin r, A t a * A t a * A t b :=
      Finset.sum_congr rfl fun t _ => by rw [zmod2_mul_self]
    rw [h1, hS a a b, h_pure a b, boolToZ2_false]
  let L : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) := A.mulVecLin
  have hso_L : ∀ w1 w2 : Fin m → ZMod 2, ∑ t : Fin r, L w1 t * L w2 t = 0 := by
    intro w1 w2
    simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : ∑ t : Fin r, A t a * w1 a * (A t b * w2 b) = w1 a * w2 b * ∑ t : Fin r, A t a * A t b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [this, h_dot a b, mul_zero]
  have h_tri_all : ∀ u v w : Fin m,
      (u.val / k = v.val / k ∨ u.val / k = w.val / k ∨ v.val / k = w.val / k) →
      boolToZ2 (symTensorAt target u.val v.val w.val) = 0 := by
    intro u v w h
    rcases h with huv | huw | hvw
    · rw [h_tri u v w huv, boolToZ2_false]
    · rw [symTensorAt_comm23, h_tri u w v huw, boolToZ2_false]
    · rw [symTensorAt_comm12, symTensorAt_comm23, h_tri v w u hvw, boolToZ2_false]
  let T : Fin k → Fin k → Fin k → ZMod 2 :=
    fun i j l => boolToZ2 (symTensorAt target i.val (k + j.val) (2 * k + l.val))
  have h_slice_rank : ∀ w : Fin m → ZMod 2, w ≠ 0 →
      2 * k ≤ (Matrix.of fun u v : Fin m =>
        ∑ a : Fin m, w a * boolToZ2 (symTensorAt target a.val u.val v.val)).rank := by
    intro w hw
    let Sw : Matrix (Fin m) (Fin m) (ZMod 2) :=
      Matrix.of fun u v => ∑ a : Fin m, w a * boolToZ2 (symTensorAt target a.val u.val v.val)
    have hsplit_sum : ∀ f : Fin m → ZMod 2,
        ∑ x : Fin m, f x =
          (∑ i : Fin k, f ⟨i.val, by omega⟩) +
          (∑ j : Fin k, f ⟨k + j.val, by omega⟩) +
          (∑ l : Fin k, f ⟨2 * k + l.val, by omega⟩) := by
      intro f
      have h1 : ∀ n (g : Fin n → ZMod 2), ∑ x : Fin n, g x =
          ∑ x ∈ Finset.range n, if h : x < n then g ⟨x, h⟩ else 0 := by
        intro n g; symm
        refine Finset.sum_bij (fun x hx => ⟨x, Finset.mem_range.mp hx⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Fin.val h)
          (fun x _ => ⟨x.val, Finset.mem_range.mpr x.isLt, rfl⟩)
          (fun x hx => by simp [Finset.mem_range.mp hx])
      rw [h1 m f, h1 k, h1 k, h1 k]
      have hrange : Finset.range m = Finset.range (k + k + k) := congrArg Finset.range (by omega)
      rw [hrange, Finset.sum_range_add, Finset.sum_range_add]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun x hx => ?_
          have hx' : x < k := Finset.mem_range.mp hx
          have hxm : x < m := by omega
          simp only [hxm, hx', dite_true]
        · refine Finset.sum_congr rfl fun x hx => ?_
          have hx' : x < k := Finset.mem_range.mp hx
          have hxm : k + x < m := by omega
          simp only [hxm, hx', dite_true]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have hx' : x < k := Finset.mem_range.mp hx
        have hxm : k + k + x < m := by omega
        simp only [hxm, hx', dite_true]
        congr 1; exact Fin.ext (by dsimp; omega)
    have hinj_trans : ∀ M : Matrix (Fin k) (Fin k) (ZMod 2),
        Function.Injective M.mulVecLin → Function.Injective Mᵀ.mulVecLin := by
      intro M hM
      have hker0 : LinearMap.ker M.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hM
      have hrk : M.rank = k := by
        have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
        rw [hker0, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at h
        simpa [Matrix.rank] using h
      have hrkt : Mᵀ.rank = k := by rw [Matrix.rank_transpose, hrk]
      have hker_t : Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) = 0 := by
        have h := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
        rw [Module.finrank_pi, Fintype.card_fin] at h
        have hr : Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) = k := by
          simpa [Matrix.rank] using hrkt
        omega
      rw [← LinearMap.ker_eq_bot]
      exact (Submodule.eq_of_le_of_finrank_eq bot_le (by simp [hker_t])).symm
    let wa : Fin k → ZMod 2 := fun i => w ⟨i.val, by omega⟩
    let wb : Fin k → ZMod 2 := fun j => w ⟨k + j.val, by omega⟩
    let wc : Fin k → ZMod 2 := fun l => w ⟨2 * k + l.val, by omega⟩
    have hdiv0 : ∀ i : Fin k, i.val / k = 0 := fun i => Nat.div_eq_of_lt i.isLt
    have hdiv1 : ∀ j : Fin k, (k + j.val) / k = 1 := fun j => by
      rw [Nat.add_div_left _ hk_pos, Nat.div_eq_of_lt j.isLt]
    have hdiv2 : ∀ l : Fin k, (2 * k + l.val) / k = 2 := fun l => by
      have h : 2 * k + l.val = l.val + k * 2 := by omega
      rw [h, Nat.add_mul_div_left _ _ hk_pos, Nat.div_eq_of_lt l.isLt]
    have hSw_12 : ∀ j l : Fin k,
        Sw ⟨k + j.val, by omega⟩ ⟨2 * k + l.val, by omega⟩ = ∑ i : Fin k, wa i * T i j l := by
      intro j l; simp only [Sw, Matrix.of_apply]; rw [hsplit_sum]
      have hb0 : ∑ j' : Fin k, w ⟨k + j'.val, by omega⟩ *
          boolToZ2 (symTensorAt target (k + j'.val) (k + j.val) (2 * k + l.val)) = 0 :=
        Finset.sum_eq_zero fun j' _ => by
          rw [h_tri_all ⟨k + j'.val, by omega⟩ ⟨k + j.val, by omega⟩ ⟨2 * k + l.val, by omega⟩
            (Or.inl (by rw [hdiv1 j', hdiv1 j])), mul_zero]
      have hc0 : ∑ l' : Fin k, w ⟨2 * k + l'.val, by omega⟩ *
          boolToZ2 (symTensorAt target (2 * k + l'.val) (k + j.val) (2 * k + l.val)) = 0 :=
        Finset.sum_eq_zero fun l' _ => by
          rw [h_tri_all ⟨2 * k + l'.val, by omega⟩ ⟨k + j.val, by omega⟩ ⟨2 * k + l.val, by omega⟩
            (Or.inr (Or.inl (by rw [hdiv2 l', hdiv2 l]))), mul_zero]
      rw [hb0, hc0, add_zero, add_zero]
    have hSw_02 : ∀ i l : Fin k,
        Sw ⟨i.val, by omega⟩ ⟨2 * k + l.val, by omega⟩ = ∑ j : Fin k, wb j * T i j l := by
      intro i l; simp only [Sw, Matrix.of_apply]; rw [hsplit_sum]
      have ha0 : ∑ i' : Fin k, w ⟨i'.val, by omega⟩ *
          boolToZ2 (symTensorAt target i'.val i.val (2 * k + l.val)) = 0 :=
        Finset.sum_eq_zero fun i' _ => by
          rw [h_tri_all ⟨i'.val, by omega⟩ ⟨i.val, by omega⟩ ⟨2 * k + l.val, by omega⟩
            (Or.inl (by rw [hdiv0 i', hdiv0 i])), mul_zero]
      have hc0 : ∑ l' : Fin k, w ⟨2 * k + l'.val, by omega⟩ *
          boolToZ2 (symTensorAt target (2 * k + l'.val) i.val (2 * k + l.val)) = 0 :=
        Finset.sum_eq_zero fun l' _ => by
          rw [h_tri_all ⟨2 * k + l'.val, by omega⟩ ⟨i.val, by omega⟩ ⟨2 * k + l.val, by omega⟩
            (Or.inr (Or.inl (by rw [hdiv2 l', hdiv2 l]))), mul_zero]
      rw [ha0, hc0, zero_add, add_zero]
      refine Finset.sum_congr rfl fun j _ => by rw [symTensorAt_comm12]
    have hSw_01 : ∀ i j : Fin k,
        Sw ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ = ∑ l : Fin k, wc l * T i j l := by
      intro i j; simp only [Sw, Matrix.of_apply]; rw [hsplit_sum]
      have ha0 : ∑ i' : Fin k, w ⟨i'.val, by omega⟩ *
          boolToZ2 (symTensorAt target i'.val i.val (k + j.val)) = 0 :=
        Finset.sum_eq_zero fun i' _ => by
          rw [h_tri_all ⟨i'.val, by omega⟩ ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩
            (Or.inl (by rw [hdiv0 i', hdiv0 i])), mul_zero]
      have hb0 : ∑ j' : Fin k, w ⟨k + j'.val, by omega⟩ *
          boolToZ2 (symTensorAt target (k + j'.val) i.val (k + j.val)) = 0 :=
        Finset.sum_eq_zero fun j' _ => by
          rw [h_tri_all ⟨k + j'.val, by omega⟩ ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩
            (Or.inr (Or.inl (by rw [hdiv1 j', hdiv1 j]))), mul_zero]
      rw [ha0, hb0, zero_add, zero_add]
      refine Finset.sum_congr rfl fun l _ => by
        rw [symTensorAt_comm12, symTensorAt_comm23]
    have hSw_symm : ∀ u v : Fin m, Sw u v = Sw v u := by
      intro u v; simp only [Sw, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => by rw [symTensorAt_comm23]
    have hSw_diag : ∀ u v : Fin m, u.val / k = v.val / k → Sw u v = 0 := by
      intro u v huv; simp only [Sw, Matrix.of_apply]
      refine Finset.sum_eq_zero fun a _ => by
        rw [h_tri_all a u v (Or.inr (Or.inr huv)), mul_zero]
    have hrank_of_inj : ∀ (ι_sub : (Fin k ⊕ Fin k → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)),
        Function.Injective (Sw.mulVecLin.comp ι_sub) → 2 * k ≤ Sw.rank := by
      intro ι_sub hinj
      have hle : LinearMap.range (Sw.mulVecLin.comp ι_sub) ≤ LinearMap.range Sw.mulVecLin :=
        LinearMap.range_comp_le_range _ _
      have hmono := Submodule.finrank_mono hle
      have hker0 : LinearMap.ker (Sw.mulVecLin.comp ι_sub) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
      have hrn := LinearMap.finrank_range_add_finrank_ker (Sw.mulVecLin.comp ι_sub)
      rw [hker0, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at hrn
      change 2 * k ≤ Module.finrank (ZMod 2) (LinearMap.range Sw.mulVecLin)
      omega
    have h_any_nz : wa ≠ 0 ∨ wb ≠ 0 ∨ wc ≠ 0 := by
      by_contra hall; push Not at hall; rcases hall with ⟨ha0, hb0, hc0⟩
      apply hw; ext x
      by_cases hx0 : x.val < k
      · exact congrFun ha0 ⟨x.val, hx0⟩
      · by_cases hx1 : x.val < 2 * k
        · have h1 := congrFun hb0 ⟨x.val - k, by omega⟩
          dsimp only [wb] at h1
          have heq : (⟨k + (x.val - k), by omega⟩ : Fin m) = x := Fin.ext (by dsimp; omega)
          rwa [heq] at h1
        · have h1 := congrFun hc0 ⟨x.val - 2 * k, by omega⟩
          dsimp only [wc] at h1
          have heq : (⟨2 * k + (x.val - 2 * k), by omega⟩ : Fin m) = x := Fin.ext (by dsimp; omega)
          rwa [heq] at h1
    rcases h_any_nz with ha_nz | hb_nz | hc_nz
    · let Ma : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun l j => ∑ i : Fin k, wa i * T i j l
      have hMa_inj : Function.Injective Ma.mulVecLin := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro b hb; rw [LinearMap.mem_ker] at hb
        by_contra hb_nz
        obtain ⟨l, hl⟩ := h_nodiv wa b ha_nz hb_nz
        have hbl : Ma.mulVecLin b l = 0 := congrFun hb l
        apply hl
        have hEq : ∑ i : Fin k, ∑ j : Fin k, wa i * b j * T i j l = Ma.mulVecLin b l := by
          simp only [Ma, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        rw [hEq, hbl]
      have hMaT_inj := hinj_trans Ma hMa_inj
      let ι_sub : (Fin k ⊕ Fin k → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
        { toFun := fun v x =>
            if h1 : k ≤ x.val ∧ x.val < 2 * k then v (Sum.inl ⟨x.val - k, by omega⟩)
            else if h2 : 2 * k ≤ x.val then v (Sum.inr ⟨x.val - 2 * k, by omega⟩)
            else 0
          map_add' := fun u v => by ext x; dsimp; split_ifs <;> simp
          map_smul' := fun c v => by ext x; dsimp; split_ifs <;> simp }
      apply hrank_of_inj ι_sub
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv; rw [LinearMap.mem_ker] at hv
      have hι0 : ∀ i : Fin k, ι_sub v ⟨i.val, by omega⟩ = 0 := fun i => by
        dsimp only [ι_sub, LinearMap.coe_mk, AddHom.coe_mk]
        have hi := i.isLt
        have h1 : ¬ (k ≤ i.val ∧ i.val < 2 * k) := by omega
        have h2 : ¬ (2 * k ≤ i.val) := by omega
        simp only [h1, h2, dite_false]
      have hι1 : ∀ j : Fin k, ι_sub v ⟨k + j.val, by omega⟩ = v (Sum.inl j) := fun j => by
        dsimp only [ι_sub, LinearMap.coe_mk, AddHom.coe_mk]
        have hj := j.isLt
        have h1 : k ≤ k + j.val ∧ k + j.val < 2 * k := by omega
        simp only [h1, dite_true]
        exact congrArg (fun idx => v (Sum.inl idx)) (Fin.ext (by dsimp; omega))
      have hι2 : ∀ l : Fin k, ι_sub v ⟨2 * k + l.val, by omega⟩ = v (Sum.inr l) := fun l => by
        dsimp only [ι_sub, LinearMap.coe_mk, AddHom.coe_mk]
        have hl := l.isLt
        have h1 : ¬ (k ≤ 2 * k + l.val ∧ 2 * k + l.val < 2 * k) := by omega
        have h2 : 2 * k ≤ 2 * k + l.val := by omega
        simp only [h1, h2, dite_false, dite_true]
        exact congrArg (fun idx => v (Sum.inr idx)) (Fin.ext (by dsimp; omega))
      have hv_l : Ma.mulVecLin (fun j => v (Sum.inl j)) = 0 := by
        ext l
        have h1 : Sw.mulVecLin (ι_sub v) ⟨2 * k + l.val, by omega⟩ = 0 :=
          congrFun hv ⟨2 * k + l.val, by omega⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 ⊢
        rw [hsplit_sum] at h1
        have hs0 : ∑ i : Fin k, Sw ⟨2 * k + l.val, by omega⟩ ⟨i.val, by omega⟩ *
            ι_sub v ⟨i.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hι0 i, mul_zero]
        have hs2 : ∑ l' : Fin k, Sw ⟨2 * k + l.val, by omega⟩ ⟨2 * k + l'.val, by omega⟩ *
            ι_sub v ⟨2 * k + l'.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun l' _ => by
            rw [hSw_diag ⟨2 * k + l.val, by omega⟩ ⟨2 * k + l'.val, by omega⟩
              (by rw [hdiv2 l, hdiv2 l']), zero_mul]
        rw [hs0, hs2, zero_add, add_zero] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun j _ => by rw [hι1 j, hSw_symm, hSw_12]; rfl
      have hv_r : Maᵀ.mulVecLin (fun l => v (Sum.inr l)) = 0 := by
        ext j
        have h1 : Sw.mulVecLin (ι_sub v) ⟨k + j.val, by omega⟩ = 0 :=
          congrFun hv ⟨k + j.val, by omega⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 ⊢
        rw [hsplit_sum] at h1
        have hs0 : ∑ i : Fin k, Sw ⟨k + j.val, by omega⟩ ⟨i.val, by omega⟩ *
            ι_sub v ⟨i.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hι0 i, mul_zero]
        have hs1 : ∑ j' : Fin k, Sw ⟨k + j.val, by omega⟩ ⟨k + j'.val, by omega⟩ *
            ι_sub v ⟨k + j'.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun j' _ => by
            rw [hSw_diag ⟨k + j.val, by omega⟩ ⟨k + j'.val, by omega⟩
              (by rw [hdiv1 j, hdiv1 j']), zero_mul]
        rw [hs0, hs1, zero_add, zero_add] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun l _ => by rw [hι2 l, hSw_12]; rfl
      have hvl0 : (fun j => v (Sum.inl j)) = 0 := hMa_inj (by simpa using hv_l)
      have hvr0 : (fun l => v (Sum.inr l)) = 0 := hMaT_inj (by simpa using hv_r)
      ext s; rcases s with j | l
      · exact congrFun hvl0 j
      · exact congrFun hvr0 l
    · let Mb : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun l i => ∑ j : Fin k, wb j * T i j l
      have hMb_inj : Function.Injective Mb.mulVecLin := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro a ha; rw [LinearMap.mem_ker] at ha
        by_contra ha_nz
        obtain ⟨l, hl⟩ := h_nodiv a wb ha_nz hb_nz
        have hal : Mb.mulVecLin a l = 0 := congrFun ha l
        apply hl
        have hEq : ∑ i : Fin k, ∑ j : Fin k, a i * wb j * T i j l = Mb.mulVecLin a l := by
          simp only [Mb, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hEq, hal]
      have hMbT_inj := hinj_trans Mb hMb_inj
      let ι_sub : (Fin k ⊕ Fin k → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
        { toFun := fun v x =>
            if h0 : x.val < k then v (Sum.inl ⟨x.val, h0⟩)
            else if h2 : 2 * k ≤ x.val then v (Sum.inr ⟨x.val - 2 * k, by omega⟩)
            else 0
          map_add' := fun u v => by ext x; dsimp; split_ifs <;> simp
          map_smul' := fun c v => by ext x; dsimp; split_ifs <;> simp }
      apply hrank_of_inj ι_sub
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv; rw [LinearMap.mem_ker] at hv
      have hι0 : ∀ i : Fin k, ι_sub v ⟨i.val, by omega⟩ = v (Sum.inl i) := fun i => by
        dsimp only [ι_sub, LinearMap.coe_mk, AddHom.coe_mk]; simp only [i.isLt, dite_true]
      have hι1 : ∀ j : Fin k, ι_sub v ⟨k + j.val, by omega⟩ = 0 := fun j => by
        dsimp only [ι_sub, LinearMap.coe_mk, AddHom.coe_mk]
        have hj := j.isLt
        have h0 : ¬ (k + j.val < k) := by omega
        have h2 : ¬ (2 * k ≤ k + j.val) := by omega
        simp only [h0, h2, dite_false]
      have hι2 : ∀ l : Fin k, ι_sub v ⟨2 * k + l.val, by omega⟩ = v (Sum.inr l) := fun l => by
        dsimp only [ι_sub, LinearMap.coe_mk, AddHom.coe_mk]
        have hl := l.isLt
        have h0 : ¬ (2 * k + l.val < k) := by omega
        have h2 : 2 * k ≤ 2 * k + l.val := by omega
        simp only [h0, h2, dite_false, dite_true]
        exact congrArg (fun idx => v (Sum.inr idx)) (Fin.ext (by dsimp; omega))
      have hv_l : Mb.mulVecLin (fun i => v (Sum.inl i)) = 0 := by
        ext l
        have h1 : Sw.mulVecLin (ι_sub v) ⟨2 * k + l.val, by omega⟩ = 0 :=
          congrFun hv ⟨2 * k + l.val, by omega⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 ⊢
        rw [hsplit_sum] at h1
        have hs1 : ∑ j : Fin k, Sw ⟨2 * k + l.val, by omega⟩ ⟨k + j.val, by omega⟩ *
            ι_sub v ⟨k + j.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hι1 j, mul_zero]
        have hs2 : ∑ l' : Fin k, Sw ⟨2 * k + l.val, by omega⟩ ⟨2 * k + l'.val, by omega⟩ *
            ι_sub v ⟨2 * k + l'.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun l' _ => by
            rw [hSw_diag ⟨2 * k + l.val, by omega⟩ ⟨2 * k + l'.val, by omega⟩
              (by rw [hdiv2 l, hdiv2 l']), zero_mul]
        rw [hs1, hs2, add_zero, add_zero] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => by rw [hι0 i, hSw_symm, hSw_02]; rfl
      have hv_r : Mbᵀ.mulVecLin (fun l => v (Sum.inr l)) = 0 := by
        ext i
        have h1 : Sw.mulVecLin (ι_sub v) ⟨i.val, by omega⟩ = 0 := congrFun hv ⟨i.val, by omega⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 ⊢
        rw [hsplit_sum] at h1
        have hs0 : ∑ i' : Fin k, Sw ⟨i.val, by omega⟩ ⟨i'.val, by omega⟩ *
            ι_sub v ⟨i'.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun i' _ => by
            rw [hSw_diag ⟨i.val, by omega⟩ ⟨i'.val, by omega⟩
              (by rw [hdiv0 i, hdiv0 i']), zero_mul]
        have hs1 : ∑ j : Fin k, Sw ⟨i.val, by omega⟩ ⟨k + j.val, by omega⟩ *
            ι_sub v ⟨k + j.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hι1 j, mul_zero]
        rw [hs0, hs1, zero_add, zero_add] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun l _ => by rw [hι2 l, hSw_02]; rfl
      have hvl0 : (fun i => v (Sum.inl i)) = 0 := hMb_inj (by simpa using hv_l)
      have hvr0 : (fun l => v (Sum.inr l)) = 0 := hMbT_inj (by simpa using hv_r)
      ext s; rcases s with i | l
      · exact congrFun hvl0 i
      · exact congrFun hvr0 l
    · let Mc : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun j i => ∑ l : Fin k, wc l * T i j l
      have hMc_inj : Function.Injective Mc.mulVecLin := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro a ha; rw [LinearMap.mem_ker] at ha
        by_contra ha_nz
        let Ma : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun l j => ∑ i : Fin k, a i * T i j l
        have hMa_inj : Function.Injective Ma.mulVecLin := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro b hb; rw [LinearMap.mem_ker] at hb
          by_contra hb_nz
          obtain ⟨l, hl⟩ := h_nodiv a b ha_nz hb_nz
          have hbl : Ma.mulVecLin b l = 0 := congrFun hb l
          apply hl
          have hEq : ∑ i : Fin k, ∑ j : Fin k, a i * b j * T i j l = Ma.mulVecLin b l := by
            simp only [Ma, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          rw [hEq, hbl]
        have hMa_surj : Function.Surjective Ma.mulVecLin := by
          rw [← LinearMap.range_eq_top]
          apply Submodule.eq_top_of_finrank_eq
          have hker0 : LinearMap.ker Ma.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hMa_inj
          have hrn := LinearMap.finrank_range_add_finrank_ker Ma.mulVecLin
          rw [hker0, finrank_bot, add_zero] at hrn
          exact hrn
        have hwc_ex : ∃ l₀ : Fin k, wc l₀ ≠ 0 := by
          by_contra h; push Not at h; exact hc_nz (funext h)
        obtain ⟨l₀, hl₀⟩ := hwc_ex
        obtain ⟨b, hb⟩ := hMa_surj (Pi.single l₀ 1)
        have h0 : ∑ j : Fin k, b j * Mc.mulVecLin a j = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have hj : Mc.mulVecLin a j = 0 := congrFun ha j
            rw [hj, mul_zero]
        have h1 : ∑ j : Fin k, b j * Mc.mulVecLin a j = ∑ l : Fin k, wc l * Ma.mulVecLin b l := by
          simp only [Mc, Ma, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
          calc ∑ j : Fin k, b j * ∑ i : Fin k, (∑ l : Fin k, wc l * T i j l) * a i
              = ∑ j : Fin k, ∑ i : Fin k, ∑ l : Fin k, b j * (wc l * T i j l * a i) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_mul, Finset.mul_sum]
            _ = ∑ j : Fin k, ∑ l : Fin k, ∑ i : Fin k, b j * (wc l * T i j l * a i) := by
                  refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
            _ = ∑ l : Fin k, ∑ j : Fin k, ∑ i : Fin k, b j * (wc l * T i j l * a i) := Finset.sum_comm
            _ = ∑ l : Fin k, wc l * ∑ j : Fin k, (∑ i : Fin k, a i * T i j l) * b j := by
                  refine Finset.sum_congr rfl fun l _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, hb] at h0
        have h2 : ∑ l : Fin k, wc l * (Pi.single l₀ (1 : ZMod 2) : Fin k → ZMod 2) l = wc l₀ := by
          rw [Finset.sum_eq_single l₀]
          · simp
          · intro l _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h2] at h0; exact hl₀ h0
      have hMcT_inj := hinj_trans Mc hMc_inj
      let ι_sub : (Fin k ⊕ Fin k → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
        { toFun := fun v x =>
            if h0 : x.val < k then v (Sum.inl ⟨x.val, h0⟩)
            else if h1 : x.val < 2 * k then v (Sum.inr ⟨x.val - k, by omega⟩)
            else 0
          map_add' := fun u v => by ext x; dsimp; split_ifs <;> simp
          map_smul' := fun c v => by ext x; dsimp; split_ifs <;> simp }
      apply hrank_of_inj ι_sub
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv; rw [LinearMap.mem_ker] at hv
      have hι0 : ∀ i : Fin k, ι_sub v ⟨i.val, by omega⟩ = v (Sum.inl i) := fun i => by
        dsimp only [ι_sub, LinearMap.coe_mk, AddHom.coe_mk]; simp only [i.isLt, dite_true]
      have hι1 : ∀ j : Fin k, ι_sub v ⟨k + j.val, by omega⟩ = v (Sum.inr j) := fun j => by
        dsimp only [ι_sub, LinearMap.coe_mk, AddHom.coe_mk]
        have hj := j.isLt
        have h0 : ¬ (k + j.val < k) := by omega
        have h1 : k + j.val < 2 * k := by omega
        simp only [h0, h1, dite_false, dite_true]
        exact congrArg (fun idx => v (Sum.inr idx)) (Fin.ext (by dsimp; omega))
      have hι2 : ∀ l : Fin k, ι_sub v ⟨2 * k + l.val, by omega⟩ = 0 := fun l => by
        dsimp only [ι_sub, LinearMap.coe_mk, AddHom.coe_mk]
        have hl := l.isLt
        have h0 : ¬ (2 * k + l.val < k) := by omega
        have h1 : ¬ (2 * k + l.val < 2 * k) := by omega
        simp only [h0, h1, dite_false]
      have hv_l : Mc.mulVecLin (fun i => v (Sum.inl i)) = 0 := by
        ext j
        have h1 : Sw.mulVecLin (ι_sub v) ⟨k + j.val, by omega⟩ = 0 :=
          congrFun hv ⟨k + j.val, by omega⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 ⊢
        rw [hsplit_sum] at h1
        have hs1 : ∑ j' : Fin k, Sw ⟨k + j.val, by omega⟩ ⟨k + j'.val, by omega⟩ *
            ι_sub v ⟨k + j'.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun j' _ => by
            rw [hSw_diag ⟨k + j.val, by omega⟩ ⟨k + j'.val, by omega⟩
              (by rw [hdiv1 j, hdiv1 j']), zero_mul]
        have hs2 : ∑ l : Fin k, Sw ⟨k + j.val, by omega⟩ ⟨2 * k + l.val, by omega⟩ *
            ι_sub v ⟨2 * k + l.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [hι2 l, mul_zero]
        rw [hs1, hs2, add_zero, add_zero] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun i _ => by rw [hι0 i, hSw_symm, hSw_01]; rfl
      have hv_r : Mcᵀ.mulVecLin (fun j => v (Sum.inr j)) = 0 := by
        ext i
        have h1 : Sw.mulVecLin (ι_sub v) ⟨i.val, by omega⟩ = 0 := congrFun hv ⟨i.val, by omega⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 ⊢
        rw [hsplit_sum] at h1
        have hs0 : ∑ i' : Fin k, Sw ⟨i.val, by omega⟩ ⟨i'.val, by omega⟩ *
            ι_sub v ⟨i'.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun i' _ => by
            rw [hSw_diag ⟨i.val, by omega⟩ ⟨i'.val, by omega⟩
              (by rw [hdiv0 i, hdiv0 i']), zero_mul]
        have hs2 : ∑ l : Fin k, Sw ⟨i.val, by omega⟩ ⟨2 * k + l.val, by omega⟩ *
            ι_sub v ⟨2 * k + l.val, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [hι2 l, mul_zero]
        rw [hs0, hs2, zero_add, add_zero] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun j _ => by rw [hι1 j, hSw_01]; rfl
      have hvl0 : (fun i => v (Sum.inl i)) = 0 := hMc_inj (by simpa using hv_l)
      have hvr0 : (fun j => v (Sum.inr j)) = 0 := hMcT_inj (by simpa using hv_r)
      ext s; rcases s with i | j
      · exact congrFun hvl0 i
      · exact congrFun hvr0 j
  have hwt_L : ∀ w : Fin m → ZMod 2, w ≠ 0 → 2 * k + 2 ≤ wt (L w) := by
    intro w hw
    let E := {t : Fin r // L w t ≠ 0}
    let AE : Matrix E (Fin m) (ZMod 2) := Matrix.of fun t a => A t.val a
    let Sw : Matrix (Fin m) (Fin m) (ZMod 2) :=
      Matrix.of fun u v => ∑ a : Fin m, w a * boolToZ2 (symTensorAt target a.val u.val v.val)
    have hAE_prod : AEᵀ * AE = Sw := by
      ext u v
      simp only [Matrix.mul_apply, Matrix.transpose_apply, AE, Sw, Matrix.of_apply]
      have hsumE : ∑ t : E, A t.val u * A t.val v = ∑ t : Fin r, L w t * (A t u * A t v) := by
        have h1 : ∑ t : E, A t.val u * A t.val v =
            ∑ t ∈ Finset.univ.filter (fun t : Fin r => L w t ≠ 0), A t u * A t v := by
          symm; exact Finset.sum_subtype (Finset.univ.filter fun t : Fin r => L w t ≠ 0)
            (p := fun t => L w t ≠ 0) (fun t => by simp) (fun t => A t u * A t v)
        rw [h1, Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h0 : L w t = 0
        · simp [h0]
        · rw [zmod2_eq_one_of_ne_zero (L w t) h0]; simp
      rw [hsumE]
      simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hS a u v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hrk_Sw : 2 * k ≤ Sw.rank := h_slice_rank w hw
    have hrk_AE : 2 * k ≤ AEᵀ.rank := by
      have h1 : Sw.rank ≤ AE.rank := by rw [← hAE_prod]; exact Matrix.rank_mul_le_right AEᵀ AE
      rw [Matrix.rank_transpose]; omega
    have hcardE : Fintype.card E = wt (L w) := by rw [wt_eq_card_filter, Fintype.card_subtype]
    have hE_ne : Nonempty E := by
      by_contra hne
      have h0 : Fintype.card E = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
      have hle : AEᵀ.rank ≤ Fintype.card E := by
        have h := LinearMap.finrank_range_add_finrank_ker AEᵀ.mulVecLin
        rw [Module.finrank_pi] at h
        change Module.finrank (ZMod 2) (LinearMap.range AEᵀ.mulVecLin) ≤ Fintype.card E
        omega
      omega
    let onesE : E → ZMod 2 := fun _ => 1
    have hones_ne : onesE ≠ 0 := by intro h; obtain ⟨t0⟩ := hE_ne; exact one_ne_zero (congrFun h t0)
    have hones_ker : onesE ∈ LinearMap.ker AEᵀ.mulVecLin := by
      rw [LinearMap.mem_ker]; ext u
      simp only [AE, onesE, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply, mul_one]
      have h1 : ∑ t : E, A t.val u = ∑ t : Fin r, L w t * A t u := by
        have hsub : ∑ t : E, A t.val u =
            ∑ t ∈ Finset.univ.filter (fun t : Fin r => L w t ≠ 0), A t u := by
          symm; exact Finset.sum_subtype (Finset.univ.filter fun t : Fin r => L w t ≠ 0)
            (p := fun t => L w t ≠ 0) (fun t => by simp) (fun t => A t u)
        rw [hsub, Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h0 : L w t = 0
        · simp [h0]
        · rw [zmod2_eq_one_of_ne_zero (L w t) h0]; simp
      rw [h1]
      have h2 := hso_L w (Pi.single u 1)
      have hLu : L (Pi.single u 1) = fun t => A t u := by
        ext t
        simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single u]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hLu] at h2; exact h2
    have hker_pos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker AEᵀ.mulVecLin) := by
      by_contra h0
      have hbot : LinearMap.ker AEᵀ.mulVecLin = ⊥ :=
        (Submodule.eq_of_le_of_finrank_eq bot_le (by simp; omega)).symm
      rw [hbot] at hones_ker; exact hones_ne hones_ker
    have hrn := LinearMap.finrank_range_add_finrank_ker AEᵀ.mulVecLin
    rw [Module.finrank_pi, hcardE] at hrn
    have hge1 : 2 * k + 1 ≤ wt (L w) := by
      change 2 * k ≤ Module.finrank (ZMod 2) (LinearMap.range AEᵀ.mulVecLin) at hrk_AE
      omega
    have heven : Even (wt (L w)) := by
      apply even_of_zmod2_eq_zero; rw [wt_cast_zmod2]
      have hsq : ∑ t : Fin r, L w t = ∑ t : Fin r, L w t * L w t :=
        Finset.sum_congr rfl fun t _ => (zmod2_mul_self _).symm
      rw [hsq, hso_L w w]
    rcases heven with ⟨q, hq⟩; omega
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw; rw [LinearMap.mem_ker] at hw
    by_contra hne
    have h1 := hwt_L w hne
    rw [hw, (wt_eq_zero_iff 0).mpr rfl] at h1; omega
  refine ⟨LinearMap.range L, ?_, ?_, ?_⟩
  · have hker0 : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot.mpr hL_inj
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [hker0, finrank_bot, add_zero, Module.finrank_pi] at hrn
    simpa [m] using hrn
  · rintro _ ⟨w1, rfl⟩ _ ⟨w2, rfl⟩; exact hso_L w1 w2
  · rintro _ ⟨w, rfl⟩ hne
    have hw_ne : w ≠ 0 := fun h => hne (by simp [h])
    exact hwt_L w hw_ne

def bitPow (x pow2 : Nat) : Bool := (x / pow2) % 2 == 1

lemma bitAt_eq_bitPow (x i : Nat) : bitAt x i = bitPow x (2 ^ i) := by
  unfold bitAt bitPow; rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

lemma foldl_xor_filter (cols : List Nat) (p q : Nat → Bool) (init : Bool) :
    cols.foldl (fun acc x => xor acc (p x && q x)) init =
      (cols.filter p).foldl (fun acc x => xor acc (q x)) init := by
  induction cols generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, List.filter_cons]; cases hp : p x <;> simp [ih]

lemma symTensorAt_eq_filter2 (cols : List Nat) (u v w : Nat) :
    symTensorAt cols u v w =
      ((cols.filter (fun x => bitPow x (2 ^ u))).filter (fun x => bitPow x (2 ^ v))).foldl
        (fun acc x => xor acc (bitPow x (2 ^ w))) false := by
  unfold symTensorAt
  have hfn : (fun acc x => xor acc (bitAt x u && bitAt x v && bitAt x w)) =
      (fun acc x => xor acc ((bitPow x (2 ^ v) && bitPow x (2 ^ u)) && bitPow x (2 ^ w))) := by
    funext acc x; simp only [bitAt_eq_bitPow, Bool.and_comm (bitPow x (2 ^ u)) (bitPow x (2 ^ v))]
  rw [hfn, foldl_xor_filter, ← List.filter_filter]

def checkTripartite (k : Nat) (cols : List Nat) : Bool :=
  let pows := (List.range (3 * k)).map (fun i => 2 ^ i)
  (List.range 3).all fun blk =>
    (List.range k).all fun di =>
      let fltU := cols.filter (fun x => bitPow x (2 ^ (k * blk + di)))
      (List.range k).all fun dj =>
        let fltUV := fltU.filter (fun x => bitPow x (2 ^ (k * blk + dj)))
        pows.all fun pw =>
          !(fltUV.foldl (fun acc x => xor acc (bitPow x pw)) false)

lemma tripartite_of_checkTripartite (k : Nat) (hk : 0 < k) (cols : List Nat)
    (h : checkTripartite k cols = true) :
    ∀ u v w : Fin (3 * k), u.val / k = v.val / k → symTensorAt cols u.val v.val w.val = false := by
  intro u v w huv
  unfold checkTripartite at h
  simp only [List.all_eq_true, List.mem_range, List.mem_map, Bool.not_eq_true'] at h
  have hblk_lt : u.val / k < 3 := Nat.div_lt_of_lt_mul (by omega)
  have hu_rem : u.val % k < k := Nat.mod_lt _ hk
  have hv_rem : v.val % k < k := Nat.mod_lt _ hk
  have hu_eq : k * (u.val / k) + u.val % k = u.val := Nat.div_add_mod u.val k
  have hv_eq : k * (u.val / k) + v.val % k = v.val := by rw [huv]; exact Nat.div_add_mod v.val k
  have h1 := h (u.val / k) hblk_lt (u.val % k) hu_rem (v.val % k) hv_rem (2 ^ w.val) ⟨w.val, w.isLt, rfl⟩
  rw [hu_eq, hv_eq] at h1
  rw [symTensorAt_eq_filter2]
  exact h1

def allVecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allVecs n).map (false :: ·) ++ (allVecs n).map (true :: ·)

lemma mem_allVecs (l : List Bool) : l ∈ allVecs l.length := by
  induction l with
  | nil => simp [allVecs]
  | cons b bs ih => cases b <;> simp [allVecs, ih]

def sliceTable (k : Nat) (cols : List Nat) : List (List (List Bool)) :=
  (List.range k).map fun i =>
    let fltI := cols.filter (fun x => bitPow x (2 ^ i))
    (List.range k).map fun j =>
      let fltIJ := fltI.filter (fun x => bitPow x (2 ^ (k + j)))
      (List.range k).map fun l =>
        fltIJ.foldl (fun acc x => xor acc (bitPow x (2 ^ (2 * k + l)))) false

def checkNoDivTbl (k : Nat) (tbl : List (List (List Bool))) : Bool :=
  let vecs := (allVecs k).filter (fun v => v.any id)
  vecs.all fun a =>
    vecs.all fun b =>
      (List.range k).any fun l =>
        (List.range k).foldl (fun acc i =>
          if a.getD i false then
            (List.range k).foldl (fun acc2 j =>
              if b.getD j false then
                xor acc2 (((tbl.getD i []).getD j []).getD l false)
              else acc2) acc
          else acc) false

lemma foldl_range_xor (n : Nat) (f : Nat → Bool) (init : Bool) :
    boolToZ2 ((List.range n).foldl (fun acc i => xor acc (f i)) init) =
      boolToZ2 init + ∑ i : Fin n, boolToZ2 (f i.val) := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      boolToZ2_xor, ih, Fin.sum_univ_castSucc, add_assoc]
    rfl

lemma nodiv_of_checkNoDivTbl (k : Nat) (cols : List Nat) (tbl : List (List (List Bool)))
    (htbl : sliceTable k cols = tbl)
    (hchk : checkNoDivTbl k tbl = true) :
    ∀ a b : Fin k → ZMod 2, a ≠ 0 → b ≠ 0 →
      ∃ l : Fin k, ∑ i : Fin k, ∑ j : Fin k,
        a i * b j * boolToZ2 (symTensorAt cols i.val (k + j.val) (2 * k + l.val)) ≠ 0 := by
  intro a b ha hb
  let la : List Bool := List.ofFn (fun i : Fin k => decide (a i ≠ 0))
  let lb : List Bool := List.ofFn (fun j : Fin k => decide (b j ≠ 0))
  have hla_len : la.length = k := List.length_ofFn
  have hlb_len : lb.length = k := List.length_ofFn
  have hla_any : la.any id = true := by
    have hex : ∃ i : Fin k, a i ≠ 0 := by by_contra h; push Not at h; exact ha (funext h)
    obtain ⟨i, hi⟩ := hex
    rw [List.any_eq_true]
    refine ⟨true, ?_, rfl⟩
    have : la[i.val]'(by rw [hla_len]; exact i.isLt) = true := by simp [la, hi]
    rw [← this]; exact List.getElem_mem _
  have hlb_any : lb.any id = true := by
    have hex : ∃ j : Fin k, b j ≠ 0 := by by_contra h; push Not at h; exact hb (funext h)
    obtain ⟨j, hj⟩ := hex
    rw [List.any_eq_true]
    refine ⟨true, ?_, rfl⟩
    have : lb[j.val]'(by rw [hlb_len]; exact j.isLt) = true := by simp [lb, hj]
    rw [← this]; exact List.getElem_mem _
  have hla_mem : la ∈ (allVecs k).filter (fun v => v.any id) := by
    rw [List.mem_filter]; exact ⟨hla_len ▸ mem_allVecs la, hla_any⟩
  have hlb_mem : lb ∈ (allVecs k).filter (fun v => v.any id) := by
    rw [List.mem_filter]; exact ⟨hlb_len ▸ mem_allVecs lb, hlb_any⟩
  unfold checkNoDivTbl at hchk
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range] at hchk
  obtain ⟨l, hl_lt, hl_true⟩ := hchk la hla_mem lb hlb_mem
  refine ⟨⟨l, hl_lt⟩, ?_⟩
  have htbl_get : ∀ i j : Fin k,
      (((tbl.getD i.val []).getD j.val []).getD l false) = symTensorAt cols i.val (k + j.val) (2 * k + l) := by
    intro i j
    rw [← htbl]
    unfold sliceTable
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
      i.isLt, j.isLt, hl_lt, Option.map_some, Option.getD_some]
    rw [symTensorAt_eq_filter2]
  have hinner : ∀ (acc : Bool) (i : Fin k),
      boolToZ2 ((List.range k).foldl (fun acc2 j =>
        if lb.getD j false then xor acc2 (((tbl.getD i.val []).getD j []).getD l false) else acc2) acc) =
      boolToZ2 acc + ∑ j : Fin k, b j * boolToZ2 (symTensorAt cols i.val (k + j.val) (2 * k + l)) := by
    intro acc i
    have hfn : (fun acc2 j => if lb.getD j false then xor acc2 (((tbl.getD i.val []).getD j []).getD l false) else acc2) =
        (fun acc2 j => xor acc2 (lb.getD j false && (((tbl.getD i.val []).getD j []).getD l false))) := by
      funext acc2 j; cases lb.getD j false <;> simp
    rw [hfn, foldl_range_xor]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [boolToZ2_and, htbl_get i j]
    congr 1
    have hlbj : lb.getD j.val false = decide (b j ≠ 0) := by
      simp [lb, List.getD_eq_getElem?_getD, j.isLt]
    rw [hlbj]
    by_cases h0 : b j = 0
    · simp [h0, boolToZ2_false]
    · rw [zmod2_eq_one_of_ne_zero (b j) h0]; simp [boolToZ2_true]
  have houter : ∀ (n : Nat) (hn : n ≤ k) (init : Bool),
      boolToZ2 ((List.range n).foldl (fun acc i =>
        if la.getD i false then
          (List.range k).foldl (fun acc2 j =>
            if lb.getD j false then xor acc2 (((tbl.getD i []).getD j []).getD l false) else acc2) acc
        else acc) init) =
      boolToZ2 init + ∑ i : Fin n, a ⟨i.val, by omega⟩ *
        ∑ j : Fin k, b j * boolToZ2 (symTensorAt cols i.val (k + j.val) (2 * k + l)) := by
    intro n
    induction n with
    | zero => intro _ init; simp
    | succ n ih =>
      intro hn init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hnai : la.getD n false = decide (a ⟨n, by omega⟩ ≠ 0) := by
        simp [la, List.getD_eq_getElem?_getD, (by omega : n < k)]
      rw [hnai]
      by_cases h0 : a ⟨n, by omega⟩ = 0
      · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          zero_mul, add_zero]
        exact ih (by omega) init
      · have h1 := zmod2_eq_one_of_ne_zero (a ⟨n, by omega⟩) h0
        simp only [h1, ne_eq, one_ne_zero, not_false_eq_true, decide_true, ↓reduceIte, one_mul]
        rw [hinner _ ⟨n, by omega⟩, ih (by omega) init, add_assoc]
  have htot := houter k le_rfl false
  rw [hl_true, boolToZ2_true, boolToZ2_false, zero_add] at htot
  have hsum_eq : ∑ i : Fin k, ∑ j : Fin k,
      a i * b j * boolToZ2 (symTensorAt cols i.val (k + j.val) (2 * k + l)) =
      ∑ i : Fin k, a i * ∑ j : Fin k, b j * boolToZ2 (symTensorAt cols i.val (k + j.val) (2 * k + l)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_eq, ← htot]
  exact one_ne_zero

theorem gf2p4_beyond_isotropy_of_checks
    (target cols : List Nat)
    (tbl : List (List (List Bool)))
    (h_sig : HasSameSignature 12 target cols)
    (h_tri : checkTripartite 4 target = true)
    (h_tbl : sliceTable 4 target = tbl)
    (h_nodiv : checkNoDivTbl 4 tbl = true) :
    30 ≤ cols.length := by
  obtain ⟨C, hk, hso, hd⟩ := tripartite_slice_rank_code 4 (by decide) target cols h_sig
    (tripartite_of_checkTripartite 4 (by decide) target h_tri)
    (nodiv_of_checkNoDivTbl 4 target tbl h_tbl h_nodiv)
  have h30 := gf2p4_code_ge_30 C hk hso hd
  simpa [Fintype.card_fin] using h30

theorem gf2p5_beyond_isotropy_of_checks
    (target cols : List Nat)
    (tbl : List (List (List Bool)))
    (h_sig : HasSameSignature 15 target cols)
    (h_tri : checkTripartite 5 target = true)
    (h_tbl : sliceTable 5 target = tbl)
    (h_nodiv : checkNoDivTbl 5 tbl = true) :
    36 ≤ cols.length := by
  obtain ⟨C, hk, hso, hd⟩ := tripartite_slice_rank_code 5 (by decide) target cols h_sig
    (tripartite_of_checkTripartite 5 (by decide) target h_tri)
    (nodiv_of_checkNoDivTbl 5 target tbl h_tbl h_nodiv)
  have h36 := gf2p5_code_ge_36 C hk hso hd
  simpa [Fintype.card_fin] using h36

end BeyondIsotropy
