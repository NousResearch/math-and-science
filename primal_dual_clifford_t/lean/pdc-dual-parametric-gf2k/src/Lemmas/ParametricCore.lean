import Lemmas.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

namespace PdcParametricGF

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




-- ============================================================================
-- Parametric Beyond-Isotropy Extension (Upgrade 2A)
-- ============================================================================

/-- Zero-padding linear isometry from `Fin r → ZMod 2` into `Fin n → ZMod 2` for `r ≤ n`. -/
def zeroPadLin {r n : Nat} (hrn : r ≤ n) : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  { toFun := fun v j => if hj : j.val < r then v ⟨j.val, hj⟩ else 0
    map_add' := fun u v => by ext j; dsimp; split_ifs <;> simp
    map_smul' := fun c v => by ext j; dsimp; split_ifs <;> simp }

lemma zeroPadLin_injective {r n : Nat} (hrn : r ≤ n) : Function.Injective (zeroPadLin hrn) := by
  intro u v huv
  ext i
  have hi := congrFun huv ⟨i.val, by omega⟩
  simpa [zeroPadLin, i.isLt] using hi

lemma wt_zeroPadLin {r n : Nat} (hrn : r ≤ n) (v : Fin r → ZMod 2) :
    wt (zeroPadLin hrn v) = wt v := by
  rw [wt_eq_card_filter, wt_eq_card_filter]
  refine Finset.card_bij (fun (j : Fin n) hj => ⟨j.val, by
      have hne := (Finset.mem_filter.mp hj).2
      by_contra hge
      exact hne (by simp [zeroPadLin, hge])⟩)
    (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hjr : j.val < r := by
        by_contra hge
        exact hj (by simp [zeroPadLin, hge])
      simpa [zeroPadLin, hjr] using hj)
    (fun j1 _ j2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun i hi => by
      refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [zeroPadLin, i.isLt] using hi)

/-- Apply even-weight Hamming sphere-packing at ANY padded length `n ≥ r`! -/
theorem hamming_even_of_pad {r n : Nat} (hrn : r ≤ n) (hn : 0 < n)
    (C : Submodule (ZMod 2) (Fin r → ZMod 2)) (t : Nat)
    (hd : ∀ c ∈ C, c ≠ 0 → 2 * t + 2 ≤ wt c) :
    2 ^ Module.finrank (ZMod 2) C * (∑ i ∈ Finset.range (t + 1), (n - 1).choose i) ≤
      2 ^ (n - 1) := by
  let f := zeroPadLin hrn
  let Cpad := C.map f
  have hker : LinearMap.ker (f.domRestrict C) = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro ⟨c, hc⟩ hmem; rw [LinearMap.mem_ker] at hmem
    exact Subtype.ext (zeroPadLin_injective hrn (by simpa using hmem))
  have hfin : Module.finrank (ZMod 2) Cpad = Module.finrank (ZMod 2) C := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict C)
    rw [hker, finrank_bot, add_zero] at h1
    have hrng : LinearMap.range (f.domRestrict C) = Cpad := by ext y; simp [Cpad, Submodule.mem_map]
    rw [← hrng, h1]
  have hd_pad : ∀ y ∈ Cpad, y ≠ 0 → 2 * t + 2 ≤ wt y := by
    rintro y ⟨c, hc, rfl⟩ hy
    have hc_ne : c ≠ 0 := fun h => hy (by simp [h])
    rw [wt_zeroPadLin]; exact hd c hc hc_ne
  have hsp := hamming_sphere_packing_even Cpad t (by simpa [Fintype.card_fin] using hn) hd_pad
  simpa [hfin, Fintype.card_fin] using hsp

/-- Pascal lower bound on Hamming ball volume: `n.choose k ≤ ∑ i ∈ range (k + 1), (n - 1).choose i`. -/
lemma choose_le_sum_range_pred {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    n.choose k ≤ ∑ i ∈ Finset.range (k + 1), (n - 1).choose i := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have h1 : (n' + 1).choose (k' + 1) = n'.choose k' + n'.choose (k' + 1) := Nat.choose_succ_succ n' k'
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
  omega

/-- Clean direct proof of `choose_step_top` via `Nat.add_one_mul_choose_eq` and `Nat.choose_symm`. -/
lemma choose_step_top (n r : Nat) (hr : r ≤ n) :
    (n + 1 - r) * (n + 1).choose r = (n + 1) * n.choose r := by
  have hsym1 : (n + 1).choose (n - r + 1) = (n + 1).choose r := by
    rw [← Nat.choose_symm (by omega : r ≤ n + 1)]
    congr 1; omega
  have hsym2 : n.choose (n - r) = n.choose r := Nat.choose_symm hr
  have hmain := Nat.add_one_mul_choose_eq n (n - r)
  rw [hsym1, hsym2] at hmain
  have hsub : n + 1 - r = n - r + 1 := by omega
  rw [hsub]; linarith

/-- 7-step binomial identity: relating `(7 * k + 6).choose (k + 1)` to `(7 * k - 1).choose k`. -/
lemma choose_seven_step (k : Nat) (hk : 1 ≤ k) :
    (k + 1) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) * (6 * k) *
      (7 * k + 6).choose (k + 1) =
    (7 * k + 6) * (7 * k + 5) * (7 * k + 4) * (7 * k + 3) * (7 * k + 2) * (7 * k + 1) * (7 * k) *
      (7 * k - 1).choose k := by
  have h0 : (k + 1) * (7 * k).choose (k + 1) = (7 * k) * (7 * k - 1).choose k := by
    have := Nat.add_one_mul_choose_eq (7 * k - 1) k
    have h7 : 7 * k - 1 + 1 = 7 * k := by omega
    rw [h7] at this; linarith
  have h1 := choose_step_top (7 * k) (k + 1) (by omega)
  have h2 := choose_step_top (7 * k + 1) (k + 1) (by omega)
  have h3 := choose_step_top (7 * k + 2) (k + 1) (by omega)
  have h4 := choose_step_top (7 * k + 3) (k + 1) (by omega)
  have h5 := choose_step_top (7 * k + 4) (k + 1) (by omega)
  have h6 := choose_step_top (7 * k + 5) (k + 1) (by omega)
  have s1 : 7 * k + 1 - (k + 1) = 6 * k := by omega
  have s2 : 7 * k + 1 + 1 - (k + 1) = 6 * k + 1 := by omega
  have s3 : 7 * k + 2 + 1 - (k + 1) = 6 * k + 2 := by omega
  have s4 : 7 * k + 3 + 1 - (k + 1) = 6 * k + 3 := by omega
  have s5 : 7 * k + 4 + 1 - (k + 1) = 6 * k + 4 := by omega
  have s6 : 7 * k + 5 + 1 - (k + 1) = 6 * k + 5 := by omega
  rw [s1] at h1; rw [s2] at h2; rw [s3] at h3; rw [s4] at h4; rw [s5] at h5; rw [s6] at h6
  -- Chain the 7 scalar identities by linear arithmetic in Nat (via Int/ring)
  zify at h0 h1 h2 h3 h4 h5 h6 ⊢
  linear_combination
    (k + 1 : ℤ) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) * (6 * k) * h6 +
    (k + 1 : ℤ) * (7 * k + 6) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) * (6 * k) * h5 +
    (k + 1 : ℤ) * (7 * k + 6) * (7 * k + 5) * (6 * k + 2) * (6 * k + 1) * (6 * k) * h4 +
    (k + 1 : ℤ) * (7 * k + 6) * (7 * k + 5) * (7 * k + 4) * (6 * k + 1) * (6 * k) * h3 +
    (k + 1 : ℤ) * (7 * k + 6) * (7 * k + 5) * (7 * k + 4) * (7 * k + 3) * (6 * k) * h2 +
    (k + 1 : ℤ) * (7 * k + 6) * (7 * k + 5) * (7 * k + 4) * (7 * k + 3) * (7 * k + 2) * h1 +
    (7 * k + 6 : ℤ) * (7 * k + 5) * (7 * k + 4) * (7 * k + 3) * (7 * k + 2) * (7 * k + 1) * h0

/-- 7-step binomial identity for `(7 * k).choose k`: relating `(7*(k+1)).choose (k+1)` to `(7*k).choose k`. -/
lemma choose_seven_step_exact (k : Nat) (hk : 1 ≤ k) :
    (k + 1) * (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) *
      (7 * (k + 1)).choose (k + 1) =
    (7 * k + 7) * (7 * k + 6) * (7 * k + 5) * (7 * k + 4) * (7 * k + 3) * (7 * k + 2) * (7 * k + 1) *
      (7 * k).choose k := by
  have h0 : (k + 1) * (7 * k + 1).choose (k + 1) = (7 * k + 1) * (7 * k).choose k := by
    have := Nat.add_one_mul_choose_eq (7 * k) k; linarith
  have h1 := choose_step_top (7 * k + 1) (k + 1) (by omega)
  have h2 := choose_step_top (7 * k + 2) (k + 1) (by omega)
  have h3 := choose_step_top (7 * k + 3) (k + 1) (by omega)
  have h4 := choose_step_top (7 * k + 4) (k + 1) (by omega)
  have h5 := choose_step_top (7 * k + 5) (k + 1) (by omega)
  have h6 := choose_step_top (7 * k + 6) (k + 1) (by omega)
  have s1 : 7 * k + 1 + 1 - (k + 1) = 6 * k + 1 := by omega
  have s2 : 7 * k + 2 + 1 - (k + 1) = 6 * k + 2 := by omega
  have s3 : 7 * k + 3 + 1 - (k + 1) = 6 * k + 3 := by omega
  have s4 : 7 * k + 4 + 1 - (k + 1) = 6 * k + 4 := by omega
  have s5 : 7 * k + 5 + 1 - (k + 1) = 6 * k + 5 := by omega
  have s6 : 7 * k + 6 + 1 - (k + 1) = 6 * k + 6 := by omega
  rw [s1] at h1; rw [s2] at h2; rw [s3] at h3; rw [s4] at h4; rw [s5] at h5; rw [s6] at h6
  have h7eq : 7 * (k + 1) = 7 * k + 6 + 1 := by omega
  rw [h7eq]
  zify at h0 h1 h2 h3 h4 h5 h6 ⊢
  linear_combination
    (k + 1 : ℤ) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) * h6 +
    (k + 1 : ℤ) * (7 * k + 7) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) * h5 +
    (k + 1 : ℤ) * (7 * k + 7) * (7 * k + 6) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) * h4 +
    (k + 1 : ℤ) * (7 * k + 7) * (7 * k + 6) * (7 * k + 5) * (6 * k + 2) * (6 * k + 1) * h3 +
    (k + 1 : ℤ) * (7 * k + 7) * (7 * k + 6) * (7 * k + 5) * (7 * k + 4) * (6 * k + 1) * h2 +
    (k + 1 : ℤ) * (7 * k + 7) * (7 * k + 6) * (7 * k + 5) * (7 * k + 4) * (7 * k + 3) * h1 +
    (7 * k + 7 : ℤ) * (7 * k + 6) * (7 * k + 5) * (7 * k + 4) * (7 * k + 3) * (7 * k + 2) * h0

/-- Polynomial ratio bound: for all `k ≥ 5`, `16 * (k+1) * ∏_{j=0}^5 (6k+j) ≤ ∏_{j=0}^6 (7k+j)`. -/
lemma poly_ratio_ge5 (k : Nat) (hk : 5 ≤ k) :
    16 * ((k + 1) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) * (6 * k)) ≤
    (7 * k + 6) * (7 * k + 5) * (7 * k + 4) * (7 * k + 3) * (7 * k + 2) * (7 * k + 1) * (7 * k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  zify
  have hm : (0 : ℤ) ≤ m := by positivity
  have hdiff :
      ((7 * (5 + m : ℤ) + 6) * (7 * (5 + m) + 5) * (7 * (5 + m) + 4) * (7 * (5 + m) + 3) *
       (7 * (5 + m) + 2) * (7 * (5 + m) + 1) * (7 * (5 + m))) -
      16 * (((5 + m : ℤ) + 1) * (6 * (5 + m) + 5) * (6 * (5 + m) + 4) * (6 * (5 + m) + 3) *
            (6 * (5 + m) + 2) * (6 * (5 + m) + 1) * (6 * (5 + m))) =
      1116158400 + m * 3196910040 + m ^ 2 * 2742414962 + m ^ 3 * 1142354983 +
      m ^ 4 * 265825700 + m ^ 5 * 35498890 + m ^ 6 * 2554538 + m ^ 7 * 77047 := by ring
  nlinarith [pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7]

/-- Polynomial ratio bound: for all `k ≥ 16`, `16 * (k+1) * ∏_{j=1}^6 (6k+j) ≤ ∏_{j=1}^7 (7k+j)`. -/
lemma poly_ratio_exact_ge16 (k : Nat) (hk : 16 ≤ k) :
    16 * ((k + 1) * (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)) ≤
    (7 * k + 7) * (7 * k + 6) * (7 * k + 5) * (7 * k + 4) * (7 * k + 3) * (7 * k + 2) * (7 * k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  zify
  have hm : (0 : ℤ) ≤ m := by positivity
  have hdiff :
      ((7 * (16 + m : ℤ) + 7) * (7 * (16 + m) + 6) * (7 * (16 + m) + 5) * (7 * (16 + m) + 4) *
       (7 * (16 + m) + 3) * (7 * (16 + m) + 2) * (7 * (16 + m) + 1)) -
      16 * (((16 + m : ℤ) + 1) * (6 * (16 + m) + 6) * (6 * (16 + m) + 5) * (6 * (16 + m) + 4) *
            (6 * (16 + m) + 3) * (6 * (16 + m) + 2) * (6 * (16 + m) + 1)) =
      18619911540720 + m * 8342376028500 + m ^ 2 * 1596338966876 + m ^ 3 * 169178839783 +
      m ^ 4 * 10727789960 + m ^ 5 * 407129230 + m ^ 6 * 8564204 + m ^ 7 * 77047 := by ring
  nlinarith [pow_nonneg hm 2, pow_nonneg hm 3, pow_nonneg hm 4, pow_nonneg hm 5, pow_nonneg hm 6, pow_nonneg hm 7]

/-- Helper for `binom_seven_k_gt` on `k = 5 + d`. -/
lemma binom_seven_k_ge5 (d : Nat) :
    2 ^ (4 * (5 + d) - 2) < (7 * (5 + d) - 1).choose (5 + d) := by
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    set n := 5 + d
    have hadd : 5 + (d + 1) = n + 1 := by omega
    rw [hadd]
    have hstep := choose_seven_step n (by omega)
    have hpoly := poly_ratio_ge5 n (by omega)
    set D := (n + 1) * (6 * n + 5) * (6 * n + 4) * (6 * n + 3) * (6 * n + 2) * (6 * n + 1) * (6 * n)
    set N := (7 * n + 6) * (7 * n + 5) * (7 * n + 4) * (7 * n + 3) * (7 * n + 2) * (7 * n + 1) * (7 * n)
    have hpow : 2 ^ (4 * (n + 1) - 2) = 16 * 2 ^ (4 * n - 2) := by
      have he : 4 * (n + 1) - 2 = (4 * n - 2) + 4 := by omega
      rw [he, Nat.pow_add]; ring
    have hidx : 7 * (n + 1) - 1 = 7 * n + 6 := by omega
    rw [hpow, hidx]
    have hlt : D * (16 * 2 ^ (4 * n - 2)) < D * (7 * n + 6).choose (n + 1) := by
      calc D * (16 * 2 ^ (4 * n - 2))
          = (16 * D) * 2 ^ (4 * n - 2) := by ring
        _ ≤ N * 2 ^ (4 * n - 2) := Nat.mul_le_mul_right _ hpoly
        _ < N * (7 * n - 1).choose n := Nat.mul_lt_mul_of_pos_left ih (by positivity)
        _ = D * (7 * n + 6).choose (n + 1) := hstep.symm
    exact Nat.lt_of_mul_lt_mul_left hlt

/-- Universal binomial inequality: for ALL `k ≥ 1`, `2 ^ (4 * k - 2) < (7 * k - 1).choose k`. -/
theorem binom_seven_k_gt (k : Nat) (hk : 1 ≤ k) :
    2 ^ (4 * k - 2) < (7 * k - 1).choose k := by
  by_cases h5 : k ≤ 5
  · interval_cases k <;> decide +kernel
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ k by omega)
    exact binom_seven_k_ge5 d

/-- Helper for `binom_seven_k_plus1_gt` on `k = 16 + d`. -/
lemma binom_seven_k_plus1_ge16 (d : Nat) :
    2 ^ (4 * (16 + d) - 1) < (7 * (16 + d)).choose (16 + d) := by
  induction d with
  | zero => decide +kernel
  | succ d ih =>
    set n := 16 + d
    have hadd : 16 + (d + 1) = n + 1 := by omega
    rw [hadd]
    have hstep := choose_seven_step_exact n (by omega)
    have hpoly := poly_ratio_exact_ge16 n (by omega)
    set D := (n + 1) * (6 * n + 6) * (6 * n + 5) * (6 * n + 4) * (6 * n + 3) * (6 * n + 2) * (6 * n + 1)
    set N := (7 * n + 7) * (7 * n + 6) * (7 * n + 5) * (7 * n + 4) * (7 * n + 3) * (7 * n + 2) * (7 * n + 1)
    have hpow : 2 ^ (4 * (n + 1) - 1) = 16 * 2 ^ (4 * n - 1) := by
      have he : 4 * (n + 1) - 1 = (4 * n - 1) + 4 := by omega
      rw [he, Nat.pow_add]; ring
    rw [hpow]
    have hlt : D * (16 * 2 ^ (4 * n - 1)) < D * (7 * (n + 1)).choose (n + 1) := by
      calc D * (16 * 2 ^ (4 * n - 1))
          = (16 * D) * 2 ^ (4 * n - 1) := by ring
        _ ≤ N * 2 ^ (4 * n - 1) := Nat.mul_le_mul_right _ hpoly
        _ < N * (7 * n).choose n := Nat.mul_lt_mul_of_pos_left ih (by positivity)
        _ = D * (7 * (n + 1)).choose (n + 1) := hstep.symm
    exact Nat.lt_of_mul_lt_mul_left hlt

/-- Universal asymptotic binomial inequality: for ALL `k ≥ 16`, `2 ^ (4 * k - 1) < (7 * k).choose k`. -/
theorem binom_seven_k_plus1_gt (k : Nat) (hk : 16 ≤ k) :
    2 ^ (4 * k - 1) < (7 * k).choose k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact binom_seven_k_plus1_ge16 d

/-- Bridge `NoZeroDivisors k target` (Bool) to `ZMod 2` bilinear no-zero-divisors. -/
lemma nodiv_zmod2_of_bool (k : Nat) (target : List Nat) (h : TensorNoZeroDivisors k target) :
    ∀ a b : Fin k → ZMod 2, a ≠ 0 → b ≠ 0 →
      ∃ l : Fin k, ∑ i : Fin k, ∑ j : Fin k,
        a i * b j * boolToZ2 (symTensorAt target i.val (k + j.val) (2 * k + l.val)) ≠ 0 := by
  intro a b ha hb
  let aB : Fin k → Bool := fun i => decide (a i ≠ 0)
  let bB : Fin k → Bool := fun j => decide (b j ≠ 0)
  have ha_ex : ∃ i, aB i = true := by
    by_contra hall; push Not at hall
    apply ha; ext i
    have hi := hall i; simp [aB] at hi; exact hi
  have hb_ex : ∃ j, bB j = true := by
    by_contra hall; push Not at hall
    apply hb; ext j
    have hj := hall j; simp [bB] at hj; exact hj
  obtain ⟨l, hl⟩ := h aB bB ha_ex hb_ex
  refine ⟨l, ?_⟩
  have hinner : ∀ (i : Fin k) (acc : Bool),
      boolToZ2 ((List.range k).foldl (fun acc2 j =>
        xor acc2 (if h1 : i.val < k then if h2 : j < k then
          aB ⟨i.val, h1⟩ && bB ⟨j, h2⟩ && symTensorAt target i.val (k + j) (2 * k + l.val)
        else false else false)) acc) =
      boolToZ2 acc + ∑ j : Fin k, a i * b j * boolToZ2 (symTensorAt target i.val (k + j.val) (2 * k + l.val)) := by
    intro i acc
    rw [foldl_range_xor]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [i.isLt, j.isLt, dite_true, Fin.eta, boolToZ2_and]
    congr 1; congr 1
    · by_cases h0 : a i = 0
      · simp [aB, h0, boolToZ2_false]
      · have h1 := zmod2_eq_one_of_ne_zero (a i) h0
        simp [aB, h0, h1, boolToZ2_true]
    · by_cases h0 : b j = 0
      · simp [bB, h0, boolToZ2_false]
      · have h1 := zmod2_eq_one_of_ne_zero (b j) h0
        simp [bB, h0, h1, boolToZ2_true]
  have houter : ∀ (n : Nat) (hn : n ≤ k) (init : Bool),
      boolToZ2 ((List.range n).foldl (fun acc i =>
        (List.range k).foldl (fun acc2 j =>
          xor acc2 (if h1 : i < k then if h2 : j < k then
            aB ⟨i, h1⟩ && bB ⟨j, h2⟩ && symTensorAt target i (k + j) (2 * k + l.val)
          else false else false)) acc) init) =
      boolToZ2 init + ∑ i : Fin n, ∑ j : Fin k,
        a ⟨i.val, by omega⟩ * b j * boolToZ2 (symTensorAt target i.val (k + j.val) (2 * k + l.val)) := by
    intro n
    induction n with
    | zero => intro _ init; simp
    | succ n ih =>
      intro hn init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.sum_univ_castSucc]
      rw [hinner ⟨n, by omega⟩, ih (by omega) init, add_assoc]
      simp only [Fin.val_castSucc, Fin.val_last]
  have htot := houter k le_rfl false
  rw [hl, boolToZ2_true, boolToZ2_false, zero_add] at htot
  rw [← htot]; exact one_ne_zero

/-- Universal parametric beyond-isotropy theorem: `∀ k ≥ 1, 7 * k ≤ cols.length`. -/
theorem gf2k_universal_seven_k_proof
    (k : Nat) (hk : 1 ≤ k) (target cols : List Nat)
    (h_tri : IsTripartite k target)
    (h_nodiv : TensorNoZeroDivisors k target)
    (h_sig : HasSameSignature (3 * k) target cols) :
    7 * k ≤ cols.length := by
  obtain ⟨C, hfin, _, hd⟩ := tripartite_slice_rank_code k (by omega) target cols h_sig h_tri
    (nodiv_zmod2_of_bool k target h_nodiv)
  by_contra hlt
  have hle : cols.length ≤ 7 * k - 1 := by omega
  have hsp := hamming_even_of_pad hle (by omega) C k hd
  rw [hfin] at hsp
  have hpas := choose_le_sum_range_pred (n := 7 * k - 1) (k := k) (by omega) hk
  have hgt := binom_seven_k_gt k hk
  have h1 : 2 ^ (3 * k) * (7 * k - 1).choose k ≤ 2 ^ (7 * k - 2) := by
    have hsub : 7 * k - 1 - 1 = 7 * k - 2 := by omega
    rw [hsub] at hsp
    exact (Nat.mul_le_mul_left _ hpas).trans hsp
  have h2 : 2 ^ (7 * k - 2) < 2 ^ (3 * k) * (7 * k - 1).choose k := by
    have he : 7 * k - 2 = 3 * k + (4 * k - 2) := by omega
    rw [he, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left hgt (Nat.pow_pos (by omega))
  omega

/-- Universal asymptotic beyond-isotropy theorem: `∀ k ≥ 16, 7 * k + 1 ≤ cols.length`. -/
theorem gf2k_universal_seven_k_plus_one_proof
    (k : Nat) (hk : 16 ≤ k) (target cols : List Nat)
    (h_tri : IsTripartite k target)
    (h_nodiv : TensorNoZeroDivisors k target)
    (h_sig : HasSameSignature (3 * k) target cols) :
    7 * k + 1 ≤ cols.length := by
  obtain ⟨C, hfin, _, hd⟩ := tripartite_slice_rank_code k (by omega) target cols h_sig h_tri
    (nodiv_zmod2_of_bool k target h_nodiv)
  by_contra hlt
  have hle : cols.length ≤ 7 * k := by omega
  have hsp := hamming_even_of_pad hle (by omega) C k hd
  rw [hfin] at hsp
  have hpas := choose_le_sum_range_pred (n := 7 * k) (k := k) (by omega) (by omega)
  have hgt := binom_seven_k_plus1_gt k hk
  have h1 : 2 ^ (3 * k) * (7 * k).choose k ≤ 2 ^ (7 * k - 1) :=
    (Nat.mul_le_mul_left _ hpas).trans hsp
  have h2 : 2 ^ (7 * k - 1) < 2 ^ (3 * k) * (7 * k).choose k := by
    have he : 7 * k - 1 = 3 * k + (4 * k - 1) := by omega
    rw [he, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left hgt (Nat.pow_pos (by omega))
  omega

/-- Generic 1-step residual bound for self-orthogonal `[n, K, ≥ d]` codes! Handles `gf2p2 ≥ 16`, `gf2p4 ≥ 30`, `gf2p6 ≥ 44`! -/
theorem code_ge_of_res1Fail {ι : Type u} [Fintype ι]
    (C : Submodule (ZMod 2) (ι → ZMod 2))
    (K d B : Nat) (hK : 2 ≤ K) (hB : 1 ≤ B)
    (hfin : Module.finrank (ZMod 2) C = K)
    (hso : ∀ u ∈ C, ∀ v ∈ C, ∑ i : ι, u i * v i = 0)
    (hd : ∀ c ∈ C, c ≠ 0 → d ≤ wt c)
    (hfail_all : (List.range B).all (fun n => checkRes1Fail n K d) = true) :
    B ≤ Fintype.card ι := by
  by_contra hlt
  simp only [List.all_eq_true, List.mem_range] at hfail_all
  have hchk := hfail_all (Fintype.card ι) (by omega)
  obtain ⟨w₀, ι', _, C', hw_ge, hw_le, ⟨c₀, hc₀, _, hwt0⟩, hcard', hfin', hmin', heven'⟩ :=
    exists_residual_code C (by omega) d hd
  have hw_even : Even w₀ := by
    rw [← hwt0]; apply even_of_zmod2_eq_zero; rw [wt_cast_zmod2]
    have hsq : ∑ i : ι, c₀ i = ∑ i : ι, c₀ i * c₀ i := Finset.sum_congr rfl fun i _ => (zmod2_mul_self _).symm
    rw [hsq, hso c₀ hc₀ c₀ hc₀]
  have hd1 : ∀ y ∈ C', y ≠ 0 → 2 * ((w₀ + 3) / 4) ≤ wt y := by
    intro y hy hne; have h2 := hmin' y hy hne; rcases heven' hso y hy with ⟨m, hm⟩; omega
  have hok := hammingOk_of_code C' (by omega) (2 * ((w₀ + 3) / 4)) hd1
  rw [hcard', hfin', hfin] at hok
  unfold checkRes1Fail at hchk; simp only [List.all_eq_true, List.mem_range] at hchk
  have hfail := hchk w₀ (by omega)
  have hmod0 : w₀ % 2 = 0 := by rcases hw_even with ⟨m, rfl⟩; omega
  have hnotlt : ¬ (w₀ < d) := by omega
  simp [hnotlt, hmod0] at hfail
  rw [hfail] at hok; exact Bool.noConfusion hok

/-- Blazing-fast left-inverse matrix verifier for `NoZeroDivisors` (`O(2^k * k^3)` pure GMP!).
    For every `a_mask ∈ [1, 2^k)`, checks `W_a * M_a = I_k` over `F_2`! -/
def checkInvWitness (k : Nat) (tbl : List (List (List Bool)))
    (invs : Array (Array (Array Bool))) : Bool :=
  let pow2 := Array.ofFn (n := k) fun i : Fin k => 2 ^ i.val
  (List.range (2 ^ k - 1)).all fun a0 =>
    let aMask := a0 + 1
    let wa := invs.getD aMask #[]
    let ma := Array.ofFn (n := k) fun l : Fin k =>
      Array.ofFn (n := k) fun j : Fin k =>
        (List.range k).foldl (fun acc i =>
          if bitPow aMask (pow2.getD i 0) then
            xor acc (((tbl.getD i []).getD j.val []).getD l.val false)
          else acc) false
    (List.range k).all fun r =>
      let wr := wa.getD r #[]
      (List.range k).all fun c =>
        let prod := (List.range k).foldl (fun acc l =>
          xor acc (wr.getD l false && (ma.getD l #[]).getD c false)) false
        prod == (r == c)

/-- Pack `a : Fin k → ZMod 2` into its `Nat` bitmask `< 2^k` (strictly positive when `a ≠ 0`). -/
def packZ2Mask : ∀ (n : Nat), (Fin n → ZMod 2) → Nat
  | 0, _ => 0
  | n + 1, v => packZ2Mask n (fun i => v i.castSucc) + (if v ⟨n, by omega⟩ = 0 then 0 else 2 ^ n)

lemma packZ2Mask_lt (n : Nat) (v : Fin n → ZMod 2) : packZ2Mask n v < 2 ^ n := by
  induction n with
  | zero => simp [packZ2Mask]
  | succ n ih =>
    simp only [packZ2Mask, Nat.pow_succ]
    have := ih (fun i => v i.castSucc)
    split_ifs <;> omega

lemma packZ2Mask_bitPow (n : Nat) (v : Fin n → ZMod 2) (i : Fin n) :
    bitPow (packZ2Mask n v) (2 ^ i.val) = decide (v i ≠ 0) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [packZ2Mask]
    by_cases hin : i.val = n
    · have hi : i = ⟨n, by omega⟩ := Fin.ext hin
      rw [hi]
      have hlt := packZ2Mask_lt n (fun j => v j.castSucc)
      have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
      unfold bitPow
      by_cases hv : v ⟨n, by omega⟩ = 0
      · simp [hv, Nat.div_eq_of_lt hlt]
      · simp only [hv, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]
        rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]; simp
    · have hilt : i.val < n := by omega
      have hih := ih (fun j => v j.castSucc) ⟨i.val, hilt⟩
      have hpow : ∃ d, 2 ^ n = 2 ^ i.val * (2 * 2 ^ d) := by
        set iv := i.val
        have hle : iv + 1 ≤ n := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        refine ⟨d, ?_⟩
        rw [hd, Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
      rcases hpow with ⟨d, hd⟩
      unfold bitPow at hih ⊢
      have heq : (packZ2Mask n (fun j => v j.castSucc) + (if v ⟨n, by omega⟩ = 0 then 0 else 2 ^ n)) / 2 ^ i.val % 2 =
          packZ2Mask n (fun j => v j.castSucc) / 2 ^ i.val % 2 := by
        by_cases hv : v ⟨n, by omega⟩ = 0
        · simp [hv]
        · simp only [hv, ↓reduceIte]
          rw [hd, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_left]
      rw [heq]
      simpa using hih

lemma packZ2Mask_pos_of_ne_zero (n : Nat) (v : Fin n → ZMod 2) (hv : v ≠ 0) :
    0 < packZ2Mask n v := by
  by_contra h0
  have hzero : packZ2Mask n v = 0 := by omega
  apply hv; ext i
  have hb := packZ2Mask_bitPow n v i
  rw [hzero] at hb
  simp [bitPow] at hb
  exact hb

lemma nodiv_zmod2_of_invWitness (k : Nat) (cols : List Nat)
    (tbl : List (List (List Bool))) (invs : Array (Array (Array Bool)))
    (htbl : sliceTable k cols = tbl)
    (hinv : checkInvWitness k tbl invs = true) :
    ∀ a b : Fin k → ZMod 2, a ≠ 0 → b ≠ 0 →
      ∃ l : Fin k, ∑ i : Fin k, ∑ j : Fin k,
        a i * b j * boolToZ2 (symTensorAt cols i.val (k + j.val) (2 * k + l.val)) ≠ 0 := by
  intro a b ha hb
  have ha_pos : 0 < packZ2Mask k a := packZ2Mask_pos_of_ne_zero k a ha
  have ha_lt : packZ2Mask k a < 2 ^ k := packZ2Mask_lt k a
  let aMask := packZ2Mask k a
  unfold checkInvWitness at hinv
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hinv
  have hwa := hinv (aMask - 1) (by omega)
  have ham : aMask - 1 + 1 = aMask := by omega
  simp only [ham] at hwa
  -- Define Ma[l, j] = ∑ i, a i * T[i, j, l] and Wa[r, l] = boolToZ2 (invs[aMask][r][l])
  let T : Fin k → Fin k → Fin k → ZMod 2 :=
    fun i j l => boolToZ2 (symTensorAt cols i.val (k + j.val) (2 * k + l.val))
  let Ma : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun l j => ∑ i : Fin k, a i * T i j l
  let Wa : Matrix (Fin k) (Fin k) (ZMod 2) :=
    Matrix.of fun r l => boolToZ2 (((invs.getD aMask #[]).getD r.val #[]).getD l.val false)
  have htbl_get : ∀ i j l : Fin k,
      (((tbl.getD i.val []).getD j.val []).getD l.val false) = symTensorAt cols i.val (k + j.val) (2 * k + l.val) := by
    intro i j l; rw [← htbl]; unfold sliceTable
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
      i.isLt, j.isLt, l.isLt, Option.map_some, Option.getD_some]
    rw [symTensorAt_eq_filter2]
  have hma_eq : ∀ l j : Fin k,
      boolToZ2 ((List.range k).foldl (fun acc i =>
        if bitPow aMask ((Array.ofFn (n := k) fun i : Fin k => 2 ^ i.val).getD i 0) then
          xor acc (((tbl.getD i []).getD j.val []).getD l.val false)
        else acc) false) = Ma l j := by
    intro l j
    have hfn : (fun acc i => if bitPow aMask ((Array.ofFn (n := k) fun i : Fin k => 2 ^ i.val).getD i 0) then
        xor acc (((tbl.getD i []).getD j.val []).getD l.val false) else acc) =
      (fun acc i => xor acc (bitPow aMask ((Array.ofFn (n := k) fun i : Fin k => 2 ^ i.val).getD i 0) &&
        (((tbl.getD i []).getD j.val []).getD l.val false))) := by
      funext acc i; cases bitPow aMask _ <;> simp
    rw [hfn, foldl_range_xor, boolToZ2_false, zero_add]
    simp only [Ma, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [boolToZ2_and, htbl_get i j l]
    have hp : (Array.ofFn (n := k) fun x : Fin k => 2 ^ x.val).getD i.val 0 = 2 ^ i.val := by
      simp [Array.getD, i.isLt]
    rw [hp, packZ2Mask_bitPow k a i]
    congr 1
    by_cases h0 : a i = 0
    · simp [h0, boolToZ2_false]
    · rw [zmod2_eq_one_of_ne_zero (a i) h0]; simp [boolToZ2_true]
  have hWM : Wa * Ma = 1 := by
    ext r c
    have hrc := hwa r.val r.isLt c.val c.isLt
    have hbool := congrArg boolToZ2 hrc
    rw [foldl_range_xor, boolToZ2_false, zero_add] at hbool
    simp only [Matrix.mul_apply, Matrix.one_apply, Wa, Matrix.of_apply]
    have hsum_eq : ∑ l : Fin k, boolToZ2 (((invs.getD aMask #[]).getD r.val #[]).getD l.val false) * Ma l c =
        ∑ l : Fin k, boolToZ2 (((invs.getD aMask #[]).getD r.val #[]).getD l.val false &&
          ((Array.ofFn (n := k) fun l : Fin k => Array.ofFn (n := k) fun j : Fin k =>
            (List.range k).foldl (fun acc i =>
              if bitPow aMask ((Array.ofFn (n := k) fun i : Fin k => 2 ^ i.val).getD i 0) then
                xor acc (((tbl.getD i []).getD j.val []).getD l.val false)
              else acc) false).getD l.val #[]).getD c.val false) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [boolToZ2_and, ← hma_eq l c]
      congr 1
      simp [Array.getD, l.isLt, c.isLt]
    rw [hsum_eq, hbool]
    by_cases hrc_eq : r = c
    · subst hrc_eq; simp [boolToZ2_true]
    · have hne : (r.val == c.val) = false := beq_eq_false_iff_ne.mpr (fun h => hrc_eq (Fin.ext h))
      simp [hrc_eq, hne, boolToZ2_false]
  -- Since Wa * Ma = 1 and b ≠ 0, Ma * b ≠ 0!
  have hMab_ne : Ma.mulVec b ≠ 0 := by
    intro h0
    have h1 : Wa.mulVec (Ma.mulVec b) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hWM, Matrix.one_mulVec] at h1
    exact hb h1
  have hex : ∃ l : Fin k, Ma.mulVec b l ≠ 0 := by
    by_contra h; push Not at h; exact hMab_ne (funext h)
  obtain ⟨l, hl⟩ := hex
  refine ⟨l, ?_⟩
  have heq : ∑ i : Fin k, ∑ j : Fin k, a i * b j * T i j l = Ma.mulVec b l := by
    simp only [Ma, Matrix.mulVec, dotProduct, Matrix.of_apply]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [heq]; exact hl

/-- Also convert `checkNoDiv` into `NoZeroDivisors k target` (Bool) so `gf2p3` directly instantiates the universal `7*k` theorem! -/
lemma nodiv_bool_of_invWitness (k : Nat) (cols : List Nat)
    (tbl : List (List (List Bool))) (invs : Array (Array (Array Bool)))
    (htbl : sliceTable k cols = tbl)
    (hinv : checkInvWitness k tbl invs = true) :
    TensorNoZeroDivisors k cols := by
  have hz := nodiv_zmod2_of_invWitness k cols tbl invs htbl hinv
  intro aB bB ⟨i0, hi0⟩ ⟨j0, hj0⟩
  let a : Fin k → ZMod 2 := fun i => boolToZ2 (aB i)
  let b : Fin k → ZMod 2 := fun j => boolToZ2 (bB j)
  have ha : a ≠ 0 := by intro h; have := congrFun h i0; simp [a, hi0, boolToZ2_true] at this
  have hb : b ≠ 0 := by intro h; have := congrFun h j0; simp [b, hj0, boolToZ2_true] at this
  obtain ⟨l, hl⟩ := hz a b ha hb
  refine ⟨l, ?_⟩
  by_contra hf
  have hfalse : ((List.range k).foldl (fun acc i =>
      (List.range k).foldl (fun acc2 j =>
        xor acc2 (if h1 : i < k then if h2 : j < k then
          aB ⟨i, h1⟩ && bB ⟨j, h2⟩ && symTensorAt cols i (k + j) (2 * k + l.val)
        else false else false)) acc) false) = false := by
    cases h : ((List.range k).foldl _ false) <;> simp_all
  have hinner : ∀ (i : Fin k) (acc : Bool),
      boolToZ2 ((List.range k).foldl (fun acc2 j =>
        xor acc2 (if h1 : i.val < k then if h2 : j < k then
          aB ⟨i.val, h1⟩ && bB ⟨j, h2⟩ && symTensorAt cols i.val (k + j) (2 * k + l.val)
        else false else false)) acc) =
      boolToZ2 acc + ∑ j : Fin k, a i * b j * boolToZ2 (symTensorAt cols i.val (k + j.val) (2 * k + l.val)) := by
    intro i acc; rw [foldl_range_xor]; congr 1
    refine Finset.sum_congr rfl fun j _ => by simp [a, b, i.isLt, j.isLt, boolToZ2_and]
  have houter : ∀ (n : Nat) (hn : n ≤ k) (init : Bool),
      boolToZ2 ((List.range n).foldl (fun acc i =>
        (List.range k).foldl (fun acc2 j =>
          xor acc2 (if h1 : i < k then if h2 : j < k then
            aB ⟨i, h1⟩ && bB ⟨j, h2⟩ && symTensorAt cols i (k + j) (2 * k + l.val)
          else false else false)) acc) init) =
      boolToZ2 init + ∑ i : Fin n, ∑ j : Fin k,
        a ⟨i.val, by omega⟩ * b j * boolToZ2 (symTensorAt cols i.val (k + j.val) (2 * k + l.val)) := by
    intro n
    induction n with
    | zero => intro _ init; simp
    | succ n ih =>
      intro hn init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.sum_univ_castSucc]
      rw [hinner ⟨n, by omega⟩, ih (by omega) init, add_assoc]
      simp only [Fin.val_castSucc, Fin.val_last]
  have htot := houter k le_rfl false
  rw [hfalse, boolToZ2_false, zero_add] at htot
  exact hl htot.symm
/-- Apply a binary linear map `M` (given by `m` row bitmasks `rowMasks`) to a column bitmask `x`. -/
def dotParity (m rowMask x : Nat) : Bool :=
  (List.range m).foldl (fun acc a => xor acc (bitPow rowMask (2 ^ a) && bitPow x (2 ^ a))) false

def applyLinear (m : Nat) (rowMasks : Array Nat) (x : Nat) : Nat :=
  (List.range m).foldl (fun acc r => acc + if dotParity m (rowMasks.getD r 0) x then 2 ^ r else 0) 0

lemma bitPow_applyLinear_aux (m : Nat) (f : Nat → Bool) :
    ∀ (n : Nat) (r : Nat), r < n →
      bitPow ((List.range n).foldl (fun acc i => acc + if f i then 2 ^ i else 0) 0) (2 ^ r) = f r := by
  have hlt : ∀ n : Nat, (List.range n).foldl (fun acc i => acc + if f i then 2 ^ i else 0) 0 < 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ]
      split_ifs <;> omega
  intro n
  induction n with
  | zero => intro r hr; omega
  | succ n ih =>
    intro r hr
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set S := (List.range n).foldl (fun acc i => acc + if f i then 2 ^ i else 0) 0
    have hS : S < 2 ^ n := hlt n
    by_cases hrn : r = n
    · subst hrn
      unfold bitPow
      cases hf : f r
      · simp [Nat.div_eq_of_lt hS]
      · simp only [↓reduceIte]
        rw [Nat.add_div_right _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hS]; simp
    · have hrlt : r < n := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show r + 1 ≤ n by omega)
      have hpow : 2 ^ n = 2 ^ r * (2 * 2 ^ d) := by
        rw [hd, Nat.pow_add, Nat.pow_add, Nat.pow_one, Nat.mul_assoc]
      unfold bitPow
      have heq : (S + if f n then 2 ^ n else 0) / 2 ^ r % 2 = S / 2 ^ r % 2 := by
        cases f n
        · simp
        · simp only [↓reduceIte]
          rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.add_mul_mod_self_left]
      rw [heq]
      exact ih r hrlt

lemma boolToZ2_bitAt_applyLinear (m : Nat) (rowMasks : Array Nat) (x : Nat) (u : Fin m) :
    boolToZ2 (bitAt (applyLinear m rowMasks x) u.val) =
      ∑ a : Fin m, boolToZ2 (bitPow (rowMasks.getD u.val 0) (2 ^ a.val)) * boolToZ2 (bitAt x a.val) := by
  rw [bitAt_eq_bitPow]
  unfold applyLinear
  rw [bitPow_applyLinear_aux m (fun r => dotParity m (rowMasks.getD r 0) x) m u.val u.isLt]
  unfold dotParity
  rw [foldl_range_xor, boolToZ2_false, zero_add]
  refine Finset.sum_congr rfl fun a _ => by rw [boolToZ2_and, bitAt_eq_bitPow]

/-- Linear-change-of-basis covariance of `HasSameSignature`: any linear map `M` on `F_2^m` maps
    signature-equivalent parity lists to signature-equivalent parity lists of the same length. -/
theorem hasSameSignature_mapLinear (m : Nat) (rowMasks : Array Nat) (target cols : List Nat)
    (h : HasSameSignature m target cols) :
    HasSameSignature m (target.map (applyLinear m rowMasks)) (cols.map (applyLinear m rowMasks)) := by
  let M : Fin m → Fin m → ZMod 2 := fun u a => boolToZ2 (bitPow (rowMasks.getD u.val 0) (2 ^ a.val))
  have hS : ∀ (l : List Nat) (u v w : Fin m),
      boolToZ2 (symTensorAt (l.map (applyLinear m rowMasks)) u.val v.val w.val) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
          M u a * M v b * M w c * boolToZ2 (symTensorAt l a.val b.val c.val) := by
    intro l u v w
    rw [boolToZ2_symTensorAt]
    have hlen : (l.map (applyLinear m rowMasks)).length = l.length := List.length_map _
    let X : Fin l.length → Fin m → ZMod 2 := fun t a => boolToZ2 (bitAt l[t] a.val)
    have hbij :
        ∑ t : Fin (l.map (applyLinear m rowMasks)).length,
          boolToZ2 (bitAt (l.map (applyLinear m rowMasks))[t] u.val) *
          boolToZ2 (bitAt (l.map (applyLinear m rowMasks))[t] v.val) *
          boolToZ2 (bitAt (l.map (applyLinear m rowMasks))[t] w.val) =
        ∑ t : Fin l.length,
          (∑ a : Fin m, M u a * X t a) * (∑ b : Fin m, M v b * X t b) * (∑ c : Fin m, M w c * X t c) := by
      refine Finset.sum_bij (fun t _ => ⟨t.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ hEq => Fin.ext (by simpa using congrArg Fin.val hEq))
        (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun t _ => ?_)
      have hget : (l.map (applyLinear m rowMasks))[t] = applyLinear m rowMasks l[t.val] := by
        simp [List.getElem_map]
      rw [hget, boolToZ2_bitAt_applyLinear, boolToZ2_bitAt_applyLinear, boolToZ2_bitAt_applyLinear]
      rfl
    rw [hbij]
    have hexpand : ∀ t : Fin l.length,
        (∑ a : Fin m, M u a * X t a) * (∑ b : Fin m, M v b * X t b) * (∑ c : Fin m, M w c * X t c) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, M u a * M v b * M w c * (X t a * X t b * X t c) := by
      intro t
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : M u a * X t a * (∑ b : Fin m, M v b * X t b) = ∑ b : Fin m, M u a * X t a * (M v b * X t b) :=
        Finset.mul_sum _ _ _
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum, boolToZ2_symTensorAt]
  intro u v w
  have hz : boolToZ2 (symTensorAt (cols.map (applyLinear m rowMasks)) u.val v.val w.val) =
      boolToZ2 (symTensorAt (target.map (applyLinear m rowMasks)) u.val v.val w.val) := by
    rw [hS cols u v w, hS target u v w]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by rw [h a b c]
  cases hc : symTensorAt (cols.map (applyLinear m rowMasks)) u.val v.val w.val <;>
    cases ht : symTensorAt (target.map (applyLinear m rowMasks)) u.val v.val w.val
  · rfl
  · rw [hc, ht] at hz; exact absurd hz (by decide)
  · rw [hc, ht] at hz; exact absurd hz (by decide)
  · rfl

end PdcParametricGF
