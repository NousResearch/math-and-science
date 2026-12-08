import Lemmas.QuartDepRadix
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Radix
open Sparse Dep
set_option maxHeartbeats 600000
def rekey (g : Nat → Nat) (r : Row) : Row := r.map (fun p => (g p.1,p.2))
lemma rekey_sum (g : Nat → Nat) (a : Nat) (r : Row) (s : Finset Nat) (hs : ∀ p∈r, p.1∈s) : val (rekey g r) a = ∑ j ∈ s, (if g j = a then val r j else 0) := by
  induction r with
  | nil => simp [rekey,val]
  | cons p r ih =>
    have hp := hs p (.head _)
    change (if g p.1 = a then p.2 else 0)+val (rekey g r) a = _
    rw [ih (fun q h => hs q (.tail _ h))]
    simp only [val,List.map_cons,List.sum_cons,ite_add_zero,Finset.sum_add_distrib, add_left_inj]
    rw [Finset.sum_eq_single p.1] <;> simp_all <;> grind
lemma linear_rekey {g : Nat → Nat} {rs : List Row} {r : Row} (h : lin rs r = 0) : lin (rs.map (rekey g)) r = 0 := by
  let s := (rs.flatten.map Prod.fst).toFinset
  have hh (i : Nat) : ∀ p∈item rs i, p.1∈s := by
    intro p hp; unfold item at hp; cases he : rs[i]? with
    | none => simp [he] at hp
    | some rr => exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,List.mem_flatten.mpr ⟨rr,List.mem_of_getElem? he,by simpa [he] using hp⟩,rfl⟩)
  have he (i : Nat) : item (rs.map (rekey g)) i = rekey g (item rs i) := by simp only [item,List.getElem?_map]; cases rs[i]? <;> rfl
  have e (x : Row) (a : Nat) : lin (rs.map (rekey g)) x a = ∑ j ∈ s, if g j = a then lin rs x j else 0 := by
    induction x with
    | nil => simp [lin]
    | cons p r ih =>
      change (p.2:ℂ)*vec (item (rs.map (rekey g)) p.1) a + lin (rs.map (rekey g)) r a = _
      rw [he,vec,rekey_sum g a _ s (hh _),ih,Int.cast_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp [*,vec,lin]
  funext a; simp [e,h]
lemma upperLin {rs cs : List Row} {n : Nat} (hn : rs.length ≤ n) (shape : ∀ r∈cs, ∃ i v xs, r=(i,v)::xs ∧ v≠0 ∧ ∀ p ∈ xs, p.1 < i) (hz : ∀ r∈cs, lin rs r = 0) : Module.finrank ℂ (space rs) ≤ (keep cs n).length := by
  let ks := keep cs n
  let f (i : Fin ks.length) := vec (item rs (ks.get i))
  let S := Submodule.span ℂ (Set.range f)
  have hI (i : Nat) (hi : i<n) : vec (item rs i) ∈ S := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hp : i ∈ piv cs
      · obtain ⟨r,hr,he⟩ := List.mem_map.mp hp
        obtain ⟨k,v,xs,rfl,hv,hl⟩ := shape r hr
        change k=i at he; subst k
        have hx := lin_mem rs xs S (fun p h => ih _ (hl p h) (by have := hl p h; omega))
        apply (S.smul_mem_iff (by exact_mod_cast hv : (v:ℂ) ≠ 0)).mp
        exact (S.add_mem_iff_left hx).mp (by rw [show (v:ℂ) • vec (item rs i) + lin rs xs = 0 from hz _ hr]; exact S.zero_mem)
      · have hk : i ∈ ks := List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simpa using hp⟩
        obtain ⟨j,hj⟩ := List.mem_iff_get.mp hk; exact Submodule.subset_span ⟨j,congrArg (fun k => vec (item rs k)) hj⟩
  have : Module.Finite ℂ S := Module.Finite.span_of_finite ℂ (Set.finite_range f)
  have hle : space rs ≤ S := Submodule.span_le.mpr (by rintro _ ⟨r,hr,rfl⟩; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr; simpa [item,List.getElem?_eq_getElem i.isLt] using hI i.val (by omega))
  exact (Submodule.finrank_mono hle).trans (by simpa [S,Set.finrank] using finrank_range_le_card (R:=ℂ) f)
def shapeB : Row → Bool
| [] => false
| (i,v)::xs => v != 0 && xs.all (fun p => decide (p.1 < i))
def ok (b : ℤ) (ca ma : Array ℤ) (r : Row) := shapeB r && (tot (fun i => ca[i]?.getD 0) r == 0) && decide (tot (fun i => ma[i]?.getD 0) (r.map (fun p => (p.1,|p.2|))) < b)
lemma upper {orig rs cs : List Row} {g : Nat → Nat} {n : Nat} {b : ℤ} {ca ma : Array ℤ} (hb : 1<b) (hg : rs.map (rekey g) = orig) (hc : rs.map (code b) = ca.toList) (hm : rs.map mass = ma.toList) (hn : orig.length ≤ n) (h : cs.all (ok b ca ma) = true) : Module.finrank ℂ (space orig) ≤ (keep cs n).length := by
  have vals (i : Nat) (f : Row → ℤ) (a : Array ℤ) (hfa : rs.map f = a.toList) (h0 : f []=0) : f (item rs i) = a[i]?.getD 0 := by
    have he := congrArg (fun l : List ℤ => l[i]?) hfa
    simp only [List.getElem?_map,Array.getElem?_toList] at he
    unfold item; rw [←he]; cases rs[i]? <;> simp [h0]
  apply upperLin hn
  · intro r hr
    have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h r hr)).1).1
    cases r with | nil => contradiction | cons p xs => exact ⟨p.1,p.2,xs,rfl,(bne_iff_ne.mp (Bool.and_eq_true_iff.mp hh).1),fun _ hq => of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hh).2 _ hq)⟩
  · intro r hr; rw [←hg]; apply linear_rekey; apply zero hb
    · have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h r hr)).1).2
      simpa only [vals _ _ _ hc rfl] using (beq_iff_eq.mp hh)
    · have hh := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h r hr)).2
      simpa only [vals _ _ _ hm rfl] using (of_decide_eq_true hh)
end E8E7Sp1InstantonComplex.Replay.QuartNum.Radix
