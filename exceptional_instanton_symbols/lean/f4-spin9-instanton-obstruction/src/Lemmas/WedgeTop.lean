import Lemmas.WedgeIndex
namespace F4Spin9InstantonObstruction.WT
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option Elab.async false
abbrev Rec := T × List ℤ × List ℤ
def dd : List ℤ → List ℤ → ℤ
  | a::as, b::bs => a*b + dd as bs
  | _, _ => 0
lemma dd_ofFn {n : ℕ} (a : List ℤ) (f : Fin n → ℤ) : dd a (List.ofFn f) = ∑ g, a.getD g.val 0 * f g := by
  induction n generalizing a with
  | zero => simp [dd, List.ofFn_zero]
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]; cases a with
    | nil => simp [dd]
    | cons h t => simp only [dd, List.getD_cons_zero,Fin.val_zero,Fin.val_succ,List.getD_cons_succ]; rw [ih]
/-- Propose the columns of the scaled right inverse Bᵀ(22I-BBᵀ). -/
def genRec (x : I) : List Rec :=
  let bs := (rows x).map fun t => (t,List.ofFn (b x t))
  bs.map fun (t,v) =>
    let h := bs.map fun (_,w) => (dd w v,w)
    let a := List.ofFn fun g : J => 22*v.getD g.val 0 - (h.map fun (c,w) => c*w.getD g.val 0).sum
    (t,v,a)
open Lean Elab Term
elab "wtTable%" k:num : term => return toExpr (genRec (Fin.ofNat 16 k.getNat))
/-- Check the row enumeration, the literal entries, and all components of BR=72I. -/
def valid (x : I) (l : List Rec) : Bool :=
  (rows x == l.map Prod.fst) && (l.all fun r => r.2.1 == List.ofFn (b x r.1)) &&
    (l.all fun r => l.all fun s => dd r.2.2 s.2.1 == (if s.1 = r.1 then 72 else 0))
lemma valid_sound (x : I) (l : List Rec) (h : valid x l = true) (t : T) (ht : t ∈ rows x) : ∃ a : J → ℤ, ∀ s ∈ rows x, (∑ g, a g * b x s g) = if s = t then 72 else 0 := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨hc,hb⟩,hd⟩ := h
  rw [hc,List.mem_map] at ht
  obtain ⟨r,hr,rfl⟩ := ht
  refine ⟨fun g => r.2.2.getD g.val 0, ?_⟩
  intro s hs; rw [hc,List.mem_map] at hs
  obtain ⟨q,hq,rfl⟩ := hs
  rw [← dd_ofFn, ← hb q hq]; exact hd r hr q hq
private def band0 : List Rec := wtTable% 0
private def band1 : List Rec := wtTable% 1
private def band2 : List Rec := wtTable% 2
private def band3 : List Rec := wtTable% 3
private def band4 : List Rec := wtTable% 4
private def band5 : List Rec := wtTable% 5
private def band6 : List Rec := wtTable% 6
private def band7 : List Rec := wtTable% 7
private def band8 : List Rec := wtTable% 8
private def band9 : List Rec := wtTable% 9
private def band10 : List Rec := wtTable% 10
private def band11 : List Rec := wtTable% 11
private def band12 : List Rec := wtTable% 12
private def band13 : List Rec := wtTable% 13
private def band14 : List Rec := wtTable% 14
private def band15 : List Rec := wtTable% 15
private def bands : I → List Rec := ![band0,band1,band2,band3,band4,band5,band6,band7,band8,band9,band10,band11,band12,band13,band14,band15]
theorem checked (x : I) : valid x (bands x) = true := by fin_cases x <;> decide +kernel
end F4Spin9InstantonObstruction.WT
namespace F4Spin9InstantonObstruction
open WT
theorem wedgeTop : W3 = ⊤ := by
  apply conclude; intro t
  let x := blk (key t)
  obtain ⟨a,ha⟩ := valid_sound x _ (checked x) (key t) (key_mem t)
  refine ⟨a,pos x,?_⟩; intro s
  have hl : literal = signed := by funext g r c; exact signed_eq g r c
  rw [hl]; change (∑ g, a g * b x (key s) g) = _
  by_cases hs : blk (key s) = x
  · exact ha _ (hs ▸ key_mem s)
  · have hn : key s ≠ key t := fun h => hs (congrArg blk h)
    simp [hn,fun g => off x (key s) g hs]
end F4Spin9InstantonObstruction
