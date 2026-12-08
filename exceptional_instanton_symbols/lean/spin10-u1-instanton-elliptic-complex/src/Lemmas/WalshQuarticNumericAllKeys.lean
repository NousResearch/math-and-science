import Lemmas.WalshQuarticNumericTotal
namespace Spin10InstantonComplex.WQ
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
def canon (w : Nat) := (w/32768)*32768 + ((digits w).insertionSort (· ≤ ·)).foldr (fun a n => a+8*n) 0
def repValues : List (Nat × Nat) := (195,180)::nearValues
theorem repValues_ok : representatives.map rp = repValues := by simp [representatives,repValues,center_pair,sorted98]
def lookupRank (w : Nat) := ((representatives.zip repValues).lookup w).getD (0,0)
theorem lzip (ks : List Nat) (w : Nat) (hw : w ∈ ks) : (ks.zip (ks.map rp)).lookup w = some (rp w) := by
 induction ks with
 | nil => simp at hw
 | cons k ks ih => by_cases h : w = k
                   · subst k; simp
                   · simp [List.lookup,show (w == k) = false by simpa using h,(ih (List.mem_cons.mp hw |>.resolve_left h))]
theorem lookupRank_ok (w : Nat) (hw : w ∈ representatives) : lookupRank w = rp w := by simp [lookupRank,← repValues_ok,lzip _ _ hw]
def blockCheck (j : Nat) : Bool := (slice j).all fun w => decide (canon w ∈ representatives)
def blockSum (j : Nat) := ((slice j).map (lookupRank ∘ canon)).sum
private theorem byBands (js : List Nat) : ((js.flatMap slice).map (lookupRank ∘ canon)).sum = (js.map blockSum).sum := by induction js with | nil => rfl | cons j js ih => simp [blockSum,List.map_append,List.sum_append,ih]
open Lean Elab Command
elab "certifyBands" : command => do
 let mut sums : Array (TSyntax `Lean.Parser.Tactic.rwRule) := #[]
 let mut checks : Array (TSyntax `Lean.Parser.Tactic.rwRule) := #[]
 for i in [8,9,10,11,12,16,17,18,19,20,24,25,26,27,28] do
  let j := Syntax.mkNumLit (toString i); let s := mkIdent (Name.mkSimple s!"bc_s{i}"); let c := mkIdent (Name.mkSimple s!"bc_c{i}")
  elabCommand (← `(theorem $s : blockSum $j = eval% (blockSum $j) := by decide +kernel))
  elabCommand (← `(theorem $c : blockCheck $j = true := by decide +kernel))
  sums := sums.push (← `(Lean.Parser.Tactic.rwRule| $s:term)); checks := checks.push (← `(Lean.Parser.Tactic.rwRule| $c:term))
 let c := mkIdent `keys_check; let s := mkIdent `keys_sum
 elabCommand (← `(theorem $c : cuts.all blockCheck = true := by unfold cuts; simp only [List.all_cons,List.all_nil]; rw [$[$checks],*]; rfl))
 elabCommand (← `(theorem $s : (cuts.map blockSum).sum = (20803,19409) := by unfold cuts; simp only [List.map_cons,List.map_nil]; rw [$[$sums],*]; decide))
certifyBands
theorem canon_mem {w : Nat} (h : w ∈ keys) : canon w ∈ representatives := by
 obtain ⟨j,hj,hw⟩ := List.mem_flatMap.mp h
 have hb := List.all_eq_true.mp keys_check j hj
 exact of_decide_eq_true (List.all_eq_true.mp hb w hw)
theorem numeric_all_keys : (keys.map (rp ∘ canon)).sum = (20803,19409) := by
 have h : keys.map (rp ∘ canon) = keys.map (lookupRank ∘ canon) := List.map_congr_left (fun w hw => (lookupRank_ok _ (canon_mem hw)).symm)
 rw [h,keys,byBands,keys_sum]
end Spin10InstantonComplex.WQ
