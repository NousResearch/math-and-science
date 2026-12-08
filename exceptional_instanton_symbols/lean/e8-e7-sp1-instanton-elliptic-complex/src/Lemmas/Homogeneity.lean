import Lemmas.CubicGlobalBridge
namespace E8E7Sp1InstantonComplex
open Replay
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private def ds (m i : Nat) := distance (Fin.ofNat 112 m) (Fin.ofNat 112 i)
private def table : Array Nat := eval% ((List.range 112).map fun i => ((List.range 112).map fun m => 32^m * ds m i).sum).toArray
private def enc (i : Nat) := table[i]?.getD 0
private def power (m : Fin 112) : Nat := 32^m.val
private theorem dec : ∀ i m : Fin 112, (enc i.val / power m) % 32 = distance m i ∧ 2 * (enc i.val % power m) < power m ∧ distance m i < 16 := by decide +kernel
private theorem digit (i j m : Fin 112) : (enc i.val + enc j.val) / power m % 32 = distance m i + distance m j := by
  obtain ⟨ai,bi,ci⟩ := dec i m
  obtain ⟨aj,bj,cj⟩ := dec j m
  have low : (enc i.val % power m) + (enc j.val % power m) < power m := by omega
  have pos : 0 < power m := pow_pos (by decide : 0 < (32:Nat)) _
  rw [Nat.add_div pos, ite_eq_right (not_le_of_gt low), Nat.add_zero, Nat.add_mod, ai,aj,Nat.mod_eq_of_lt (by omega)]
private lemma supp (g : G) (s : IncTuple 2) (hs : splitForm g s ≠ 0) : ∃ v, ((s.1 0).val,(s.1 1).val,v) ∈ pairs g := by
  let i := s.1 0; let j := s.1 1
  have h : i < j := s.2 (by decide : (0 : Fin 2)<1)
  have hz : bSign i * splitOp g (flipIx i) j ≠ 0 := by intro hh; apply hs; simpa only [splitForm, i, j, Int.cast_zero] using congrArg (fun z : ℤ => (z:ℂ)) hh
  refine ⟨bSign i * splitOp g (flipIx i) j,?_⟩
  rw [pairs_eq]; apply List.mem_flatMap.mpr; refine ⟨i,List.mem_finRange _,?_⟩
  apply List.mem_filterMap.mpr; refine ⟨j,List.mem_finRange _,?_⟩; simp [h,hz]; exact ⟨rfl,rfl⟩
private def pw (p : PairTerm) := enc p.1 + enc p.2.1
private theorem pc : ∀ g : G, (pairs g).all (fun p => pw p == pw (pairs g).head!) = true := by decide +kernel
theorem homogeneous : Homog := by
  intro m g s t hs ht
  obtain ⟨v,hv⟩ := supp g s hs
  obtain ⟨w,hw⟩ := supp g t ht
  have H := List.all_eq_true.mp (pc g)
  have hh := (beq_iff_eq.mp (H _ hv)).trans (beq_iff_eq.mp (H _ hw)).symm
  rw [Fin.sum_univ_two, Fin.sum_univ_two, ← digit (s.val 0) (s.val 1) m, ← digit (t.val 0) (t.val 1) m]
  exact congrArg (fun a : Nat => a / power m % 32) hh
end E8E7Sp1InstantonComplex
