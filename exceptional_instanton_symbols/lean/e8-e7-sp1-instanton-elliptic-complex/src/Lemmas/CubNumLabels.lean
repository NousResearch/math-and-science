import Lemmas.CubicRankGate
namespace E8E7Sp1InstantonComplex.CubNum
open Replay
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def tags : Array Nat := eval% ((List.finRange 136).map tag).toArray
def labs : Array Nat := eval% ((List.range 112).map label).toArray
def lab (i : Nat) := labs[i]?.getD 0
def tg (g : G) := tags[g.val]?.getD 0
def invList : List (List Nat) := eval% (List.range 32).map (fun h => (List.range 16).map (fun l => ((List.range 112).find? fun a => label a == 16*h+l).getD 112))
def inv (x : Nat) := (invList[x/16]?.getD [])[x%16]?.getD 112
def ids (b : Nat) := (List.finRange 136).filterMap fun g => let a := inv (b ^^^ tg g); if a<112 then some (g,a) else none
def rows (e d : Bool) (b : Nat) := if b<512 then (ids b).filterMap (fun (g,a) => if e && g.val>=133 then none else some (row3 d g a)) else []
private theorem h1 : (List.range 112).all (fun i => (inv (lab i) == i) && (lab i < 512)) = true := by decide +kernel
private theorem h2 : (List.finRange 136).all (fun g => (tg g < 512) && (pairs g).all (fun p => (lab p.1 ^^^ lab p.2.1 == tg g) && p.1 < 112 && p.2.1 < 112)) = true := by decide +kernel
private theorem h3 : (List.range 512).all (fun x => (inv x >= 112) || (lab (inv x) == x)) = true := by decide +kernel
theorem spec₁ (i : Nat) (hi : i<112) : inv (lab i) = i ∧ lab i < 512 := by simpa using List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
theorem spec₂ (g : G) : tg g < 512 ∧ ∀ p ∈ pairs g, (lab p.1 ^^^ lab p.2.1 = tg g) ∧ p.1 < 112 ∧ p.2.1 < 112 := by
  have h := List.all_eq_true.mp h2 g (List.mem_finRange _); simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h; exact ⟨h.1,fun p hp => ⟨(h.2 _ hp).1.1,(h.2 _ hp).1.2,(h.2 _ hp).2⟩⟩
theorem spec₃ {x : Nat} (hx : x<512) (h : inv x < 112) : lab (inv x) = x := by have H := List.all_eq_true.mp h3 x (List.mem_range.mpr hx); simpa [Nat.not_le.mpr h] using H
theorem label_specs : (∀ i < 112, inv (lab i) = i ∧ lab i < 512) ∧ (∀ g : G, tg g < 512 ∧ ∀ p ∈ pairs g, (lab p.1 ^^^ lab p.2.1 = tg g) ∧ p.1 < 112 ∧ p.2.1 < 112) ∧ (∀ x < 512, inv x < 112 → lab (inv x) = x) := ⟨spec₁,spec₂,fun _ => spec₃⟩
end E8E7Sp1InstantonComplex.CubNum
