import Lemmas.QuartZeroFullSyzMod
import Lemmas.QuartZeroFullTrie
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def smalltree (j : Nat) := Fast.mkT (fun i => spq[i]?.getD (0,0)) 8 (256*j) 1
def stree : Nat → Fast.Tree
| 0 => eval% smalltree 0
| _ => eval% smalltree 1
def sq (k : Nat) := let j := k%277; Fast.get (stree (j/256)) (j%256)
def selS : Nat := eval% ssel.toList.foldr (fun i z => (z<<<8)+i) 0
def isel (i : Nat) := (selS >>> (8*i)) % 256
def sr (i : Nat) := Chunks.unRow 128 sp[isel i]!
def ts (i : Nat) := isel i < sp.size && image sq (sr i) == (1<<<i,0)
theorem lowerS_of (ht : ∀ i : Fin 196, ts i.val = true) : 196 ≤ Module.finrank ℂ (space S) := by
  let r (i : Fin 196) := sr i.val
  have hl := finrank_span_eq_card (lowerLI r sq (by intro i; exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (ht i)).2).trans (by simp [Nat.shiftLeft_eq])))
  rw [Fintype.card_fin] at hl; rw [←hl]; apply Submodule.finrank_mono
  apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩; apply Submodule.subset_span
  have hb : isel i.val < sp.size := of_decide_eq_true (Bool.and_eq_true_iff.mp (ht i)).1
  refine ⟨r i,List.mem_map.mpr ⟨sp[isel i.val]!,?_,rfl⟩,rfl⟩
  rw [getElem!_pos sp _ hb]; exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
