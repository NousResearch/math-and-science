import Lemmas.RankFastFour
import Lemmas.DeletedThree
namespace E6Su6Sp1InstantonComplex.RankSlice
open RankExterior RankBridge RankFast RankDelete
abbrev column (p : Ix) (t : IncTuple 4) : ℂ := val (row4 p) t
def subspace (l : List Ix) := Submodule.span ℂ (column '' {p | p ∈ l})
def batch (d : Bool) (l : List Ix) := l.map fun p => if d then clipCode (fast4 p) else fast4 p
noncomputable def piece (d : Bool) (l : List Ix) := if d then (subspace l).map (erase 0) else subspace l
theorem slice_rank (d : Bool) (l : List Ix) {f n : ℕ} (h : RankCert.rank? f (batch d l) = some n) : Module.finrank ℂ (piece d l) = n := by
  let J := {p // p ∈ l}; let js : List J := l.attach
  have hcov (j : J) : j ∈ js := List.mem_attach _ _
  have he : subspace l = Submodule.span ℂ (Set.range (fun j : J => column j.1)) := by
    unfold subspace; congr 1; ext v; constructor
    · rintro ⟨p,hp,rfl⟩; exact ⟨⟨p,hp⟩,rfl⟩
    · rintro ⟨⟨p,hp⟩,rfl⟩; exact ⟨p,hp,rfl⟩
  cases d
  · change Module.finrank ℂ (subspace l) = _; rw [he,compressed (fun j : J => row4 j.1) js hcov]; apply RankCert.table_rank (f:=f)
    have e : js.map (fun j : J => encode (row4 j.1)) = batch false l := by simp only [js,batch,Bool.false_eq_true,ite_false,fast4_eq]; exact List.attach_map_val (f:=fun p => encode (row4 p))
    rw [e]; exact h
  · change Module.finrank ℂ ((subspace l).map (erase 0)) = _; rw [he,Submodule.map_span,←Set.range_comp]
    have he' : (erase 0) ∘ (fun j : J => column j.1) = fun j t => (val (clipped (row4 j.1)) t : ℂ) := funext (fun j => erase_row (k:=3) _)
    rw [he',compressed (fun j : J => clipped (row4 j.1)) js hcov]; apply RankCert.table_rank (f:=f)
    have e : js.map (fun j : J => encode (clipped (row4 j.1))) = batch true l := by simp only [js,batch,ite_true,fast4_eq,clip_encode]; exact List.attach_map_val (f:=fun p => encode (clipped (row4 p)))
    rw [e]; exact h
def extreme (b : Bool) : List Ix := (List.finRange 20).flatMap (fun j => (List.finRange 20).map fun i => if b then (Fin.natAdd 20 i,Fin.natAdd 20 j,37) else (Fin.castAdd 20 i,Fin.castAdd 20 j,36))
def extremes := extreme false ++ extreme true
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem extreme_ranks : Module.finrank ℂ (piece false extremes) = 380 ∧ Module.finrank ℂ (piece true extremes) = 361 := by
  constructor <;> apply slice_rank (f:=200) <;> decide +kernel
end E6Su6Sp1InstantonComplex.RankSlice
