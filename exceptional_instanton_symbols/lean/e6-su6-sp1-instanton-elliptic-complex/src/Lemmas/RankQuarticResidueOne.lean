import Lemmas.RankQuarticBuckets
namespace E6Su6Sp1InstantonComplex.RankSlice
open RankExterior
def colCode (p : Ix) := p.1.val + 40*(p.2.1.val + 40*p.2.2.val)
def decCol (n : ℕ) : Ix := (Fin.ofNat 40 n,Fin.ofNat 40 (n/40),Fin.ofNat 38 (n/1600))
theorem decCol_ok (p : Ix) : decCol (colCode p) = p := by
  rcases p with ⟨i,j,g⟩; apply Prod.ext
  · apply Fin.ext; simp [decCol,colCode,Fin.ofNat]
  · apply Prod.ext <;> apply Fin.ext <;> simp [decCol,colCode,Fin.ofNat] <;> omega
def oneIds : Array ℕ := eval% ((group 1).map colCode).toArray
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma data_spec : oneIds.toList = (group 1).map colCode := by decide +kernel
theorem residue_one_ids : oneIds.toList.map decCol = group 1 := by
  rw [data_spec,List.map_map]; simp only [Function.comp_def,decCol_ok]; exact List.map_id _
end E6Su6Sp1InstantonComplex.RankSlice
