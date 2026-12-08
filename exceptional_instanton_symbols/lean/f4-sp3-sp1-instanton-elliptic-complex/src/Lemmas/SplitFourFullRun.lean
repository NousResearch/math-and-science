import Lemmas.SplitFourRankAlg
namespace F4Sp3Sp1InstantonComplex.FourElim
open FourSparse ZRows
abbrev Ix := Fin 28 × Fin 28 × Fin 24
def ids : List Ix := (List.finRange 24).flatMap (fun g => (List.finRange 28).flatMap (fun i => (List.finRange 28).map (fun j => (i,j,g))))
private theorem all_mem (p : Ix) : p ∈ ids := by
  obtain ⟨i,j,g⟩ := p; exact List.mem_flatMap.mpr ⟨g,List.mem_finRange _,List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩⟩
noncomputable def rankOn (l : List Ix) := run l.length (l.map fourRow)
theorem cert_on (l : List Ix) : Certificate (fun i : {i // i ∈ l} => zFour i.val) (rankOn l) := by
  apply transfer (w:=family (l.map fourRow)) _ _ (run_sound _ l.length (List.length_map _).symm)
  · intro i; change Mem (family (l.map fourRow)) (zFour i.val); rw [←fourRow_spec]; exact generator (family (l.map fourRow)) ⟨_,List.mem_map_of_mem i.2⟩
  · rintro ⟨s,hs⟩; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    change Mem (fun i : {i // i ∈ l} => zFour i.val) (val (fourRow p)); rw [fourRow_spec]; exact generator (fun i : {i // i ∈ l} => zFour i.val) ⟨p,hp⟩
theorem full_run_certificate : Certificate zFour (rankOn ids) := by
  apply transfer (w:=fun i : {i // i ∈ ids} => zFour i.val) _ _ (cert_on ids)
  · intro i; exact generator (fun i : {i // i ∈ ids} => zFour i.val) ⟨i,all_mem i⟩
  · intro i; exact generator zFour i.val
end F4Sp3Sp1InstantonComplex.FourElim
