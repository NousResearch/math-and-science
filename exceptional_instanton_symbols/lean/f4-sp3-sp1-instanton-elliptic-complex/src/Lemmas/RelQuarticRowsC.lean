import Lemmas.RelQuarticPart
namespace F4Sp3Sp1InstantonComplex.RelQ
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
set_option Elab.async false
private theorem h0 (i:Fin 8) : fPart (i.val+48) = true := by fin_cases i <;> decide +kernel
private theorem h1 (i:Fin 8) : fPart (i.val+56) = true := by fin_cases i <;> decide +kernel
private theorem h2 (i:Fin 8) : fPart (i.val+64) = true := by fin_cases i <;> decide +kernel
theorem rowsC (i : Fin 24) : rPart (i.val+48) = true := by
  apply part_sound; by_cases a : i.val<8
  · exact h0 ⟨i.val,a⟩
  by_cases b : i.val<16
  · let j : Fin 8 := ⟨i.val-8,by omega⟩; have h : j.val+56=i.val+48 := by dsimp [j]; omega
    exact (congrArg (fun m => fPart m = true) h).mp (h1 j)
  · let j : Fin 8 := ⟨i.val-16,by omega⟩; have h : j.val+64=i.val+48 := by dsimp [j]; omega
    exact (congrArg (fun m => fPart m = true) h).mp (h2 j)
end F4Sp3Sp1InstantonComplex.RelQ
