import Lemmas.QuartNumCertified
import Lemmas.QuartDelNextA
import Lemmas.QuartDelNextB
import Lemmas.QuartDelNextC
import Lemmas.QuartDelNextD
import Lemmas.QuartDelNextE
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
set_option Elab.async false
private theorem allMed (k : Fin 31) : (midband k.val).all (MP.test true) = true := by
  by_cases a : k.val < 6
  · exact medA ⟨k.val,a⟩
  by_cases b : k.val < 12
  · simpa only [show 6+(k.val-6)=k.val by omega] using medB ⟨k.val-6,by omega⟩
  by_cases c : k.val < 18
  · simpa only [show 12+(k.val-12)=k.val by omega] using medC ⟨k.val-12,by omega⟩
  by_cases e : k.val < 24
  · simpa only [show 18+(k.val-18)=k.val by omega] using medD ⟨k.val-18,by omega⟩
  · simpa only [show 24+(k.val-24)=k.val by omega] using medE ⟨k.val-24,by omega⟩
theorem medRanks {w n : Nat} (h : (w,n) ∈ med) : Module.finrank ℂ (Sparse.space (quartBlock true w)) = n := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
  have le : med.length = 91 := by decide +kernel
  apply MP.of_all (allMed ⟨i/3,by omega⟩)
  exact he ▸ slab med hi (by decide : 0<3)
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
