import Lemmas.QuartZeroFullNullBase
import Lemmas.QuartZeroFullSyzLower
import Lemmas.QuartZeroFullLower
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
lemma splen : sp.size = 204 := by decide +kernel
lemma sBound : S.all (fun r => r.all (fun p => p.1<2016)) = true := by decide +kernel
attribute [local irreducible] S Pack.RR R Pack.checkN
theorem rankOfNull (ha : ∀ i : Fin 204, Pack.checkN i.val = true) : Module.finrank ℂ (space (quartBlock false 13619756937612)) = 1820 := by
  have hl : Pack.RR.length = 2016 := by simp [Pack.RR,Pack.II]
  have hb (r) (hr : r∈S) (p) (hp : p∈r) : p.1<2016 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp sBound _ hr) _ hp)
  have hz (r) (hr : r∈S) : (Dep.acc Pack.RR r).isEmpty = true := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
    have ih : i.val < sp.size := by simpa [S] using i.isLt
    have ei : i.val<204 := splen ▸ ih
    have hp := ha ⟨i.val,ei⟩
    unfold Pack.checkN at hp
    have hget : Chunks.unRow 128 sp[i.val]! = r := by rw [←hi]; simp [S,getElem!_pos sp i.val ih,List.get_eq_getElem]
    rw [hget,Pack.fast_eq _ (hb _ hr)] at hp
    exact hp
  have v := Q1036.upperGiven Pack.RR S (by simpa only [hl] using hb) hz
  have q := lowerS
  rw [hl] at v
  apply le_antisymm _ Fast.lower
  change Module.finrank ℂ (space (quartBlock false w)) ≤ _
  rw [blockEq,MP.same,src,Pack.sameRows]; omega
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
