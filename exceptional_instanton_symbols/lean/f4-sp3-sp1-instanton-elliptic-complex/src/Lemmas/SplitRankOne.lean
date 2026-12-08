import Lemmas.Grading
import Lemmas.LowestWeight
import Lemmas.RestrictedTwo
import Lemmas.Hyperplane
import Lemmas.SplitIndependent
namespace F4Sp3Sp1InstantonComplex
theorem split_rank_one (z : Fin 28 → ℂ) (hz : z ≠ 0) : cRank C2a z = 27 := by
  have low : 27 ≤ cRank C2a z := by
    apply lowest_weight C2a split_grading.1 split_grading.2.1 _ z hz
    intro i; have h := hyperplane_rank C2a i; rw [split_two_ranks.2,restricted_two] at h; norm_num [Nat.choose] at h; omega
  let a : CF 1 := fun t => z (t.val 0)
  have hn : a ≠ 0 := by
    intro h; apply hz; funext i
    let t : IncTuple 1 := ⟨fun _ => i,fun u v huv => False.elim (by omega)⟩
    exact congrFun h t
  have hw : cwedge z a = 0 := by
    funext t; simp [cwedge,a,Fin.sum_univ_two,Function.comp_apply]; ring
  let T := C2a.mkQ.comp (cwedge (k:=1) z)
  have hm : a ∈ T.ker := by simp [T,LinearMap.mem_ker,hw]
  have hk : T.ker ≠ ⊥ := fun h => hn (by rw [h] at hm; exact hm)
  have hp : Module.finrank ℂ T.ker ≠ 0 := fun h => hk (Submodule.finrank_eq_zero.mp h)
  have he := T.finrank_range_add_finrank_ker
  have hd : Module.finrank ℂ (CF 1) = 28 := by rw [Module.finrank_pi,Fintype.card_congr (tupleSetEquiv 28 1),Fintype.card_finset_len,Fintype.card_fin]; decide
  rw [hd] at he; change _ ≤ Module.finrank ℂ T.range at low; change Module.finrank ℂ T.range = 27; omega
end F4Sp3Sp1InstantonComplex
