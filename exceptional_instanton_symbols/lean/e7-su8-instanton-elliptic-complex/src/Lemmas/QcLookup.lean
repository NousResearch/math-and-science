import Lemmas.QcImage
namespace E7Su8InstantonComplex
private def qv := (List.finRange 70).zip qcVs
private def qg := (List.finRange 63).zip qcGs
private def dict : Std.TreeMap ℤ (Fin 70) := (qv.map (fun p => (p.2,p.1))).foldl (fun m p => m.insert p.1 p.2) ∅
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
private theorem hdict : ∀ j : Fin 70, dict[qcPack (qcVar j)]? = some j := by decide +kernel
private theorem hv : qcVTab = qv := by decide +kernel
private theorem hg : qcGTab = qg := by decide +kernel
def qcList (w : ℤ) := qg.flatMap fun (g,c) => qv.filterMap fun (i,a) => (dict[w-a-c]?).bind (fun j => if i<j then some ((i,j,g) : QcRaw) else none)
theorem qc_list_cover (p : QcIx) {w : QcWeight} (hp : qcSource p = w) : qcRaw p ∈ qcList (qcPack w) := by
  let i := p.1.val 0; let j := p.1.val 1; let g := p.2; let a := qcPack (qcVar i); let b := qcPack (qcVar j); let c := qcPack (qcGen g)
  have hw : a+b+c=qcPack w := by subst w; simp only [qcSource,qcPack_add]; rfl
  have hij : i<j := p.1.property (by decide : (0 : Fin 2)<1)
  have hcg : (g,c) ∈ qg := hg ▸ List.mem_map.mpr ⟨g,List.mem_finRange _,rfl⟩
  have hai : (i,a) ∈ qv := hv ▸ List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  apply List.mem_flatMap.mpr; refine ⟨_,hcg,?_⟩; apply List.mem_filterMap.mpr; refine ⟨_,hai,?_⟩; dsimp only
  rw [show qcPack w - a - c = b by omega]; simp [show dict[b]? = some j from hdict j,hij]; rfl
end E7Su8InstantonComplex
