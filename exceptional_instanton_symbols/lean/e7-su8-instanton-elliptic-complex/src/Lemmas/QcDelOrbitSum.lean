import Lemmas.QcDelHisto
namespace E7Su8InstantonComplex.QcDelSum
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option linter.constructorNameAsVariable false
abbrev HalfPair := List ℤ × List ℤ
def glue (p : HalfPair) := qcRep (p.1 ++ p.2)
def pairs := halves.toFinset ×ˢ halves.toFinset
attribute [local irreducible] halves hist qcBlock
private theorem ofrep (l : List ℤ) (hl : l.length=8) : List.ofFn (qcRep l) = l := by
  apply List.ext_getElem (by simp [hl]); intro i hi hj; simp only [List.getElem_ofFn,qcRep,List.getD_eq_getElem _ _ hj]
private theorem glist {p : HalfPair} (hp : p ∈ pairs) : List.ofFn (glue p) = p.1 ++ p.2 := by
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp hp; exact ofrep _ (by simp [hlen (List.mem_toFinset.mp hl),hlen (List.mem_toFinset.mp hr)])
private theorem take4 {a b : List ℤ} (h : a.length = 4) : (a++b).take 4 = a := by rw [←h,List.take_left]
private theorem drop4 {a b : List ℤ} (h : a.length = 4) : (a++b).drop 4 = b := by rw [←h,List.drop_left]
private theorem inj : Set.InjOn glue (↑pairs) := by
  intro p hp q hq e; have h := congrArg List.ofFn e; rw [glist hp,glist hq] at h
  have hp4 := hlen (List.mem_toFinset.mp (Finset.mem_product.mp hp).1); have hq4 := hlen (List.mem_toFinset.mp (Finset.mem_product.mp hq).1)
  exact Prod.ext (by simpa only [take4 hp4,take4 hq4] using congrArg (List.take 4) h) (by simpa only [drop4 hp4,drop4 hq4] using congrArg (List.drop 4) h)
private lemma sourceOfMem {w} (h : w ∈ qcWeights) : ∃ p, qcSource p = w := by rw [qcWeights, Finset.mem_image] at h; obtain ⟨p,_,e⟩ := h; exact ⟨p,e⟩
attribute [local irreducible] qcWeights
private theorem cover : qcWeights ⊆ pairs.image glue := by
  intro w hw; obtain ⟨p,rfl⟩ := sourceOfMem hw
  let w := qcSource p
  have bd (u : Fin 8) : 0 ≤ w u ∧ w u ≤ 4 := by
    change 0 ≤ qcVar _ u + qcVar _ u + qcGen _ u ∧ qcVar _ u + qcVar _ u + qcGen _ u ≤ 4
    simp only [qcVar,qcInc,qcGen]; split_ifs <;> omega
  refine Finset.mem_image.mpr ⟨([w 0,w 1,w 2,w 3],[w 4,w 5,w 6,w 7]),Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (memhalf _ _ _ _ (bd _) (bd _) (bd _) (bd _)),List.mem_toFinset.mpr (memhalf _ _ _ _ (bd _) (bd _) (bd _) (bd _))⟩,?_⟩
  funext i; fin_cases i <;> rfl
private theorem zeroOutside (w : QcWeight) (hn : w ∉ qcWeights) : Module.finrank ℂ (qcBlock true w) = 0 := by
  have emp : {p : QcIx | qcSource p = w} = ∅ := by ext p; simp; rintro rfl; exact hn (qc_source_mem p)
  rw [qcBlock,emp,Set.image_empty,Submodule.span_empty,finrank_bot]
private theorem keyG {p : HalfPair} (hp : p ∈ pairs) : qcKey true (glue p) = sort4 p.1 ++ sort4 p.2 := by
  have hl := hlen (List.mem_toFinset.mp (Finset.mem_product.mp hp).1)
  change ((List.ofFn (glue p)).take 4).mergeSort ++ ((List.ofFn (glue p)).drop 4).mergeSort = _
  rw [glist hp,take4 hl,drop4 hl]; simp only [sort4,List.mergeSort_eq_insertionSort]
def weighted (f : List ℤ → ℕ) := (hist.map (fun p => p.2 * (hist.map (fun q => q.2*f (p.1++q.1))).sum)).sum
theorem orbit_weighted : qcOrbitTotal true = weighted (qcRepRank true) := by
  rw [←qc_rank_orbits,qc_profile_sum,Finset.sum_subset cover (fun w _ hn => zeroOutside w hn),Finset.sum_image inj]
  calc
    _ = ∑ p ∈ pairs, qcRepRank true (sort4 p.1 ++ sort4 p.2) := Finset.sum_congr rfl fun p hp => by rw [←keyG hp]; exact qc_deleted_key_rank _
    _ = _ := by
      rw [pairs,Finset.sum_product]
      apply Eq.trans _ (halfsum (fun a => (hist.map (fun q => q.2*qcRepRank true (a ++ q.1))).sum))
      exact Finset.sum_congr rfl fun a _ => halfsum (fun b => qcRepRank true (sort4 a ++ b))
end E7Su8InstantonComplex.QcDelSum
