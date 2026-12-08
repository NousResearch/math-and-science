import Lemmas.QCertTotal
import Lemmas.QCertFast
namespace E7Spin12Sp1InstantonComplex
attribute [local irreducible] ws srcWt qKey qBlock qcWeights
def qcKeys (d : Bool) : List (List ℤ) := (Std.TreeSet.ofList (qcWeights.map (qcListKey d))).toList
theorem qc_key_mem (d : Bool) (k : List ℤ) : k ∈ qcKeys d ↔ k ∈ ws.image (qKey d) := by
  simp only [qcKeys,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_map,Finset.mem_image]
  constructor
  · rintro ⟨x,hx,hk⟩; obtain ⟨w,hw,rfl⟩ := (qc_mem_weights x).mp hx; exact ⟨w,hw,(qc_key_ofFn d w).symm.trans hk⟩
  · rintro ⟨w,hw,rfl⟩; exact ⟨_,(qc_mem_weights _).mpr ⟨w,hw,rfl⟩,qc_key_ofFn d w⟩
def qcAudit (d : Bool) (batch : List (List ℤ × ℕ)) (f : ℕ) : Bool := batch.all fun p => decide (qcRank? f (qcFastRows d (repWt d p.1)) = some p.2)
theorem qc_batch_sound (d : Bool) (batch : List (List ℤ × ℕ)) (f : ℕ) (h : qcAudit d batch f = true) : ∀ p ∈ batch, Module.finrank ℂ (qBlock d (repWt d p.1)) = p.2 := by
  intro p hp; exact qc_fast_block _ _ _ _ (of_decide_eq_true (List.all_eq_true.mp h p hp))
theorem qc_table_total (d : Bool) (r : List ℤ → ℕ) (h : ∀ k ∈ qcKeys d, Module.finrank ℂ (qBlock d (repWt d k)) = r k) : orbitTotal d = (qcWeights.map (fun x => r (qcListKey d x))).sum := by
  apply qc_total_weights; intro k hk; apply h; apply (qc_key_mem d k).mpr; convert hk using 1
end E7Spin12Sp1InstantonComplex
