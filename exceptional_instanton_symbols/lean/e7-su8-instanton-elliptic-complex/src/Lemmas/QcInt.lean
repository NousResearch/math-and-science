import Lemmas.QcProfile
namespace E7Su8InstantonComplex
private def qDrop {k} (t : IncTuple (k+1)) (l : Fin (k+1)) : IncTuple k := ⟨t.val ∘ l.succAbove,t.property.comp (Fin.strictMono_succAbove l)⟩
def qcZWedge {k} (i : Fin 70) (v : IncTuple k → ℤ) (t : IncTuple (k+1)) : ℤ := ∑ l, if t.val l=i then (-1:ℤ)^l.val * v (qDrop t l) else 0
lemma qcZWedge_cast {k} (i : Fin 70) (v : IncTuple k → ℤ) (t : IncTuple (k+1)) : ((qcZWedge i v t : ℤ) : ℂ) = cwedge (Pi.single i 1) (fun u => (v u : ℂ)) t := by
  simp only [qcZWedge, Int.cast_sum, cwedge,LinearMap.coe_mk,AddHom.coe_mk]; apply Finset.sum_congr rfl; intro l _; by_cases h : t.val l=i <;> simp [h,Pi.single_apply,qDrop]
def qcZ4 (d : Bool) (x : Fin 70 × Fin 70 × Fin 63) (t : IncTuple 4) : ℤ := if d && decide (∃ j, t.val j = 0) then 0 else qcZWedge x.1 (qcZWedge x.2.1 (fun s : IncTuple 2 => splitEntry x.2.2 (s.val 0) (s.val 1))) t
lemma qcZ4_spec (d : Bool) (p : QcIx) (t : IncTuple 4) : (qcZ4 d (p.1.val 0,p.1.val 1,p.2) t : ℂ) = qcCol d p t := by
  have h (u : IncTuple 3) : (qcZWedge (p.1.val 1) (fun s : IncTuple 2 => splitEntry p.2 (s.val 0) (s.val 1)) u : ℂ) = cwedge (Pi.single (p.1.val 1) 1) (splitForm p.2) u := qcZWedge_cast _ _ _
  have he : (qcZ4 false (p.1.val 0,p.1.val 1,p.2) t : ℂ) = qcCol false p t := by
    change (qcZWedge _ _ t : ℂ) = cwedge _ _ t
    rw [qcZWedge_cast, funext h]
  cases d
  · exact he
  · by_cases hh : ∃ j, t.val j=0
    · simp [qcZ4,qcCol,erase,hh]
    · simpa [qcZ4,qcCol,erase,hh] using he
end E7Su8InstantonComplex
