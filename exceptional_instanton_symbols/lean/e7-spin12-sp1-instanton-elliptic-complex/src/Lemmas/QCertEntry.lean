import Lemmas.QuarticOrbits
namespace E7Spin12Sp1InstantonComplex
def qcRemove {k : ℕ} (t : IncTuple (k+1)) (l : Fin (k+1)) : IncTuple k := ⟨t.val ∘ l.succAbove,t.property.comp (Fin.strictMono_succAbove l)⟩
def qcIWedge {k : ℕ} (i : Fin 64) (a : IncTuple k → ℤ) (t : IncTuple (k+1)) : ℤ := ∑ l : Fin (k+1), (if t.val l = i then (-1:ℤ)^l.val * a (qcRemove t l) else 0)
def qcEntry (d : Bool) (x : Fin 64 × Fin 64 × Fin 69) (t : IncTuple 4) : ℤ := if d && decide (∃ j, t.val j = 0) then 0 else qcIWedge x.1 (qcIWedge x.2.1 (fun s : IncTuple 2 => splitEntry x.2.2 (s.val 0) (s.val 1))) t
private theorem qcIWedge_cast {k : ℕ} (i : Fin 64) (a : IncTuple k → ℤ) (t : IncTuple (k+1)) : cwedge (Pi.single i 1) (fun s => (a s : ℂ)) t = (qcIWedge i a t : ℂ) := by
  simp only [cwedge, LinearMap.coe_mk, AddHom.coe_mk, qcIWedge, Int.cast_sum,Pi.single_apply, qcRemove]
  apply Finset.sum_congr rfl; intro l _; split_ifs <;> simp
theorem qcert_integer (d : Bool) (p : QIx) (t : IncTuple 4) : qCol d p t = (qcEntry d (p.1.val 0,p.1.val 1,p.2) t : ℂ) := by
  have h := funext (qcIWedge_cast (p.1.val 1) (fun s : IncTuple 2 => splitEntry p.2 (s.val 0) (s.val 1)))
  change cwedge (Pi.single (p.1.val 1) 1) (splitForm p.2) = _ at h
  cases d <;> simp only [qCol,qcEntry,h,Bool.false_eq_true,Bool.false_and,Bool.true_and,decide_eq_true_eq, ↓reduceIte,erase,LinearMap.coe_mk,AddHom.coe_mk]
  · exact qcIWedge_cast ..
  · split_ifs <;> simp [qcIWedge_cast]
end E7Spin12Sp1InstantonComplex
