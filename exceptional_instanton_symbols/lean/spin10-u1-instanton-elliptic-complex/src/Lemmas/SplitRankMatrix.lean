import Lemmas.FiniteSplitColumns
namespace Spin10InstantonComplex
noncomputable section
instance fintypeTailIdx : (n : ℕ) → Fintype (tailIdx n)
  | 0 => inferInstanceAs (Fintype SG)
  | n+1 => letI := fintypeTailIdx n; inferInstanceAs (Fintype (Fin 32 × tailIdx n))
def baseZ (g : SG) (t : IncTuple 2) : ℤ :=
  match g with
  | none => if (t.val 1).val = (t.val 0).val+16 then 1 else 0
  | some p =>
    let r := t.val 0; let c := t.val 1
    let b := applyGamma p.val.2 (evenBit5 ⟨c.val%16,Nat.mod_lt _ (by decide)⟩)
    let d := applyGamma p.val.1 b.1
    if r.val < 16 ∧ 16 ≤ c.val ∧ r.val = (evenIdx16 d.1).val then b.2.2*d.2.2 else 0
def wedgeZ (k : ℕ) (a : Fin 32) (w : IncTuple k → ℤ) (t : IncTuple (k+1)) : ℤ := ∑ j : Fin (k+1), (-1:ℤ)^(j:ℕ) * (if a = t.val j then 1 else 0) * w ⟨t.val ∘ j.succAbove, t.property.comp (Fin.strictMono_succAbove j)⟩
def tailZ : (n : ℕ) → tailIdx n → IncTuple (n+2) → ℤ
  | 0,g => baseZ g
  | n+1,(a,g) => wedgeZ (n+2) a (tailZ n g)
theorem baseZ_cast (g : SG) (t : IncTuple 2) : (baseZ g t : ℂ) = splitColumn g t := by
  cases g with
  | none => simp [baseZ,splitColumn,splitJ]
  | some p => unfold baseZ splitColumn splitCol; simp

theorem wedgeZ_cast (k : ℕ) (a : Fin 32) (w : IncTuple k → ℤ) (t : IncTuple (k+1)) : (wedgeZ k a w t : ℂ) = cwedge k (axis a) (fun u => (w u : ℂ)) t := by
  simp [wedgeZ,cwedge,axis,Pi.single_apply,eq_comm]
theorem tailZ_cast (n : ℕ) (g : tailIdx n) (t : IncTuple (n+2)) : (tailZ n g t : ℂ) = tailColumn n g t := by
  induction n with
  | zero => exact baseZ_cast g t
  | succ n ih =>
    rcases g with ⟨a,g⟩
    change (wedgeZ (n+2) a (tailZ n g) t : ℂ) = cwedge (n+2) (axis a) (tailColumn n g) t
    rw [wedgeZ_cast]; simp only [ih]
def tailMatrixZ (n : ℕ) : Matrix (IncTuple (n+2)) (tailIdx n) ℤ := fun t g => tailZ n g t
theorem splitTail_finrank_matrix (n : ℕ) : Module.finrank ℂ (splitTail n) = ((tailMatrixZ n).map (fun q : ℤ => (q : ℂ))).rank := by
  have hc : ((tailMatrixZ n).map (fun q : ℤ => (q : ℂ))).col = tailColumn n := by funext g t; exact tailZ_cast n g t
  rw [Matrix.rank_eq_finrank_span_cols,hc,splitTail_span_columns]
end
end Spin10InstantonComplex
