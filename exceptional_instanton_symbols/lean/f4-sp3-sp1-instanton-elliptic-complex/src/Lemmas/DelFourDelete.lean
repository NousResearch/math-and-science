import Lemmas.DelFourRows
import Lemmas.DeletionBounds
namespace F4Sp3Sp1InstantonComplex.DelFour
open C3Sparse ZRows
def miss (d n : ℕ) := n/32768 != d && n/1024%32 != d && n/32%32 != d && n%32 != d
def deleted (d : U) (p : Ix) := (raw p).filter (fun q => miss d q.1)
lemma filter_val (pr : ℕ → Bool) (r : Row ℕ) (n : ℕ) : val (r.filter (fun q => pr q.1)) n = if pr n then val r n else 0 := by
 induction r with
 | nil => simp [val]
 | cons q r ih => obtain ⟨k,z⟩ := q; by_cases e : k=n <;> by_cases h : pr k <;> by_cases h' : pr n <;> simp_all [valCons]
lemma miss_key (d : U) (t : IncTuple 4) : miss d (key4 t) = true ↔ ¬ hasI d t := by
 have digs (a b c l : U) : pack4 a b c l / 32768 = a.val ∧ pack4 a b c l / 1024 % 32 = b.val ∧ pack4 a b c l /32 %32 = c.val ∧ pack4 a b c l %32 = l.val := by unfold pack4; omega
 obtain ⟨ha,hb,hc,hl⟩ := digs (t.val 0) (t.val 1) (t.val 2) (t.val 3)
 simp only [miss,key4,ha,hb,hc,hl,Bool.and_eq_true,bne_iff_ne,ne_eq,Fin.val_inj,hasI,not_exists]
 constructor
 · rintro ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ j; fin_cases j <;> assumption
 · intro h; exact ⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩
noncomputable def formOf (r : Row ℕ) : CF 4 := fun t => (val r (key4 t) : ℂ)
theorem deleted_mem (d : U) (p : Ix) : formOf (deleted d p) ∈ C4a.map (erase d) := by
 have hr : (fun t => (zFour p t : ℂ)) ∈ C4a := by rw [z_rows_spec.2]; exact Submodule.subset_span ⟨p,rfl⟩
 have he : formOf (deleted d p) = erase d (fun t => (zFour p t : ℂ)) := by
  funext t; change (val ((raw p).filter (fun q => miss d q.1)) (key4 t) : ℂ) = if hasI d t then 0 else (zFour p t : ℂ)
  rw [filter_val,raw_spec]; by_cases h : hasI d t <;> simp [miss_key,h]
 exact he ▸ Submodule.mem_map_of_mem hr
end F4Sp3Sp1InstantonComplex.DelFour
