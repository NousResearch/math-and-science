import Lemmas.QCertSupport
namespace E7Spin12Sp1InstantonComplex
abbrev QcRow := List (IncTuple 4 × ℤ)
def qcCode (t : IncTuple 4) : ℕ := (((t.val 0).val*64+(t.val 1).val)*64+(t.val 2).val)*64+(t.val 3).val
def qcVal : QcRow → IncTuple 4 → ℤ
  | [],_ => 0
  | (u,v)::xs,t => (if u=t then v else 0)+qcVal xs t
def qcVec (r : QcRow) (t : IncTuple 4) : ℂ := qcVal r t
def qcRow (d : Bool) (x : QcRaw) : QcRow := (((qcCand x).dedup.map (fun t => (t,qcEntry d x t))).filter (fun p => decide (p.2 ≠ 0))).mergeSort (fun a b => decide (qcCode a.1 ≤ qcCode b.1))
private lemma qValSum (r : QcRow) (t : IncTuple 4) : qcVal r t = (r.map (fun p => if p.1=t then p.2 else 0)).sum := by induction r with | nil => rfl | cons p r ih => simp [qcVal,ih]
private theorem qValPerm {r s : QcRow} (hp : r.Perm s) (t : IncTuple 4) : qcVal r t = qcVal s t := by simp only [qValSum]; exact (hp.map _).sum_eq
private lemma qValF (r : QcRow) (t : IncTuple 4) : qcVal (r.filter (fun p => decide (p.2 ≠ 0))) t = qcVal r t := by induction r with | nil => rfl | cons p r ih => by_cases hp : p.2 = 0 <;> simp [hp,qcVal] at ih ⊢ <;> exact ih
private lemma qValMap (a : IncTuple 4 → ℤ) (l : List (IncTuple 4)) (hd : l.Nodup) (t : IncTuple 4) : qcVal (l.map (fun s => (s,a s))) t = if t ∈ l then a t else 0 := by
  induction l with
  | nil => simp [qcVal]
  | cons u l ih => obtain ⟨hu,hl⟩ := List.nodup_cons.mp hd; by_cases h : u=t
                   · subst u; simp [qcVal,ih hl,hu]
                   · simp [qcVal,ih hl,h,Ne.symm h]
theorem qc_row_spec (d : Bool) (x : QcRaw) : qcVec (qcRow d x) = qcZCol d x := by
  ext t; apply congrArg Int.cast; unfold qcRow; rw [qValPerm (List.mergeSort_perm ..),qValF,qValMap _ _ (List.nodup_dedup _)]; split <;> rename_i h
  · rfl
  · by_contra hn; exact h (List.mem_dedup.mpr (qc_support d x t (Ne.symm hn)))

def qcSpace (rs : List QcRow) := Submodule.span ℂ (qcVec '' {r | r ∈ rs})
def qcRows (d : Bool) (w : Weight) := (qcSources w).map (qcRow d)
theorem qc_block_rows (d : Bool) (w : Weight) : qBlock d w = qcSpace (qcRows d w) := by
  rw [qc_span]; unfold qcSpace qcRows; congr 1; ext v; simp [qc_row_spec]
end E7Spin12Sp1InstantonComplex
