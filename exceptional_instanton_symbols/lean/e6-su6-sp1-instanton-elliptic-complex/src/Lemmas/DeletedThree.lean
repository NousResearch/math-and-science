import Lemmas.RankFastThree
namespace E6Su6Sp1InstantonComplex.RankDelete
open RankExterior RankBridge RankFast
def keep {k : ℕ} (t : IncTuple (k+1)) := decide (t.val 0 ≠ 0)
def clipped {k : ℕ} (r : Row (IncTuple (k+1))) := r.filter (fun p => keep p.1)
theorem clipped_val {k : ℕ} (r : Row (IncTuple (k+1))) (a : IncTuple (k+1)) : val (clipped r) a = if keep a then val r a else 0 := by
  induction r with
  | nil => simp [clipped,val]
  | cons p r ih =>
    by_cases h : keep p.1 <;> by_cases ha : keep a <;> by_cases e : p.1=a <;> simp_all [clipped,val]
private theorem keep_iff {k} (t : IncTuple (k+1)) : keep t ↔ ¬∃ j, t.val j=0 := by
  simp only [keep,decide_eq_true_eq]; constructor
  · intro hn ⟨j,hj⟩; apply hn; apply le_antisymm _ (Fin.zero_le _); exact (t.2.monotone (Fin.zero_le j)).trans hj.le
  · intro hn e; exact hn ⟨0,e⟩
theorem erase_row {k} (r : Row (IncTuple (k+1))) : erase 0 (fun t => (val r t : ℂ)) = fun t => (val (clipped r) t : ℂ) := by
  funext t; change (if ∃ j,t.val j=0 then 0 else _) = _; rw [clipped_val]; by_cases h : ∃ j,t.val j=0 <;> simp_all [keep_iff]
theorem key_zero {k} (t : IncTuple (k+1)) : (key t)%40=(t.val 0).val := by change ((t.val 0).val+40*pack (Fin.tail t.val))%40 = (t.val 0).val; have h: (t.val 0).val < 40 := (t.val 0).isLt; omega
def clipCode (r : RankCert.Row) := r.filter (fun p => p.1%40 != 0)
theorem clip_encode {k} (r : Row (IncTuple (k+1))) : clipCode (encode r) = encode (clipped r) := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    have he : (key p.1 % 40 != 0) = keep p.1 := by
      rw [key_zero]; by_cases h : p.1.val 0 = 0
      · simp [keep,h]
      · have hn : (p.1.val 0).val ≠ 0 := fun e => h (Fin.ext e)
        simp [keep,h,hn]
    by_cases h : keep p.1 <;> simp_all [clipCode,encode,clipped]
end E6Su6Sp1InstantonComplex.RankDelete
namespace E6Su6Sp1InstantonComplex
open RankBridge RankExterior RankDelete RankFast
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem del3_run : RankCert.rank? 200 (ids3.map (fun p => clipCode (fast3 p))) = some 1442 := by decide +kernel
theorem deleted_three : Module.finrank ℂ (C3a.map (erase 0)) = 1442 := by
  have hh : C3a = Submodule.span ℂ (Set.range (fun p t => (val (row3 p) t : ℂ))) := by simp only [row3_spec,cubic_span]
  rw [hh,Submodule.map_span,←Set.range_comp]; have he : (erase 0) ∘ (fun p t => (val (row3 p) t : ℂ)) = fun p t => (val (clipped (row3 p)) t : ℂ) := funext (fun p => erase_row (k:=2) (row3 p))
  rw [he,compressed (fun p => clipped (row3 p)) ids3 (by rintro ⟨i,g⟩; simp [ids3])]; apply RankCert.table_rank (f:=200)
  exact (congrArg (RankCert.rank? 200) (List.map_congr_left (fun p _ => ((congrArg clipCode (fast3_eq p)).trans (clip_encode _)).symm))).trans del3_run
end E6Su6Sp1InstantonComplex
