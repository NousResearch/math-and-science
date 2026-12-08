import Lemmas.QCertEntry
import Lemmas.QCertSources
namespace E7Spin12Sp1InstantonComplex
private def mk2 (i j : Fin 64) (h : i < j) : IncTuple 2 := ⟨![i,j], Fin.strictMono_iff_lt_succ.mpr (by intro x; fin_cases x; exact h)⟩
def qcZCol (d : Bool) (x : QcRaw) (t : IncTuple 4) : ℂ := qcEntry d x t
theorem qc_span (d : Bool) (w : Weight) : qBlock d w = Submodule.span ℂ (qcZCol d '' {x | x ∈ qcSources w}) := by
  unfold qBlock; congr 1; ext v; constructor
  · rintro ⟨p,hp,rfl⟩; exact ⟨_,(qcert_sources _ _).mpr hp,funext (fun t => (qcert_integer d p t).symm)⟩
  · rintro ⟨⟨i,j,g⟩,hp,rfl⟩; obtain ⟨hij,h⟩ := (qc_mem ..).mp hp; let p : QIx := (mk2 i j hij,g); exact ⟨p,funext h,funext (qcert_integer d p)⟩

theorem qc_full_columns {n : ℕ} (d : Bool) (w : Weight) (xs : Fin n → QcRaw) (ts : Fin n → IncTuple 4) (hx : qcSources w = List.ofFn xs) (diag : ∀ i, qcEntry d (xs i) (ts i) ≠ 0) (tri : ∀ i j, i < j → qcEntry d (xs j) (ts i) = 0) : Module.finrank ℂ (qBlock d w) = n := by
  rw [qc_span,hx]; have hr : qcZCol d '' {x | x ∈ List.ofFn xs} = Set.range (fun i => qcZCol d (xs i)) := by ext v; simp [List.mem_ofFn]
  rw [hr]; refine (finrank_span_eq_card ?_).trans (Fintype.card_fin n)
  rw [Fintype.linearIndependent_iff]; intro c hc i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he := congrFun hc (ts i); simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
    rw [Finset.sum_eq_single i] at he
    · exact (mul_eq_zero.mp he).resolve_right (by unfold qcZCol; exact_mod_cast diag i)
    · intro j _ hji; rcases lt_or_gt_of_ne hji with h|h; simp [ih j h]; simp [qcZCol,tri i j h]
    · simp

private def t2a : IncTuple 4 := ⟨![0,1,3,14], by decide⟩
private def t2b : IncTuple 4 := ⟨![0,1,2,15], by decide⟩
set_option maxHeartbeats 800000 in
theorem qcert_two : Module.finrank ℂ (qBlock false (repWt false [0,0,2,2,4,4,0])) = 2 := by
  apply qc_full_columns (xs := ![(0,3,65),(1,2,65)]) (ts := ![t2a,t2b])
  · decide +kernel
  · decide +kernel
  · decide +kernel
end E7Spin12Sp1InstantonComplex
