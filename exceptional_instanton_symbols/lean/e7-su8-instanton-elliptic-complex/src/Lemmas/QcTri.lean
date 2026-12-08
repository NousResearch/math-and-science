import Lemmas.QcTabs
import Lemmas.QcInt
namespace E7Su8InstantonComplex
private theorem qc_tri {n : ℕ} (d : Bool) (x : Fin n → QcIx) (s : Fin n → IncTuple 4) (hd : ∀ i, qcZ4 d (qcRaw (x i)) (s i) ≠ 0) (ho : ∀ i j, i < j → qcZ4 d (qcRaw (x j)) (s i) = 0) : LinearIndependent ℂ (fun i => qcCol d (x i)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he := congrFun hc (s i); simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
    rw [Finset.sum_eq_single i] at he
    · apply (mul_eq_zero.mp he).resolve_right; rw [←qcZ4_spec]; exact_mod_cast hd i
    · intro j _ hji; rcases lt_or_gt_of_ne hji with h|h; simp [ih j h]; rw [←qcZ4_spec]; have hz := ho i j h; change qcZ4 d (_,_,_) _ = 0 at hz; simp [hz]
    · simp
theorem qc_triangular_rank {n : ℕ} (d : Bool) (w : QcWeight) (x : Fin n → QcIx) (s : Fin n → IncTuple 4)
    (hc : qcSrc (qcPack w) = List.ofFn (fun i => qcRaw (x i))) (hw : ∀ i, qcSource (x i) = w)
    (hd : ∀ i, qcZ4 d (qcRaw (x i)) (s i) ≠ 0) (ho : ∀ i j, i < j → qcZ4 d (qcRaw (x j)) (s i) = 0) : Module.finrank ℂ (qcBlock d w) = n := by
  have hspan : qcBlock d w = Submodule.span ℂ (Set.range (fun i => qcCol d (x i))) := by
    apply congrArg (Submodule.span ℂ); ext v; constructor
    · rintro ⟨p,hp,rfl⟩; have hm := qc_src_cover p (w:=w) hp; rw [hc,List.mem_ofFn] at hm; obtain ⟨i,hi⟩ := hm; exact ⟨i,congrArg (qcCol d) (qc_raw_injective hi)⟩
    · rintro ⟨i,rfl⟩; exact ⟨x i,hw i,rfl⟩
  rw [hspan]; exact (finrank_span_eq_card (qc_tri d x s hd ho)).trans (Fintype.card_fin n)
def qcPair (a b : Fin 70) (h : a<b := by decide) : IncTuple 2 := ⟨![a,b],Fin.strictMono_iff_lt_succ.mpr (by intro j; fin_cases j; exact h)⟩
def qcFour (a b c d : Fin 70) (h : a<b ∧ b<c ∧ c<d := by decide) : IncTuple 4 := ⟨![a,b,c,d],Fin.strictMono_iff_lt_succ.mpr (by intro j; fin_cases j; exact h.1; exact h.2.1; exact h.2.2)⟩
end E7Su8InstantonComplex
