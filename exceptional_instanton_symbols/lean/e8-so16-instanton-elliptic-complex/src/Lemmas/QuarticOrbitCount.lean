import Lemmas.WeightBlocks
namespace E8So16InstantonComplex
structure QuarticTag where
  outer : ℕ
  inner : ℕ
  negOdd : Bool
  deriving DecidableEq
def quarticStep (s : QuarticTag) (a : Fin 5) : QuarticTag :=
  match a.val with
  | 0 => ⟨s.outer+1,s.inner,!s.negOdd⟩
  | 1 => ⟨s.outer,s.inner+1,!s.negOdd⟩
  | 2 => s
  | 3 => ⟨s.outer,s.inner+1,s.negOdd⟩
  | _ => ⟨s.outer+1,s.inner,s.negOdd⟩
def quarticTag : (n : ℕ) → QuarticTag → (Fin n → Fin 5) → QuarticTag
  | 0,s,_ => s
  | n+1,s,w => quarticTag n (quarticStep s (w 0)) (fun i => w i.succ)
def quarticOrbitValue (s : QuarticTag) : ℕ := match s.outer,s.inner with
  | 0,0 => 2100 | 1,0 => 217 | 0,2 => 765 | 2,0 => 16 | 1,2 => 71
  | 0,4 => 269 | 2,2 => 4 | 1,4 => 22 | 0,6 => 90 | 2,4 => 1
  | 1,6 => 6 | 0,8 => if s.negOdd then 28 else 27 | _,_ => 0
def quarticPredict (w : Weight 4) := quarticOrbitValue (quarticTag 8 ⟨0,0,false⟩ w)
private def agg : ℕ → QuarticTag → ℕ
 | 0,s => quarticOrbitValue s
 | n+1,s => agg n (quarticStep s 0) + agg n (quarticStep s 1) + agg n s + agg n (quarticStep s 3) + agg n (quarticStep s 4)
private lemma total_rec (n : ℕ) (s : QuarticTag) : ∑ w : Fin n → Fin 5, quarticOrbitValue (quarticTag n s w) = agg n s := by
  induction n generalizing s with
  | zero => simp [quarticTag,agg]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 5)).sum_comp, Fintype.sum_prod_type,Fin.sum_univ_five]
    simp [quarticTag,Fin.consEquiv,agg,ih,quarticStep]
set_option maxHeartbeats 1500000 in
private theorem weighted_eval : agg 8 ⟨0,0,false⟩ = 951956 := by decide +kernel
theorem quarticPredict_total : ∑ w : Weight 4, quarticPredict w = 951956 := (total_rec 8 ⟨0,0,false⟩).trans weighted_eval
end E8So16InstantonComplex
