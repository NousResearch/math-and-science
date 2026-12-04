import Lemmas.SLSearchPricePoly
import Lemmas.SLTrialMeasure
import Lemmas.SLExactProgram
namespace V7.SL.Ctrl.Price
/-- Source-level obligation on the real trial, restricted to actual ABI values. -/
def TrialWork (N U n W F : ℕ) := ∀ t : Trial.Mem, Trial.fits W t → t 0=N → t 1=U → t 2=n → 2≤t 3 → t 3≤n^6 → 1≤t 4 → t 4≤n^6 → 1≤t 5 → t 5≤U → t 6<N → Trial.writes W Trial.trialCode t ∧ Trial.work Trial.trialCode t ≤ F
lemma workContract {N U n W F} (h : TrialWork N U n W F) : Contract N U n W (Trial.feeCap W*F) Trial.trialCode := by
  intro t f a b c d e g j k l m
  obtain ⟨wr,w⟩ := h t f a b c d e g j k l m
  obtain ⟨out,pr⟩ := Trial.measurePrice _ t W f wr
  exact ⟨out,pr.trans (Nat.mul_le_mul_left _ w)⟩
/-- Correctness is unconditional here; only trial work and write widths remain conditional. -/
theorem exactPrice {D N W L a S b : ℕ} (hN : 1<N) (H : Init.width D N ≤ W) (hW : W ≤ L*(N.size+1)^a) (h : TrialWork N (V7.cutoff D N) N.size W (S*(N.size+1)^b*V7.cutoff D N)) : (Shared.exactProgram D).eval (input N) 0 = V7.search D N ∧ V7.SL.price (Shared.exactProgram D) (input N) ≤ (4*(200*(4*L+2)^2*S+40000*(4*L+2)^2))*(N.size+1)^(13+b+2*a)*(V7.cutoff D N)^3 := by
  refine ⟨Shared.exactProgramCorrect D _ hN,?_⟩
  let x := N.size+1
  let U := V7.cutoff D N
  let F := S*x^b*U
  let Q := 200*(4*L+2)^2*S
  have one : 1 ≤ x^a := Nat.one_le_pow _ _ (by dsimp [x];omega)
  have w : 4*W+2 ≤ (4*L+2)*x^a := by change W ≤ L*x^a at hW; nlinarith only [hW,one]
  have wc : Trial.feeCap W ≤ 200*(4*L+2)^2*x^(2*a) := by
    calc Trial.feeCap W ≤ 200*((4*L+2)*x^a)^2 := by unfold Trial.feeCap;gcongr
         _ = _ := by rw [Nat.mul_comm 2 a,pow_mul];ring
  have full : Trial.feeCap W*F ≤ Q*x^(b+2*a)*U := by
    calc Trial.feeCap W*F ≤ (200*(4*L+2)^2*x^(2*a))*F := Nat.mul_le_mul_right _ wc
         _ = _ := by unfold F Q;rw [pow_add];ring
  have ok : Contract N U N.size W (Q*x^(b+2*a)*U) Trial.trialCode := by
    intro t f r0 r1 r2 s1 s2 a1 a2 j1 j2 z
    obtain ⟨f',c⟩ := workContract h t f r0 r1 r2 s1 s2 a1 a2 j1 j2 z
    exact ⟨f',c.trans full⟩
  have out := programPoly (D:=D) (L:=L) (a:=a) (S:=Q) (b:=b+2*a) Trial.trialCode (by omega) H hW ok
  simpa only [Q,max_eq_left (by omega : 2*a≤b+2*a),Nat.add_assoc,Shared.exactProgram] using out
end V7.SL.Ctrl.Price
