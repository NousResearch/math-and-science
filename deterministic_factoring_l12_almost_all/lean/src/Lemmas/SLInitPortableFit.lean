import Lemmas.SLInitPortableTrace
namespace V7.SL.InitPortable
open V7.SL.Init (size_sum size_prod size_self_le argWidth innerRoot_le cutoffWidth)
def writesFit (W : ℕ) : Code → R → Prop
  | .lit _ n, _ => n.size ≤ W
  | .set op _ x y, v => (op.val (v x) (v y)).size ≤ W
  | .seq p q, v => writesFit W p v ∧ writesFit W q (p.eval v)
  | .cond i p q, v => if v i = 0 then writesFit W p v else writesFit W q v
  | .rep i p, v => ∀ j < v i, writesFit W p (p.eval^[j] v)
lemma wf_step (v:R) (W:ℕ) (h2:v 85=2) (ha : (v 81+v 82).size≤W) (hs : (mid v * mid v).size≤W) : writesFit W step v := by
  have hm : (mid v).size≤W := (Nat.size_le_size (Nat.div_le_self ..)).trans ha
  have hd : (mid v * mid v - v 80).size≤W := (Nat.size_le_size (Nat.sub_le ..)).trans hs
  simp only [mid,h2] at hm hs hd
  simp +decide only [step,writesFit,eSet,IOp.val,h2,ite_true,ite_false,Nat.sub_eq_zero_iff_le,ha,hm,hs,hd,ite_self,and_self]
lemma wf_sqrt (v:R) (W:ℕ) (hw : 2*((v 80).size+1)≤W) : writesFit W sqrtProg v := by
  have h1 : (v 80+1).size ≤ W := by have := size_sum (v 80) 1;norm_num at this;omega
  have hlen : (v 80).size.size ≤ W := by have := size_self_le (v 80).size;omega
  constructor
  · have hh : Nat.size 2 = 2 := by decide
    simp +decide only [prep,writesFit,eLit,IOp.val,eSet,ite_true,ite_false];norm_num [hh];omega
  · intro j hj
    obtain ⟨_,two,_,_,ha,hs⟩ := sqrtTraceWidth v j
    exact wf_step _ _ two (by omega) (by omega)
lemma size_mono_sqrt (x:ℕ) : x.sqrt.size ≤ x.size := Nat.size_le_size (Nat.sqrt_le_self x)
def width (D N : ℕ) := (D+8)*(N.size+1)
lemma width_bounds (D N : ℕ) : let n := N.size; let W := width D N; 2*(n+1)≤W ∧ 2*((n*n.size).size+1)≤W ∧ D.size ≤ W ∧ (D*(n*n.size).sqrt).size≤W ∧ (V7.cutoff D N).size≤W ∧ 6*n+1≤W := by
  dsimp only
  have h := argWidth N.size
  have hD := size_self_le D
  have he := Nat.mul_le_mul_left D (innerRoot_le N.size)
  have he' := size_self_le (D*(N.size*N.size.size).sqrt)
  have hu := cutoffWidth D N
  unfold width;rw [Nat.add_mul,Nat.mul_add,Nat.mul_add];omega
set_option linter.unusedSimpArgs false
macro "port_fit" : tactic => `(tactic| simp +decide only [preCode,argCode,cutCode,hCode,writesFit,eSeq,eLit,eSet,IOp.val,ite_true,ite_false])
lemma wf_pre (v:R) (W:ℕ) (hw:2*((v 0).size+1)≤W) : writesFit W preCode v := by
  constructor
  · change (v 0).size≤W;omega
  · apply wf_sqrt; simpa +decide only [eSet,ite_true,IOp.val] using hw
lemma wf_arg (v:R) (W:ℕ) (hx:(v 81).size≤W) (hw:2*((v 0).size+1)≤W) (hr:2*(((v 0).size*(v 0).size.size).size+1)≤W) : writesFit W argCode v := by
  have h2 := size_self_le (v 0).size
  have h3 := size_self_le (v 0).size.size
  unfold argCode
  refine ⟨hx,?_,?_,?_,?_⟩
  · simp +decide only [writesFit,eSet,IOp.val,ite_true,ite_false];omega
  · simp +decide only [writesFit,eSet,IOp.val,ite_true,ite_false];omega
  · simp +decide only [writesFit,eSet,IOp.val,ite_true,ite_false];omega
  · apply wf_sqrt; simpa +decide only [eSet,IOp.val,ite_true,ite_false] using hr
lemma wf_cut (D:ℕ) (v:R) (W:ℕ) (hd:D.size≤W) (he:(D*v 81).size≤W) (hu:(2^(D*v 81)).size≤W) : writesFit W (cutCode D) v := by port_fit; exact ⟨hd,he,hu⟩
lemma wf_h (v:R) (W:ℕ) (hw:6*(v 2)+1≤W) : writesFit W hCode v := by
  have h2 := size_prod (v 2) (v 2)
  have h3 := size_prod (v 2*v 2) (v 2)
  have h6 := size_prod (v 2*v 2*v 2) (v 2*v 2*v 2)
  have h := size_self_le (v 2)
  port_fit;omega
theorem initWidth (D:ℕ) (v:R) : writesFit (width D (v 0)) (initProg D) v := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := width_bounds D (v 0)
  obtain ⟨p,q⟩ := preSpec v
  obtain ⟨a,b,c,d⟩ := argSpec (preCode.eval v)
  unfold initProg
  refine ⟨wf_pre _ _ h0,wf_arg _ _ ?_ ?_ ?_, wf_cut _ _ _ h2 ?_ ?_,wf_h _ _ ?_⟩
  · rw [q]; exact (size_mono_sqrt (v 0)).trans (by omega)
  · simpa only [p] using h0
  · simpa only [p] using h1
  · simpa only [d,p] using h3
  · simpa only [d,p,V7.cutoff] using h4
  · simpa +decide only [cutCode,eSeq,eLit,eSet,ite_true,ite_false,b,p] using h5
end V7.SL.InitPortable
