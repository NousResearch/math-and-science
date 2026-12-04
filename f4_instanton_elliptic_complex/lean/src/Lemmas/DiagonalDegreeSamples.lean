import Lemmas.DiagonalBlockModel
namespace F4InstantonComplex
open DiagCert
private lemma deg_sq {f} (hf : H 1 f) : H 2 (fun s t => (f s t)^2) := by simpa [pow_two] using hf.mul hf
private lemma deg_matmul {ι : Type*} [Fintype ι] {A B : ℝ → ℝ → Matrix ι ι ℝ} {a b : ℕ} (hA : ∀ i j, H a (fun s t => A s t i j)) (hB : ∀ i j, H b (fun s t => B s t i j)) (i j : ι) : H (a+b) (fun s t => (A s t * B s t) i j) := H.sum _ (fun k => (hA i k).mul (hB k j))
theorem block_of_degree_samples (h : Fin 32) (hd : ∀ i j, H 2 (fun s t => blockMat h (pencil s t) i j)) (hz : ∀ k : Fin 7, blockTest 1 (k.val : ℝ) h) (s t : ℝ) : blockTest s t h := by
  classical
  let C (s t : ℝ) := blockMat h (pencil s t)
  let q (s t : ℝ) := s^2+3*t^2
  let l (s t : ℝ) := if h.val<16 then s+t else if h.val<24 then -s+t else -2*t
  let a (s t : ℝ) := if h.val<8 then 216*q s t else 432*q s t-162*(l s t)^2
  let b (s t : ℝ) := if h.val<8 then 504*q s t else 336*q s t+126*(l s t)^2
  let D (s t : ℝ) := (a s t+b s t) • (1 : Matrix (blockIx 2 h) (blockIx 2 h) ℝ) - C s t
  let Y (s t : ℝ) := C s t * D s t
  have hC : ∀ i j, H 2 (fun s t => C s t i j) := hd
  have hq : H 2 q := (deg_sq H.s).add ((deg_sq H.t).scale 3)
  have hl : H 1 l := by dsimp only [l]; split_ifs <;> first | exact H.s.add H.t | exact H.s.neg.add H.t | exact H.t.scale (-2)
  have ha : H 2 a := by dsimp only [a]; split_ifs <;> first | exact hq.scale 216 | exact (hq.scale 432).sub ((deg_sq hl).scale 162)
  have hb : H 2 b := by dsimp only [b]; split_ifs <;> first | exact hq.scale 504 | exact (hq.scale 336).add ((deg_sq hl).scale 126)
  have hD (i j) : H 2 (fun s t => D s t i j) := ((ha.add hb).mul (H.const _)).sub (hC i j)
  have hY := deg_matmul hC hD
  by_cases e : h.val=0
  · simp only [blockTest,e,if_true]; ext i j
    apply (hC i j).vanish (by decide)
    intro k; have z := hz k; simp only [blockTest,e,if_true] at z; exact congrFun (congrFun z i) j
  · have z (k : Fin 7) : C 1 k.val * Y 1 k.val = (a 1 k.val * b 1 k.val) • C 1 k.val ∧ (Y 1 k.val).trace=8*a 1 k.val*b 1 k.val := by simpa only [blockTest,e,if_false] using hz k
    simp only [blockTest,e,if_false]; constructor
    · ext i j
      apply sub_eq_zero.mp; apply ((deg_matmul hC hY i j).sub ((ha.mul hb).mul (hC i j))).vanish (by decide)
      intro k; exact sub_eq_zero.mpr (congrFun (congrFun (z k).1 i) j)
    · apply sub_eq_zero.mp; apply ((H.sum Finset.univ (fun i => hY i i)).sub ((ha.scale 8).mul hb)).vanish (by decide)
      intro k; exact sub_eq_zero.mpr (z k).2
end F4InstantonComplex
