import Lemmas.Data
import Lemmas.WedgeMatrix
import Lemmas.WedgeElim
namespace G2So4InstantonObstruction
namespace WElim
abbrev WR := Zsqrtd 3
noncomputable def weval : WR →+* ℝ := Zsqrtd.lift ⟨Real.sqrt 3, by norm_num [← sq]⟩
lemma weval_inj : Function.Injective weval := by
  apply (injective_iff_map_eq_zero _).2
  intro z h
  change (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 3 = 0 at h
  have hir : Irrational (Real.sqrt 3) := by norm_num
  by_cases hi : z.im = 0
  · ext <;> simp_all
  · have hn : (z.im : ℝ) ≠ 0 := by exact_mod_cast hi
    exfalso; apply hir.ne_rational (-z.re) z.im
    rw [eq_div_iff hn]; push_cast; linarith
def upper (g : Fin 6) (r c : Fin 8) : WR :=
  match g.val, r.val, c.val with
  | 0, 0, 5 | 0, 2, 7 => Zsqrtd.sqrtd
  | 0, 1, 4 | 0, 3, 6 => -Zsqrtd.sqrtd
  | 0, 4, 7 | 0, 5, 6 => -2
  | 1, 0, 4 | 1, 1, 5 | 1, 2, 6 | 1, 3, 7 => -Zsqrtd.sqrtd
  | 1, 4, 6 => -2
  | 1, 5, 7 => 2
  | 2, 0, 1 | 2, 2, 3 => 3
  | 2, 4, 5 | 2, 6, 7 => 1
  | 3, 0, 3 | 3, 4, 7 => 1
  | 3, 1, 2 | 3, 5, 6 => -1
  | 4, 0, 2 | 4, 1, 3 | 4, 4, 6 | 4, 5, 7 => -1
  | 5, 0, 1 | 5, 4, 5 => 1
  | 5, 2, 3 | 5, 6, 7 => -1
  | _, _, _ => 0
lemma upper_ok (g : Fin 6) (r c : Fin 8) : weval (upper g r c) = so4Upper g r c := by
  have hs : weval Zsqrtd.sqrtd = Real.sqrt 3 := by simp [weval, Zsqrtd.lift_apply_apply, Zsqrtd.sqrtd]
  unfold upper; split <;> simp_all [so4Upper, map_ofNat]
def wcalc (i : Fin 8) (f : IncTuple 2 → WR) (t : IncTuple 3) : WR := ∑ j : Fin 3, (-1)^j.val * (if t.1 j = i then 1 else 0) * f ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
def entry (g : Fin 6) (t : IncTuple 2) := upper g (t.1 0) (t.1 1)
def delta (u t : IncTuple 2) : WR := if t = u then 1 else 0
lemma wcalc_ok (i : Fin 8) (f : IncTuple 2 → WR) (ω : Form 2) (h : ∀ s, weval (f s) = ω s) (t : IncTuple 3) : weval (wcalc i f t) = wedge1 (stdBasis i) ω t := by simp [wcalc, wedge1, stdBasis, map_sum, apply_ite, h]
lemma entry_ok (g : Fin 6) (t : IncTuple 2) : weval (entry g t) = so4Form g t := by
  have h : (t.1 0).val < (t.1 1).val := t.2 (show (0 : Fin 2) < 1 by decide)
  change weval (upper g _ _) = so4Entry g _ _
  simp [upper_ok, so4Entry, h]
lemma delta_ok (u t : IncTuple 2) : weval (delta u t) = (EuclideanSpace.basisFun (IncTuple 2) ℝ) u t := by simp [delta, apply_ite, EuclideanSpace.basisFun_apply, eq_comm]
end WElim
end G2So4InstantonObstruction
