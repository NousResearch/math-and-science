import Lemmas.TraceFrame
namespace E6InstantonComplex
abbrev TFRow := TFIndex × TFIndex × ℤ
def tfNZ (k : TFLabel) (a : TFIndex) : List TFRow := (List.finRange 54).filterMap fun b => if a < b then let v := tfEntry k a b; if v = 0 then none else some (a,b,tfWeight a * tfWeight b * v) else none
def tfRows (k : TFLabel) : List TFRow := (List.finRange 54).flatMap (tfNZ k)
def tfDot (rows : List TFRow) (k : TFLabel) : ℤ := (rows.map fun r => r.2.2 * tfEntry k r.1 r.2.1).sum
def tfG : TFLabel → TFLabel → ℤ
| .inl i, .inl j => if i=j then (if i.val<24 then 24 else 96) else 0
| .inr i, .inr j => if i=j then (if i.val<3 then 20 else 24) else if i.val<3 ∧ j.val<3 then 8 else 0
| _,_ => 0
private lemma sumFlat {α β} (l : List α) (f : α → List β) (g : β → ℤ) : ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by induction l <;> simp [*]
private lemma sumFilt {α β} (l : List α) (f : α → Option β) (g : β → ℤ) : ((l.filterMap f).map g).sum = (l.map (fun x => ((f x).map g).getD 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [List.filterMap_cons,h,ih]
private lemma rangeSum {n} (f : Fin n → ℤ) : ((List.finRange n).map f).sum = ∑ i, f i := by rw [←List.ofFn_eq_map,List.sum_ofFn]
private def tfPair : {p : TFIndex × TFIndex // p.1 < p.2} ≃ IncTuple 2 where
  toFun p := ⟨![p.1.1,p.1.2],Fin.strictMono_iff_lt_succ.mpr (fun k => by fin_cases k; exact p.2)⟩
  invFun t := ⟨(t.1 0,t.1 1),t.2 (by decide : (0:Fin 2)<1)⟩
  left_inv _ := rfl
  right_inv _ := by apply Subtype.ext; funext i; fin_cases i <;> rfl
private lemma tfTriangle (f : TFIndex × TFIndex → ℤ) : (∑ a, ∑ b, if a<b then f (a,b) else 0) = ∑ t : IncTuple 2, f (t.1 0,t.1 1) := by
  classical
  let s := Finset.univ.filter (fun p : TFIndex × TFIndex => p.1 < p.2)
  calc _ = ∑ p : TFIndex × TFIndex, if p.1 < p.2 then f p else 0 := (Fintype.sum_prod_type _).symm
       _ = ∑ p ∈ s, f p := (Finset.sum_filter _ _).symm
       _ = ∑ p : {p : TFIndex × TFIndex // p.1 < p.2}, f p.1 := Finset.sum_subtype s (by simp [s]) f
       _ = _ := tfPair.sum_comp (fun t => f (t.1 0,t.1 1))
lemma tfDot_inner (i j : TFLabel) : (tfDot (tfRows i) j : ℝ) = 4 * inner ℝ (tfPrimal i) (tfPrimal j) := by
  let f (p : TFIndex × TFIndex) := tfWeight p.1 * tfWeight p.2 * tfEntry i p.1 p.2 * tfEntry j p.1 p.2
  have h : tfDot (tfRows i) j = ∑ a, ∑ b, if a<b then f (a,b) else 0 := by
    rw [tfDot,tfRows,sumFlat,rangeSum]; apply Finset.sum_congr rfl; intro a _
    rw [tfNZ,sumFilt,rangeSum]; apply Finset.sum_congr rfl; intro b _
    by_cases hab : a<b <;> by_cases he : tfEntry i a b = 0 <;> simp [hab,he,f]
  rw [h,tfTriangle,Int.cast_sum]
  change _ = 4 * inner ℝ (tfPrimal i : Form 2) (tfPrimal j : Form 2)
  rw [PiLp.inner_apply,Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
  change (f (t.1 0,t.1 1) : ℝ) = 4 * ((tfPrimal j : Form 2) t * (tfPrimal i : Form 2) t)
  simp only [f,Int.cast_mul,tfPrimal_row,←tfScale_sq]; ring
end E6InstantonComplex
