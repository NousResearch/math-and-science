import Lemmas.IcoBase
open scoped Classical
open SpectralTuranIcosahedron

theorem icoWeightedUpper {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) {t : ℝ} (hr : ∀ i, (∑ j, if G.Adj i j then w j else 0) ≤ t*w i) (x : Fin n → ℝ) : quadForm G x ≤ t * normSq x := by
  let f (i j : Fin n) := if G.Adj i j then (x i)^2 / w i * w j else 0
  have hp (i j : Fin n) : 2*(if G.Adj i j then x i*x j else 0) ≤ f i j + f j i := by
    by_cases h : G.Adj i j
    · simp only [f,h,h.symm, ite_true]
      field_simp [hw i, hw j]
      nlinarith only [sq_nonneg (x i*w j - x j*w i)]
    · have h' : ¬ G.Adj j i := fun e => h e.symm
      simp [f,h,h']
  have hrow (i : Fin n) : ∑ j, f i j ≤ t*(x i)^2 := calc
    _ = (x i)^2/w i * (∑ j, if G.Adj i j then w j else 0) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; by_cases h : G.Adj i j <;> simp [f,h]
    _ ≤ (x i)^2/w i * (t*w i) := mul_le_mul_of_nonneg_left (hr i) (div_nonneg (sq_nonneg _) (hw i).le)
    _ = _ := by field_simp [(hw i).ne']
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hp i j))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h
  have hswap : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  rw [hswap] at h
  have h2 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hrow i)
  rw [← Finset.mul_sum] at h2
  unfold quadForm normSq
  linarith

theorem icoRowWitness {n : ℕ} (hn : 0 < n) (H : SimpleGraph (Fin n)) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) {t : ℝ} (he : ∀ i, (∑ j, if H.Adj i j then w j else 0) = t*w i) : ∃ y : Fin n → ℝ, normSq y = 1 ∧ quadForm H y = t := by
  let u : Fin n := ⟨0,hn⟩
  have hN : 0 < normSq w := lt_of_lt_of_le (sq_pos_of_pos (hw u)) (Finset.single_le_sum (f:=fun i => (w i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ u))
  let C := Real.sqrt (normSq w)
  have hC : C^2 = normSq w := Real.sq_sqrt hN.le
  have hpos : 0 < C := Real.sqrt_pos.mpr hN
  let y (i : Fin n) := w i / C
  have hy : normSq y = 1 := by
    simp only [normSq, y, div_pow, ← Finset.sum_div]; change normSq w / C^2 = 1; rw [hC,div_self hN.ne']
  refine ⟨y,hy,?_⟩
  have hey (i : Fin n) : (∑ j, if H.Adj i j then y j else 0) = t*y i := calc
    _ = (∑ j, if H.Adj i j then w j else 0)/C := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; by_cases h : H.Adj i j <;> simp [h,y]
    _ = _ := by rw [he]; dsimp [y]; ring
  calc
    _ = ∑ i, y i*(∑ j, if H.Adj i j then y j else 0) := by
      unfold quadForm; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; by_cases h : H.Adj i j <;> simp [h]
    _ = ∑ i, t*(y i)^2 := Finset.sum_congr rfl (fun i _ => by rw [hey]; ring)
    _ = _ := by rw [← Finset.mul_sum]; change t*normSq y = t; rw [hy,mul_one]

theorem icoSecularRows {n k : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin k) (hc : ∀ u v, G.Adj u v ↔ c u ≠ c v) {t : ℝ} (ht : 0 < t) (u : Fin n) : (∑ v, if G.Adj u v then 1/(t+(icoPart c (c v)).card) else 0) = (∑ i, ((icoPart c i).card:ℝ)/(t+(icoPart c i).card)) - 1 + t*(1/(t+(icoPart c (c u)).card)) := by
  let w (i : Fin k) : ℝ := 1/(t+(icoPart c i).card)
  have hf (i : Fin k) : (∑ v ∈ icoPart c i, w (c v)) = ((icoPart c i).card:ℝ)/(t+(icoPart c i).card) := calc
    _ = ∑ _v ∈ icoPart c i, w i := Finset.sum_congr rfl fun v hv => congrArg w (Finset.mem_filter.mp hv).2
    _ = _ := by simp [w,div_eq_mul_inv]
  have hs : (∑ v, w (c v)) = ∑ i, ((icoPart c i).card:ℝ)/(t+(icoPart c i).card) := calc
    _ = ∑ i, ∑ v ∈ icoPart c i, w (c v) := (Finset.sum_fiberwise Finset.univ c _).symm
    _ = _ := Finset.sum_congr rfl fun i _ => hf i
  have hh : (∑ v, if G.Adj u v then w (c v) else 0) + (∑ v ∈ icoPart c (c u), w (c v)) = ∑ v, w (c v) := by
    rw [icoPart, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : c u = c v <;> simp [hc,h, eq_comm (a:=c v) (b:=c u)]
  rw [hf, hs] at hh
  change (∑ v, if G.Adj u v then w (c v) else 0) = _
  have hp : 0 < t+((icoPart c (c u)).card:ℝ) := by positivity
  have ident : ((icoPart c (c u)).card:ℝ)/(t+(icoPart c (c u)).card) + t*(1/(t+(icoPart c (c u)).card)) = 1 := by field_simp; ring
  linarith

theorem icoMultipartiteCompare {n k : ℕ} (hn : 0 < n) (G H : SimpleGraph (Fin n)) (c d : Fin n → Fin k) (hc : ∀ u v, G.Adj u v ↔ c u ≠ c v) (hd : ∀ u v, H.Adj u v ↔ d u ≠ d v) (htest : ∀ t : ℝ, 0 < t → (∑ i, ((icoPart c i).card:ℝ)/(t+(icoPart c i).card)) ≤ ∑ i, ((icoPart d i).card:ℝ)/(t+(icoPart d i).card)) (hroot : ∃ t : ℝ, 0 < t ∧ (∑ i, ((icoPart d i).card:ℝ)/(t+(icoPart d i).card)) = 1) : icoRad G ≤ icoRad H := by
  obtain ⟨t,ht,he⟩ := hroot
  let w (p : Fin n → Fin k) (v : Fin n) : ℝ := 1/(t+(icoPart p (p v)).card)
  have hw (p : Fin n → Fin k) (v : Fin n) : 0 < w p v := by dsimp [w]; positivity
  have hrg (v : Fin n) : (∑ j, if G.Adj v j then w c j else 0) ≤ t*w c v := by
    dsimp [w]; rw [icoSecularRows G c hc ht]; linarith only [htest t ht,he]
  have hrh (v : Fin n) : (∑ j, if H.Adj v j then w d j else 0) = t*w d v := by
    dsimp [w]; rw [icoSecularRows H d hd ht,he]; ring
  have hbound (K : SimpleGraph (Fin n)) (p : Fin n → Fin k) (hr : ∀ v, (∑ j, if K.Adj v j then w p j else 0) ≤ t*w p v) (r : ℝ) (hr' : ∃ x, normSq x = 1 ∧ quadForm K x = r) : r ≤ t := by
    obtain ⟨x,hx,rfl⟩ := hr'; simpa [hx] using icoWeightedUpper K (w p) (hw p) hr x
  let u : Fin n := ⟨0,hn⟩
  let x (v : Fin n) : ℝ := if v = u then 1 else 0
  have hne : {r : ℝ | ∃ x, normSq x = 1 ∧ quadForm G x = r}.Nonempty := ⟨quadForm G x,x,by simp [normSq,x],rfl⟩
  exact (csSup_le hne (hbound G c hrg)).trans (le_csSup ⟨t,fun r h => hbound H d (fun v => (hrh v).le) r h⟩ (icoRowWitness hn H (w d) (hw d) hrh))
