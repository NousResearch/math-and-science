import Lemmas.RepairLossBound
import Lemmas.JoinFree
import Lemmas.FiniteRayleigh
open SpectralTuranIcosahedron
open scoped Classical
noncomputable section

theorem icoRepairLossWeight {n : ℕ} (L : SimpleGraph (Fin n)) (Z : Finset (Fin n)) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hs : ∀ i j, L.Adj i j → i ∈ Z ∧ j ∈ Z) (hw : ∀ i ∈ Z, x i ≤ 26/25) (hd : (∑ i ∈ Z, (Z.filter (L.Adj i)).card) ≤ 4*Z.card) : quadForm L x ≤ (26/25)^2*(4*Z.card) := by
  have row i : (∑ j, if L.Adj i j then x i*x j else 0) ≤ if i ∈ Z then (26/25)^2*((Z.filter (L.Adj i)).card : ℝ) else 0 := by
    by_cases hi : i ∈ Z
    · rw [ite_eq_left hi,← Finset.sum_filter]
      have eq : Finset.univ.filter (L.Adj i) = Z.filter (L.Adj i) := by ext j; simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact ⟨fun h => ⟨(hs _ _ h).2,h⟩,And.right⟩
      rw [eq]
      calc _ ≤ ∑ j ∈ Z.filter (L.Adj i), (26/25:ℝ)^2 := Finset.sum_le_sum (fun j hj => by rw [pow_two]; exact mul_le_mul (hw i hi) (hw j (Finset.mem_filter.mp hj).1) (hx j) (by norm_num))
           _ = _ := by simp [mul_comm]
    · have hnot (j) : ¬L.Adj i j := fun h => hi (hs _ _ h).1
      simp [hi,hnot]
  have t := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  change quadForm L x ≤ _ at t
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.mul_sum] at t
  exact t.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity))

theorem icoRepairAddedWeight {n : ℕ} (G : SimpleGraph (Fin n)) (P : Fin n → Fin 5) (p q : Fin n) (hpq : p ≠ q) (h0 : ∀ i, P i = 0 ↔ i = p) (h1 : ∀ i, P i = 1 ↔ i = q) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (hw : ∀ i, i ≠ p → i ≠ q → 24/25 ≤ x i) (hp : 73/50 ≤ x p) (hq : 73/50 ≤ x q) (hno : ¬G.Adj p q) : let Z := icoRepairZ G p q; let A (i j : Fin n) := if P i ≠ P j ∧ ¬G.Adj i j then x i*x j else 0; 2*(x p*x q + 2*(73/50)*(24/25)*Z.card) ≤ ∑ i, ∑ j, A i j := by
  let Z := icoRepairZ G p q
  let A (i j : Fin n) := if P i ≠ P j ∧ ¬G.Adj i j then x i*x j else 0
  let m : ℝ := (73/50)*(24/25)
  let W (i j : Fin n) : ℝ := (if i=p then (if j=q then x p*x q else 0) + (if j∈Z then m else 0) else 0) + (if i=q then (if j∈Z then m else 0) else 0)
  have hz {i} (hi : i ∈ Z) : i ≠ p ∧ i ≠ q ∧ ¬G.Adj p i ∧ ¬G.Adj q i := (Finset.mem_filter.mp hi).2
  have zp : p ∉ Z := fun h => (hz h).1 rfl
  have zq : q ∉ Z := fun h => (hz h).2.1 rfl
  have root (r : Fin n) (hr : r = p ∨ r = q) {i} (hi : i ∈ Z) : P r ≠ P i ∧ ¬G.Adj r i ∧ m ≤ x r*x i := by
    obtain ⟨hip,hiq,hpi,hqi⟩ := hz hi
    rcases hr with h | h <;> subst r
    · exact ⟨fun h => hip ((h0 i).mp (h.symm.trans ((h0 p).mpr rfl))),hpi,mul_le_mul hp (hw i hip hiq) (by norm_num) (hx p).le⟩
    · exact ⟨fun h => hiq ((h1 i).mp (h.symm.trans ((h1 q).mpr rfl))),hqi,mul_le_mul hq (hw i hip hiq) (by norm_num) (hx q).le⟩
  have cpq : P p ≠ P q := by rw [(h0 p).mpr rfl,(h1 q).mpr rfl]; decide
  have posA (i j) : 0 ≤ A i j := by dsimp [A]; split <;> first | exact (mul_pos (hx _) (hx _)).le | rfl
  have symA (i j) : A j i = A i j := by apply ite_congr; exact propext (and_congr ne_comm (not_congr (G.adj_comm j i))); exact fun _ => mul_comm ..; exact fun _ => rfl
  have zero (i j) (hi : i ≠ p) (hi' : i ≠ q) : W i j = 0 := by simp [W,hi,hi']
  have wb (i j) : W i j ≤ A i j := by
    by_cases hi : i = p
    · subst i; by_cases hj : j = q
      · subst j; simp [W,A,hpq,zq,cpq,hno]
      · by_cases hzj : j ∈ Z
        · obtain ⟨hc,he,h⟩ := root p (Or.inl rfl) hzj
          simpa [W,A,hpq,hj,hzj,hc,he] using h
        · simpa [W,hpq,hj,hzj] using posA p j
    by_cases hi' : i = q
    · subst i; by_cases hzj : j ∈ Z
      · obtain ⟨hc,he,h⟩ := root q (Or.inr rfl) hzj
        simpa [W,A,hpq.symm,hzj,hc,he] using h
      · simpa [W,hpq.symm,hzj] using posA q j
    · rw [zero i j hi hi']; exact posA i j
  have rev (i j) (h : W i j ≠ 0) : W j i = 0 := by
    by_cases hzj : j ∈ Z
    · exact zero j i (hz hzj).1 (hz hzj).2.1
    by_cases hj : j = q
    · subst j; by_cases hi : i = p
      · subst i; simp [W,hpq.symm,zp]
      · simp [W,hi,zq] at h
    · simp [W,hj,hzj] at h
  have each (i j) : W i j + W j i ≤ A i j := by
    by_cases h : W i j = 0
    · simpa only [h,zero_add,symA i j] using (show 0 + W j i ≤ A j i from by simpa using wb j i)
    · simpa only [rev i j h,add_zero] using wb i j
  have wt : (∑ i, ∑ j, W i j) = x p*x q + 2*m*Z.card := by
    simp [W,Finset.sum_add_distrib,Finset.sum_ite_irrel]; ring
  have wc : (∑ i, ∑ j, W j i) = ∑ i, ∑ j, W i j := Finset.sum_comm
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => each i j))
  simp only [Finset.sum_add_distrib,wc,wt] at h
  change 2*(x p*x q + 2*(73/50)*(24/25)*Z.card) ≤ ∑ i, ∑ j, A i j
  dsimp [m] at h; linarith
