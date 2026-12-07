import Lemmas.CoarseScores
import Lemmas.CliqueBox
open scoped Classical
noncomputable section
private def nice {n k} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (f : Fin k → Fin n) : Prop := (∀ i, f i ∈ S) ∧ ∀ i j, i ≠ j → G.Adj (f i) (f j)
private theorem nice_cons {n k} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) (f : Fin k → Fin n) : nice G S (Fin.cons v f) ↔ v ∈ S ∧ nice G (S.filter (G.Adj v)) f := by
  have neq (i : Fin k) : (0 : Fin (k+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  have symm (i : Fin k) : G.Adj (f i) v ↔ G.Adj v (f i) := G.adj_comm _ _
  simp [nice, Fin.forall_fin_succ,neq,symm,forall_and]; tauto
private theorem countNice {n} (G : SimpleGraph (Fin n)) (k : ℕ) (S : Finset (Fin n)) : icoCliqueRec G k S = ∑ f : Fin k → Fin n, if nice G S f then 1 else 0 := by
  induction k generalizing S with
  | zero => simp [icoCliqueRec,nice]
  | succ k ih =>
    let e := Fin.consEquiv fun _ : Fin (k+1) => Fin n
    rw [icoCliqueRec, ← Fintype.sum_equiv e (fun p => if nice G S (e p) then (1:ℕ) else 0) _ (fun _ => rfl),Fintype.sum_prod_type]
    simp only [e,show ∀ p : Fin n × (Fin k → Fin n), Fin.consEquiv (fun _ : Fin (k+1) => Fin n) p = Fin.cons p.1 p.2 from fun p => rfl,nice_cons]
    calc
      _ = ∑ v : Fin n, if v ∈ S then icoCliqueRec G k (S.filter (G.Adj v)) else 0 := by simp
      _ = _ := by apply Finset.sum_congr rfl; intro v _; by_cases hv : v ∈ S <;> simp [hv,ih]
private theorem weightDom {n} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (a : ℝ) (ha : 0 ≤ a) (hh : ∀ i, x i ≤ a) (k) (S : Finset (Fin n)) : icoWeightClique G x k S ≤ a^k * icoCliqueRec G k S := by
  induction k generalizing S with
  | zero => simp [icoWeightClique,icoCliqueRec]
  | succ k ih =>
    simp only [icoWeightClique,icoCliqueRec,Nat.cast_sum,Finset.mul_sum]; apply Finset.sum_le_sum; intro i hi
    calc
      _ ≤ x i * (a^k * (icoCliqueRec G k (S.filter (G.Adj i)):ℝ)) := mul_le_mul_of_nonneg_left (ih _) (hx i)
      _ ≤ a * (a^k * (icoCliqueRec G k (S.filter (G.Adj i)):ℝ)) := mul_le_mul_of_nonneg_right (hh i) (by positivity)
      _ = _ := by ring

theorem icoSparseWeightedFour (ε : ℝ) (hε : 0 < ε) : icoEv (fun n => ∀ (G : SimpleGraph (Fin n)) (x : Fin n → ℝ), icoFree G → (∀ v, 0 ≤ x v ∧ (n:ℝ)*x v ≤ 2) → icoWeightClique G x 4 Finset.univ ≤ ε) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (66 / (ε/16)^81)
  refine ⟨N+1, fun n hn G x hg hx => ?_⟩
  have n0 : 0 < n := by omega
  have np : 0 < (n:ℝ) := by exact_mod_cast n0
  have ep : 0 < (ε/16)^81 := by positivity
  have hnn : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have small : 66/(n:ℝ) < (ε/16)^81 := (div_lt_iff₀ np).2 (by simpa [mul_comm] using (div_lt_iff₀ ep).1 (lt_of_lt_of_le hN hnn))
  have hc := icoBoxBound n0 G hg
  let k := icoCliqueRec G 4 Finset.univ
  have keq : k = (Finset.univ.filter (fun f : Fin 4 → Fin n => ∀ i j, i ≠ j → G.Adj (f i) (f j))).card := by simp [k,countNice,nice]
  change ((↑((Finset.univ.filter (fun f : Fin 4 → Fin n => ∀ i j, i ≠ j → G.Adj (f i) (f j))).card):ℝ)/(n:ℝ)^4)^81 ≤ 66/(n:ℝ) at hc
  rw [← keq] at hc
  have dens := lt_of_pow_lt_pow_left₀ 81 (show 0 ≤ ε/16 by positivity) (lt_of_le_of_lt hc small)
  have dom := weightDom G x (fun i => (hx i).1) (2/(n:ℝ)) (by positivity) (fun i => (le_div_iff₀ np).2 (by simpa [mul_comm] using (hx i).2)) 4 Finset.univ
  change _ ≤ (2/(n:ℝ))^4*(k:ℝ) at dom
  apply dom.trans; rw [div_pow]; linarith [show (2:ℝ)^4 / (n:ℝ)^4 * (k:ℝ) = 16*((k:ℝ)/(n:ℝ)^4) by ring]
