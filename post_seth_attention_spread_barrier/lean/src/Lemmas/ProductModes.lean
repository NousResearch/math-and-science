import Lemmas.Walsh
import Lemmas.BlockModes
import Lemmas.MaskedProduct
import Lemmas.TensorGram
import Lemmas.OrthogonalEnergy
noncomputable def sbLift {m : ℕ} (ψ : SBCube m → ℝ) : Matrix (SBRow m) (SBCol m) ℝ := fun u v => ψ (sbBits u v)/(12:ℝ)^m
private theorem blockExpansion (x : Bool) (u : Fin 6) (v : Fin 4) : (if x then (if sbHit u v then (-1:ℝ) else 1) else 1) = ∑ a : Fin 4, if ((x=true) ↔ a ≠ 0) then sbG a u*sbH a v else 0 := by cases x <;> fin_cases u <;> fin_cases v <;> norm_num [Fin.sum_univ_four, sbHit, sbH, sbG]
private theorem blockCols (a b : Fin 4) : (∑ v, sbH v a * sbH v b) = if a=b then 4 else 0 := by fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_four, sbH]
private def active {m : ℕ} (a : SBCol m) := Finset.univ.filter (fun j => a j ≠ 0)
private def gm {m : ℕ} (a : SBCol m) (u : SBRow m) : ℝ := ∏ j, sbG (a j) (u j)
private def hmodes {m : ℕ} (a v : SBCol m) : ℝ := ∏ j, sbH (a j) (v j)
private def gn {m : ℕ} (a : SBCol m) : ℝ := ∏ j, if a j=0 then 6 else 2
private theorem prodMass {m : ℕ} (a : SBCol m) : (3:ℝ)^(active a).card * gn a = 6^m := by
  have hact : (3:ℝ)^(active a).card = ∏ j, if a j ≠ 0 then 3 else 1 := by rw [← Finset.prod_filter]; simp [active]
  rw [hact, gn, ← Finset.prod_mul_distrib]
  have he (j) : (if a j ≠ 0 then (3:ℝ) else 1)*(if a j=0 then 6 else 2)=6 := by by_cases h : a j=0 <;> norm_num [h]
  simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
private theorem fullChar {m : ℕ} (I : Finset (Fin m)) (u : SBRow m) (v : SBCol m) : sbChar I (sbBits u v) = ∏ j, ∑ a : Fin 4, if (j∈I ↔ a≠0) then sbG a (u j)*sbH a (v j) else 0 := by
  have he (j : Fin m) : (if j ∈ I then (if sbHit (u j) (v j) then (-1:ℝ) else 1) else 1) = ∑ a : Fin 4, if (j∈I ↔ a≠0) then sbG a (u j)*sbH a (v j) else 0 := by simpa using blockExpansion (decide (j ∈ I)) (u j) (v j)
  simp_rw [← he]; rw [Finset.prod_ite_mem, Finset.univ_inter]; rfl
private theorem decompLift {m : ℕ} (ψ : SBCube m → ℝ) (hn : (∑ x, |ψ x|)=1) (u : SBRow m) (v : SBCol m) : ψ (sbBits u v) = ∑ a : SBCol m, sbCoeff ψ (active a)*gm a u*hmodes a v := by
  rw [(sb_walsh ψ hn).1]; simp_rw [fullChar]
  have H := sb_masked_product (m:=m) (fun a : Fin 4 => a ≠ 0) (fun j a => sbG a (u j)*sbH a (v j)) (sbCoeff ψ)
  simpa only [Finset.prod_mul_distrib, active, gm, hmodes, mul_assoc] using H
private theorem prodSpectral {m D : ℕ} (a : SBCol m) (c : ℝ) (hc : |c| ≤ 1/(2:ℝ)^m) (hz : (active a).card < D → c=0) : (3:ℝ)^D * 24^m * (c/12^m)^2 * gn a ≤ 1/(4:ℝ)^m := by
  have hgn : 0 ≤ gn a := Finset.prod_nonneg (fun j _ => by split <;> norm_num)
  by_cases h : (active a).card < D
  · rw [hz h]; simp
  · have h3 := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3) (le_of_not_gt h)
    have hmass := (mul_le_mul_of_nonneg_right h3 hgn).trans_eq (prodMass a)
    have hsq := sq_le_sq' (abs_le.mp hc).1 (abs_le.mp hc).2
    calc (3:ℝ)^D * 24^m * (c/12^m)^2 * gn a = ((3:ℝ)^D*gn a)*c^2 * (24^m/(12^m)^2) := by ring
         _ ≤ 6^m*(1/(2:ℝ)^m)^2*(24^m/(12^m)^2) := mul_le_mul_of_nonneg_right (mul_le_mul hmass hsq (sq_nonneg _) (by positivity)) (by positivity)
         _ = _ := by
           have hs (x : ℝ) : (x^m)^2 = (x^2)^m := by rw [← pow_mul, Nat.mul_comm, pow_mul]
           simp only [div_pow, one_pow, hs]; rw [← one_pow m (M:=ℝ), ← div_pow, ← mul_pow, ← div_pow, ← mul_pow, ← div_pow]; norm_num
theorem sb_lift_op {m D : ℕ} (ψ : SBCube m → ℝ) (hn : (∑ x, |ψ x|)=1) (hz : ∀ I : Finset (Fin m), I.card < D → sbCoeff ψ I = 0) (v : SBCol m → ℝ) : (3:ℝ)^D * 24^m * (∑ u, ((sbLift ψ).mulVec v u)^2) ≤ ∑ j, (v j)^2 := by
  classical
  let w (a : SBCol m) := ∑ j, v j * hmodes a j
  let c (a : SBCol m) := sbCoeff ψ (active a)/(12:ℝ)^m
  have hG (a b : SBCol m) : ∑ u, gm a u*gm b u = if a=b then gn a else 0 := sb_tensor_gram sbG _ sb_block_modes.2.1 a b
  have hH (j i : SBCol m) : ∑ a, hmodes a j*hmodes a i = if j=i then (4:ℝ)^m else 0 := by
    simpa only [hmodes, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using sb_tensor_gram (fun q v => sbH v q) (fun _ => 4) blockCols j i
  have hW : (∑ a, (w a)^2) = (∑ j, (v j)^2) * (4:ℝ)^m := by
    simpa only [w, ← Finset.sum_mul] using sb_orthogonal_energy (fun j a => hmodes a j) (fun _ => (4:ℝ)^m) v hH
  have hact (u : SBRow m) : (sbLift ψ).mulVec v u = ∑ a, (c a*w a)*gm a u := by
    change (∑ j, ψ (sbBits u j)/(12:ℝ)^m * v j) = _
    simp_rw [decompLift ψ hn]; simp only [Finset.sum_div, Finset.sum_mul]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
    simp only [c,w, Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
  simp_rw [hact]; rw [sb_orthogonal_energy gm gn (fun a => c a*w a) hG, Finset.mul_sum]
  calc _ ≤ ∑ a, (1/(4:ℝ)^m)*(w a)^2 := by
             apply Finset.sum_le_sum; intro a _
             have H := mul_le_mul_of_nonneg_right (prodSpectral a _ ((sb_walsh ψ hn).2 _) (hz _)) (sq_nonneg (w a))
             dsimp [c]; linarith only [H]
       _ = _ := by rw [← Finset.mul_sum, hW]; field_simp
