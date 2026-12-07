import Lemmas.SWBase
open scoped Classical
private theorem gPath (m : ℕ) (f : ℕ → ℝ) : (∑ a : Fin (m+1), ∑ b : Fin (m+1), if Nat.dist a.val b.val = 1 then f a.val * f b.val else 0) = 2*∑ t ∈ Finset.range m, f t * f (t+1) := by
  have hr (a b : ℕ) : (if Nat.dist a b = 1 then f a * f b else 0) = (if b=a+1 then f a * f b else 0) + (if a=b+1 then f b * f a else 0) := by
    unfold Nat.dist; split_ifs <;> first | omega | ring
  simp_rw [hr, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b : Fin (m+1) => if a.val=b.val+1 then f b.val*f a.val else 0)]
  have cal (a : Fin (m+1)) : (∑ b : Fin (m+1), if b.val=a.val+1 then f a.val * f b.val else 0) = if a.val < m then f a.val * f (a.val+1) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun b => if b=a.val+1 then f a.val * f b else 0)]
    simp
  simp_rw [cal]
  rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc,Fin.val_last,lt_irrefl,ite_false,add_zero]
  simp_rw [ite_eq_left (Fin.isLt _)]
  rw [Fin.sum_univ_eq_sum_range (fun a => f a*f (a+1))]; ring
private theorem gRot {L : ℕ} (hL : 3 ≤ L) (i j : Fin L) : (swCirc L i.val j.val = 1 ↔ j=finRotate L i ∨ j=(finRotate L).symm i) ∧ finRotate L i ≠ (finRotate L).symm i := by
  cases L with
  | zero => omega
  | succ N =>
    rw [finRotate_apply,finRotate_symm_apply]
    rw [ne_eq,Fin.ext_iff]
    simp only [Fin.ext_iff,Fin.val_add_one,Fin.coe_sub_one,Fin.val_last,Fin.val_zero,swCirc]
    have hi := i.isLt; have hj := j.isLt
    split_ifs <;> omega
private theorem gBlock {n L : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (f : Fin L → ℕ → ℝ) (i j : Fin L) : (∑ a : Fin (h i+1), ∑ b : Fin (h j+1), if G.Adj (M.coord.symm ⟨i,a⟩) (M.coord.symm ⟨j,b⟩) then f i a.val*f j b.val else 0) = (if j=i then 2*∑ t ∈ Finset.range (h i), f i t*f i (t+1) else 0) + (if swCirc L i.val j.val=1 then f i 0 * f j 0 else 0) := by
  have V (s : Σ i : Fin L, Fin (h i+1)) : (M.coord (M.coord.symm s)).2.val = s.2.val := congrArg (fun t : Σ i : Fin L, Fin (h i+1) => t.2.val) (M.coord.apply_symm_apply s)
  have adj (a : Fin (h i+1)) (b : Fin (h j+1)) := M.dist (M.coord.symm ⟨i,a⟩) (M.coord.symm ⟨j,b⟩)
  simp only [V,Equiv.apply_symm_apply] at adj
  simp_rw [← SimpleGraph.dist_eq_one_iff_adj,adj]
  by_cases he : j=i
  · subst j; simpa [swCirc] using gPath (h i) (f i)
  · have hij := Ne.symm he
    have hc : 0 < swCirc L i.val j.val := by
      have hi := i.isLt; have hj := j.isLt
      have hn : i.val ≠ j.val := fun e => hij (Fin.ext e)
      unfold swCirc; omega
    simp only [hij,he,ite_false,zero_add]
    have hh (a b : ℕ) : a+b+swCirc L i.val j.val=1 ↔ a=0 ∧ b=0 ∧ swCirc L i.val j.val=1 := by omega
    simp_rw [hh]
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero,Fin.val_succ,Nat.succ_ne_zero,false_and,true_and,ite_false,Finset.sum_const_zero,add_zero]
    rw [Fin.sum_univ_succ]; simp
private theorem gRow {L : ℕ} (hL : 3 ≤ L) (f : Fin L → ℝ) (i : Fin L) : (∑ j, if swCirc L i.val j.val=1 then f i*f j else 0) = f i * f (finRotate L i) + f i * f ((finRotate L).symm i) := by
  have hr (j : Fin L) : (if swCirc L i.val j.val=1 then f i*f j else 0) = (if j=finRotate L i then f i*f j else 0) + (if j=(finRotate L).symm i then f i*f j else 0) := by
    obtain ⟨ha,hb⟩ := gRot hL i j
    split_ifs <;> simp_all
  simp_rw [hr,Finset.sum_add_distrib]; simp

theorem swGreenModel {n L : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (z : ℝ) (hs : SpectralWegner3Sqrt2.SpectralRadiusLe G z) (f : Fin L → ℕ → ℝ) : 0 ≤ ∑ i, (f i 0 * (z*f i 0 - f ((finRotate L) i) 0 - f ((finRotate L).symm i) 0) + (z * (∑ t ∈ Finset.range (h i), f i (t+1)^2) - 2*(∑ t ∈ Finset.range (h i), f i t * f i (t+1)))) := by
  let X (s : Σ i : Fin L, Fin (h i+1)) := f s.1 s.2.val
  have hs' := hs (fun v => X (M.coord v))
  have tr (F : Fin n → ℝ) : (∑ v, F v) = ∑ i : Fin L, ∑ a : Fin (h i+1), F (M.coord.symm ⟨i,a⟩) := by rw [← Fintype.sum_sigma (fun s => F (M.coord.symm s)), M.coord.symm.sum_comp]
  have ev (s) : X (M.coord (M.coord.symm s)) = X s := congrArg X (M.coord.apply_symm_apply s)
  rw [tr (fun v => X (M.coord v)^2)] at hs'
  rw [tr (fun u => ∑ v, if G.Adj u v then X (M.coord u) * X (M.coord v) else 0)] at hs'
  simp_rw [tr (fun v => if G.Adj _ v then _ * X (M.coord v) else 0),ev] at hs'
  dsimp only [X] at hs'
  have blk (i : Fin L) : (∑ a : Fin (h i+1), ∑ j : Fin L, ∑ b : Fin (h j+1), if G.Adj (M.coord.symm ⟨i,a⟩) (M.coord.symm ⟨j,b⟩) then f i a.val * f j b.val else 0) = 2* (∑ t ∈ Finset.range (h i), f i t * f i (t+1)) + (f i 0 * f ((finRotate L) i) 0 + f i 0 * f ((finRotate L).symm i) 0) := by
    rw [Finset.sum_comm]; simp_rw [gBlock M f, Finset.sum_add_distrib]; rw [gRow M.three (fun i => f i 0)]; simp
  have nrm (i : Fin L) : (∑ a : Fin (h i+1), f i a.val ^2) = f i 0 ^2 + ∑ t ∈ Finset.range (h i), f i (t+1)^2 := by rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ, Fin.sum_univ_eq_sum_range (fun t => f i (t+1)^2)]
  simp_rw [blk,nrm] at hs'
  rw [Finset.mul_sum] at hs'
  have he := sub_nonneg.mpr hs'
  rw [← Finset.sum_sub_distrib] at he
  convert he using 1
  apply Finset.sum_congr rfl; intros; ring
