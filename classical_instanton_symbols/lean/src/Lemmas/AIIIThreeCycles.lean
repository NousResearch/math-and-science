import Lemmas.AIII2Witnesses
namespace CartanClassicalInstantonSymbols
noncomputable def aiiiF3 {q} (j : Fin q) : Fin 5 → Alt (Fin 3 × Fin q × Fin 2) 3 :=
  let t (r : Fin 3) (a : Fin 2) := aiiiCoord r j a
  let w (a b : Fin 3 × Fin q × Fin 2 → ℝ) := wedge1 (t 0 1) (wedge1 a (covec b))
  ![w (t 1 0) (t 2 0), w (t 1 0) (t 2 1), w (t 1 1) (t 2 0), w (t 1 1) (t 2 1), w (t 1 0) (t 1 1)]
theorem wedge_four_apply {ι : Type*} [Fintype ι] (ξ : ι → ℝ) (w : Alt ι 3) (v : Fin 4 → ι → ℝ) : wedge1 ξ w v = dotProduct ξ (v 0)*w ![v 1,v 2,v 3] - dotProduct ξ (v 1)*w ![v 0,v 2,v 3] + dotProduct ξ (v 2)*w ![v 0,v 1,v 3] - dotProduct ξ (v 3)*w ![v 0,v 1,v 2] := by
  rw [wedge_insert_apply, Fin.sum_univ_four]
  have e0 : (v ∘ (0:Fin 4).succAbove) = ![v 1,v 2,v 3] := by funext i; fin_cases i <;> rfl
  have e1 : (v ∘ (1:Fin 4).succAbove) = ![v 0,v 2,v 3] := by funext i; fin_cases i <;> rfl
  have e2 : (v ∘ (2:Fin 4).succAbove) = ![v 0,v 1,v 3] := by funext i; fin_cases i <;> rfl
  have e3 : (v ∘ (3:Fin 4).succAbove) = ![v 0,v 1,v 2] := by funext i; fin_cases i <;> rfl
  rw [e0,e1,e2,e3]; norm_num; ring
set_option maxHeartbeats 6000000 in
theorem aiii_three_cycles {q : ℕ} (j : Fin q) (i : Fin 5) : wedge1 (aiiiCoord (0:Fin 3) j 0) (aiiiF3 j i) ∈ I4 (K_AIII 3 q) := by
  let a := aiiiCoord (0:Fin 3) j 0
  let b := aiiiCoord (0:Fin 3) j 1
  let x := aiiiCoord (1:Fin 3) j 0
  let y := aiiiCoord (1:Fin 3) j 1
  let z := aiiiCoord (2:Fin 3) j 0
  let t := aiiiCoord (2:Fin 3) j 1
  let L := wedge1 a (covec b) + wedge1 x (covec y) + wedge1 z (covec t)
  have hL : L ∈ K_AIII 3 q := by
    have H := aiii_column_generator 3 q j
    rw [Fin.sum_univ_three] at H; exact H
  let W (s u : Fin 3 × Fin q × Fin 2 → ℝ) := wedge1 s (wedge1 u L)
  have hw (s u) : W s u ∈ I4 (K_AIII 3 q) := Submodule.subset_span ⟨s,_,Submodule.subset_span ⟨u,_,hL,rfl⟩,rfl⟩
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl
  all_goals change wedge1 a _ ∈ _
  case inl =>
    change wedge1 a (wedge1 b (wedge1 x (covec z))) ∈ _
    convert hw x z using 1
    ext v; simp [W,L,map_add,wedge_four_apply,wedge_triple_apply]; ring
  case inr.inl =>
    change wedge1 a (wedge1 b (wedge1 x (covec t))) ∈ _
    convert hw x t using 1
    ext v; simp [W,L,map_add,wedge_four_apply,wedge_triple_apply]; ring
  case inr.inr.inl =>
    change wedge1 a (wedge1 b (wedge1 y (covec z))) ∈ _
    convert hw y z using 1
    ext v; simp [W,L,map_add,wedge_four_apply,wedge_triple_apply]; ring
  case inr.inr.inr.inl =>
    change wedge1 a (wedge1 b (wedge1 y (covec t))) ∈ _
    convert hw y t using 1
    ext v; simp [W,L,map_add,wedge_four_apply,wedge_triple_apply]; ring
  case inr.inr.inr.inr =>
    change wedge1 a (wedge1 b (wedge1 x (covec y))) ∈ _
    apply ((I4 (K_AIII 3 q)).smul_mem_iff (show (2:ℝ) ≠ 0 by norm_num)).mp
    convert (I4 (K_AIII 3 q)).sub_mem ((I4 _).add_mem (hw a b) (hw x y)) (hw z t) using 1
    ext v; simp [W,L,map_add,wedge_four_apply,wedge_triple_apply]; ring
end CartanClassicalInstantonSymbols
