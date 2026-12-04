import Lemmas.DiagonalSampleModel
import Lemmas.FrameThreeCubicRational
import Lemmas.DiagonalPencilSupport
namespace F4InstantonComplex.FrameCert.Diag
private theorem ispec (p q : IJK) (hp : tripleOK p) (hq : tripleOK q) : co3 p q = (iz3 p q : ℚ) := by
  rcases p with ⟨i,j,k⟩; rcases q with ⟨a,b,c⟩; rcases hp with ⟨ij,jk⟩; rcases hq with ⟨ab,bc⟩
  have t (P : Prop) [Decidable P] (u v : IJ) (x : u.1<u.2) (y : v.1<v.2) : (if P then coeff u v else 0) = ((if P then iz u v else 0 : ℤ) : ℚ) := by by_cases e : P <;> simp [e,iz_spec u v x y]
  simp only [iz3,co3,Int.cast_add,Int.cast_sub]
  rw [t _ _ _ jk bc,t _ _ _ (ij.trans jk) bc,t _ _ _ ij bc,t _ _ _ jk (ab.trans bc),t _ _ _ (ij.trans jk) (ab.trans bc),t _ _ _ ij (ab.trans bc),t _ _ _ jk ab,t _ _ _ (ij.trans jk) ab,t _ _ _ ij ab]
private theorem izq (p q : IncTuple 3) : (iz3 (code3 p) (code3 q) : ℚ) = ratFrame3 p q := (ispec _ _ (tripleEquiv p).property (tripleEquiv q).property).symm.trans (co3_spec p q)
private theorem castsum {α} (l : List α) (f : α → ℤ) : (((l.map f).sum : ℤ) : ℚ) = (l.map fun a => (f a : ℚ)).sum := (List.sum_map_hom l f (Int.castRingHom ℚ)).symm
private theorem sq (p q : IncTuple 3) (h : ℕ) (e : grade p = h) : (blockSq (g3 h) (code3 p) (code3 q) : ℚ) = ∑ k, ratFrame3 p k * ratFrame3 k q := by
  rw [blockSq,castsum,triple_sum]; apply Finset.sum_congr rfl; intro k _; by_cases eq : grade k=h
  · simp [eq,izq]
  · simp [eq,rat3_cross p k (fun t => eq (t.symm.trans e))]
attribute [local irreducible] frame3 ratFrame3
private theorem sqr (p q : IncTuple 3) : tripleScale p * frame3 (frame3 (formUnit q)) p = (∑ k, ((ratFrame3 p k * ratFrame3 k q:ℚ):ℝ)) * tripleScale q := by
  rw [grade_entry_sum frame3 (frame3 (formUnit q)) p,Finset.mul_sum,Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _
  push_cast
  calc
    _ = (tripleScale p * frame3 (formUnit k) p) * frame3 (formUnit q) k := by ring
    _ = _ := by rw [frame3_rat_entry]; linear_combination (ratFrame3 p k : ℝ) * frame3_rat_entry k q
private theorem code_eq (p q : IncTuple 3) : code3 p = code3 q ↔ p=q := ⟨fun h => tripleEquiv.injective (Subtype.ext h),fun h => h ▸ rfl⟩
theorem R_entry (h : ℕ) (u v : IncTuple 3) (hu : grade u = h) : tripleScale u * comp3 (formUnit v) u = (R h (code3 u) (code3 v) : ℝ) * tripleScale v := by
  classical
  have hz : (iz3 (code3 u) (code3 v) : ℝ) = (ratFrame3 u v : ℝ) := by exact_mod_cast izq u v
  have hs : (blockSq (g3 h) (code3 u) (code3 v) : ℝ) = ∑ k, ((ratFrame3 u k * ratFrame3 k v : ℚ):ℝ) := by exact_mod_cast sq u v h hu
  change tripleScale u * ((192:ℝ) * formUnit v u - 32 * frame3 (formUnit v) u + frame3 (frame3 (formUnit v)) u) = (( (if code3 u = code3 v then 192 else 0) - 32 * iz3 (code3 u) (code3 v) + blockSq (g3 h) (code3 u) (code3 v) : ℤ) : ℝ) * tripleScale v
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,hz,hs,formUnit_apply,code_eq]
  have a := frame3_rat_entry u v; have b := sqr u v
  by_cases e : u=v <;> simp [e] at * <;> linear_combination b - 32*a
end F4InstantonComplex.FrameCert.Diag
