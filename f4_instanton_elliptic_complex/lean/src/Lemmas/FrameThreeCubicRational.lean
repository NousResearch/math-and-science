import Lemmas.FrameIntegerTriple
namespace F4InstantonComplex.FrameCert
def blockSq (l : List IJK) (i j : IJK) := (l.map fun k => iz3 i k * iz3 k j).sum
def blockCu (l : List IJK) (i j : IJK) := (l.map fun k => iz3 i k * blockSq l k j).sum
def BlockCubicOK (h : ℕ) := ∀ i ∈ g3 h, ∀ j ∈ g3 h, 32 * blockSq (g3 h) i j - blockCu (g3 h) i j = 192 * iz3 i j
private theorem spec (p q : IJK) (hp : tripleOK p) (hq : tripleOK q) : co3 p q = (iz3 p q : ℚ) := by
  rcases p with ⟨i,j,k⟩; rcases q with ⟨a,b,c⟩; rcases hp with ⟨ij,jk⟩; rcases hq with ⟨ab,bc⟩
  have t (P : Prop) [Decidable P] (u v : IJ) (x : u.1<u.2) (y : v.1<v.2) : (if P then coeff u v else 0) = ((if P then iz u v else 0 : ℤ) : ℚ) := by by_cases e : P <;> simp [e,iz_spec u v x y]
  simp only [iz3,co3,Int.cast_add,Int.cast_sub]
  rw [t _ _ _ jk bc,t _ _ _ (ij.trans jk) bc,t _ _ _ ij bc,t _ _ _ jk (ab.trans bc),t _ _ _ (ij.trans jk) (ab.trans bc),t _ _ _ ij (ab.trans bc),t _ _ _ jk ab,t _ _ _ (ij.trans jk) ab,t _ _ _ ij ab]
private theorem izspec (p q : IncTuple 3) : (iz3 (code3 p) (code3 q) : ℚ) = ratFrame3 p q := (spec _ _ (tripleEquiv p).property (tripleEquiv q).property).symm.trans (co3_spec p q)
private theorem zmapsum {α} (l : List α) (f : α → ℤ) : (((l.map f).sum : ℤ) : ℚ) = (l.map fun a => (f a : ℚ)).sum := (List.sum_map_hom l f (Int.castRingHom ℚ)).symm
private theorem sq (p q : IncTuple 3) (h : ℕ) (e : grade p = h) : (blockSq (g3 h) (code3 p) (code3 q) : ℚ) = ∑ k, ratFrame3 p k * ratFrame3 k q := by
  rw [blockSq,zmapsum,triple_sum]; apply Finset.sum_congr rfl; intro k _; by_cases eq : grade k=h
  · simp [eq,izspec]
  · simp [eq,rat3_cross p k (fun t => eq (t.symm.trans e))]
private theorem cu (p q : IncTuple 3) (h : ℕ) (e : grade p = h) : (blockCu (g3 h) (code3 p) (code3 q) : ℚ) = ∑ k, ratFrame3 p k * ∑ m, ratFrame3 k m * ratFrame3 m q := by
  rw [blockCu,zmapsum,triple_sum]; apply Finset.sum_congr rfl; intro k _; by_cases eq : grade k=h
  · simp [eq,izspec,sq k q h eq]
  · simp [eq,rat3_cross p k (fun t => eq (t.symm.trans e))]
private theorem memCode (p : IncTuple 3) (h : ℕ) (e : grade p = h) : code3 p ∈ g3 h := by
  have ij := (tripleEquiv p).property.1; have jk := (tripleEquiv p).property.2
  change (p.1 0 < p.1 1) at ij; change (p.1 1 < p.1 2) at jk
  simp [g3,code3,tripleList,List.mem_flatMap,pair_mem,List.mem_finRange,ij,jk]; exact (grade_code3 p).trans e
private theorem lt32 (p : IncTuple 3) : grade p < 32 := by rw [← grade_code3]; unfold triGrade code3; apply Nat.xor_lt_two_pow (n:=5); apply Nat.xor_lt_two_pow (n:=5) <;> unfold deg <;> split <;> omega; unfold deg; split <;> omega
private theorem crossSq (p q : IncTuple 3) (h : grade p ≠ grade q) : (∑ k, ratFrame3 p k * ratFrame3 k q) = 0 := by
  apply Finset.sum_eq_zero; intro k _; by_cases e : grade p=grade k
  · simp [rat3_cross k q (fun t=>h (e.trans t))]
  · simp [rat3_cross p k e]
private theorem crossCu (p q : IncTuple 3) (h : grade p ≠ grade q) : (∑ k, ratFrame3 p k * ∑ m, ratFrame3 k m * ratFrame3 m q) = 0 := by
  apply Finset.sum_eq_zero; intro k _; by_cases e : grade p = grade k
  · simp [crossSq k q (fun t=>h (e.trans t))]
  · simp [rat3_cross p k e]
attribute [local irreducible] ratFrame3
theorem rational_of_blocks (cert : ∀ h : Fin 32, BlockCubicOK h.val) (A : Matrix (IncTuple 3) (IncTuple 3) ℚ) (e : A = ratFrame3) : (32:ℚ) • (A*A) - A*(A*A) = (192:ℚ) • A := by
  ext p q
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  rw [e]
  by_cases eg : grade p = grade q
  · have hh := cert ⟨grade p,lt32 p⟩ (code3 p) (memCode p _ rfl) (code3 q) (memCode q _ eg.symm)
    have tt := congrArg (Int.cast : ℤ → ℚ) hh
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sq p q _ rfl,cu p q _ rfl,izspec] using tt
  · rw [crossSq p q eg,crossCu p q eg,rat3_cross p q eg]; ring
end F4InstantonComplex.FrameCert
