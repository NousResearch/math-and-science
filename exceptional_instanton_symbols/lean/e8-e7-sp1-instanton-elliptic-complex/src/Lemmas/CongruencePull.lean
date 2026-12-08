import Lemmas.CongruenceColumns
namespace E8E7Sp1InstantonComplex.Transport
noncomputable section
private abbrev bi (A : Alt 2) (v w : CV) : ℂ := A ![v,w]
private theorem bleft (A : Alt 2) (w : CV) : ∃ f : CV →ₗ[ℂ] ℂ, ∀ v, f v = bi A v w := by
  refine ⟨A.toMultilinearMap.toLinearMap ![w,w] 0,?_⟩
  intro v; change A (Function.update ![w,w] 0 v) = _; congr 1; funext j; fin_cases j <;> simp
private theorem bright (A : Alt 2) (v : CV) : ∃ f : CV →ₗ[ℂ] ℂ, ∀ w, f w = bi A v w := by
  refine ⟨A.toMultilinearMap.toLinearMap ![v,v] 1,?_⟩
  intro w; change A (Function.update ![v,v] 1 w) = _; congr 1; funext j; fin_cases j <;> simp
private theorem biexp (A : Alt 2) (r c : Fin 112) : bi A (columns (cb r)) (columns (cb c)) = ∑ i : Bool, ∑ j : Bool, colVal r i * bi A (cb (colIx r i)) (cb (colIx c j)) * colVal c j := by
  obtain ⟨f,h⟩ := bleft A (columns (cb c)); rw [←h,columns_basis r,map_sum]
  apply Finset.sum_congr rfl; intro i _; obtain ⟨l,hl⟩ := bright A (cb (colIx r i))
  rw [map_smul,h,smul_eq_mul,←hl,columns_basis c,map_sum,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
  rw [map_smul,hl,smul_eq_mul]; ring
private def upper (K : Fin 112 → Fin 112 → ℂ) : CF 2 := fun t => K (t.1 0) (t.1 1)
private theorem upper_eval (K : Fin 112 → Fin 112 → ℂ) (hs : ∀ i j, K i j = -K j i) (i j : Fin 112) : bi (alt 2 (upper K)) (cb i) (cb j) = K i j := by
  have inc (a b : Fin 112) (hab : a<b) : bi (alt 2 (upper K)) (cb a) (cb b) = K a b := by
    let t : IncTuple 2 := ⟨![a,b],Fin.strictMono_iff_lt_succ.mpr (by intro j; fin_cases j; exact hab)⟩
    have he : ![cb a,cb b] = cb ∘ t.val := by funext l; fin_cases l <;> rfl
    rw [bi,he,alt_apply]; rfl
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact inc i j hij
  · have hh := hs i i; have hh' : K i i = 0 := by linear_combination hh / 2
    rw [hh']; exact (alt 2 (upper K)).map_eq_zero_of_eq _ (i:=0) (j:=1) rfl (by decide)
  · have h := (alt 2 (upper K)).map_swap ![cb j,cb i] (i:=0) (j:=1) (by decide)
    have he : ![cb j,cb i] ∘ (Equiv.swap (0:Fin 2) 1) = ![cb i,cb j] := by funext l; fin_cases l <;> simp
    rw [he] at h; exact h.trans ((congrArg Neg.neg (inc j i hji)).trans (hs i j).symm)
def kForm (g : Fin 136) : CF 2 := upper (compactK g)
theorem pull_kForm (h : CompactCongruence) (g : Fin 136) (hs : ∀ i j, compactK g i j = -compactK g j i) : pull columns 2 (kForm g) = (2:ℂ) • incl (e7sp1Form g) := by
  funext t; rw [pull_apply]
  have he : (fun j => columns (cb (t.1 j))) = ![columns (cb (t.1 0)),columns (cb (t.1 1))] := by funext j; fin_cases j <;> rfl
  rw [he]; change bi (alt 2 (upper (compactK g))) _ _ = _
  rw [biexp]; simp only [upper_eval _ hs]; rw [h]; simp [incl,e7sp1Form]
end
end E8E7Sp1InstantonComplex.Transport
