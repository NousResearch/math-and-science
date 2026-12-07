import Lemmas.TripleWitness

def srOn {F K : Type} [Field F] [Field K] [Algebra F K] (x y z : K) := ∃ t : F, z=x+(y-x)*algebraMap F K t

theorem srOn_join {F K : Type} [Field F] [Field K] [Algebra F K] {x y i j k : K} (hi : srOn (F:=F) x y i) (hj : srOn (F:=F) x y j) (hk : srOn (F:=F) i j k) : srOn (F:=F) x y k := by
  obtain ⟨r,hr⟩ := hi; obtain ⟨s,hs⟩ := hj; obtain ⟨t,ht⟩ := hk
  exact ⟨r+(s-r)*t,by rw [ht,hs,hr,map_add,map_mul,map_sub]; ring⟩

theorem srWitnessTriangle {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K] (a b : Fˣ → K) (H : SRwitness F K a b) (i j k : Fˣ) (ij : i≠j) : (srOn (F:=F) (a i) (a j) (a k) ∧ srOn (F:=F) (a i) (a k) (a j)) ∨ srOn (F:=F) (b i) (b j) (b k) := by
  by_cases ik : i=k
  · subst k; exact Or.inr ⟨0,by simp⟩
  by_cases jk : j=k
  · subst k; exact Or.inr ⟨1,by simp⟩
  let e : Fin 3 ↪ Fˣ := ⟨![i,j,k], by intro u v; fin_cases u <;> fin_cases v <;> simp [ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk]⟩
  have ei : e 0=i := rfl
  have ej : e 1=j := rfl
  have ek : e 2=k := rfl
  obtain ⟨l,h⟩ := H e
  let φ := algebraMap F K
  have nz (v : Fˣ) : φ (v:F) ≠ 0 := by simp [φ]
  rcases h with ⟨r,c,_⟩|⟨u,d,_⟩
  · simp only [Fin.sum_univ_three,ei,ej,ek] at r c
    left; constructor
    · refine ⟨-((l 1:F)*(j:F))/((l 2:F)*(k:F)),?_⟩
      rw [map_div₀,map_neg,map_mul,map_mul]; field_simp [nz,φ]; linear_combination c - a i*r
    · refine ⟨-((l 2:F)*(k:F))/((l 1:F)*(j:F)),?_⟩
      rw [map_div₀,map_neg,map_mul,map_mul]; field_simp [nz,φ]; linear_combination c - a i*r
  · simp only [Fin.sum_univ_three,ei,ej,ek] at u d
    right; refine ⟨-(l 1:F)/(l 2:F),?_⟩
    rw [map_div₀,map_neg]; field_simp [nz,φ]; linear_combination d-b i*u
