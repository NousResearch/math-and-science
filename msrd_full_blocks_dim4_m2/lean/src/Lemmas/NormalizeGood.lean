import Lemmas.HolePairBudget

theorem srNormalizeGood {F K : Type} [Field F] [Fintype F] [Field K] [Algebra F K] (a b : Fˣ → K) (hg : SRgood F K a b) (u v : K) (hv : v ≠ 0) (x : Fˣ → F) (hx : ∀ i, a i=u+v*algebraMap F K (x i)) : SRgood F K (fun i => algebraMap F K (x i)) (fun i => b i/v) := by
  let M (i:Fˣ) (z:K) := z^(Fintype.card F+1)=algebraMap F K (i:F)
  let X (i:Fˣ) := algebraMap F K (x i)
  have E (i:Fˣ) (z:K) : a i*z+b i=u*z+v*(X i*z+b i/v) := by rw [hx]; dsimp [X]; field_simp; ring
  constructor
  · intro i j ij z hz H
    exact hg.1 i j ij z hz (by rw [E,E,show X i*z+b i/v=X j*z+b j/v from H])
  · intro i j k ij jk ik m n w hn ⟨hi,hj,hk⟩
    have nv : w*u+v*m ≠ 0 ∨ v*n ≠ 0 ∨ w ≠ 0 := by
      by_contra! h
      rcases h with ⟨hm,hn',rfl⟩; simp [hv] at hm hn'; tauto
    apply hg.2 i j k ij jk ik (w*u+v*m) (v*n) w nv
    have tr (s:Fˣ) (h : ∃ z, M s z ∧ w*(X s*z+b s/v)=m*z+n) : ∃ z, M s z ∧ w*(a s*z+b s)=(w*u+v*m)*z+v*n := by
      obtain ⟨z,hz,H⟩ := h; exact ⟨z,hz,by rw [E]; linear_combination v*H⟩
    exact ⟨tr _ hi,tr _ hj,tr _ hk⟩
