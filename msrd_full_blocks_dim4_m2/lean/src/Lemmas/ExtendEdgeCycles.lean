import Lemmas.TripleWitness

theorem srExtendEdgeCycles {F K I : Type} [Field F] [Field K] [Algebra F K] [Nonempty I] (p : I → K) (hp : ¬SRflat F K p) (e : I → I → F) (alt : ∀ i j, e i j = -e j i) (diag : ∀ i, e i i=0) (localH : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → e i j + e j k + e k i = 0 ∨ ∃ t : F, p k = p i + (p j - p i)*algebraMap F K t) : ∃ f : I → F, ∀ i j, e i j = f j-f i := by
  classical
  have cyc : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → e i j + e j k + e k i = 0 := by
    intro i j k hij hjk hik
    rcases localH i j k hij hjk hik with H | ⟨s,hs⟩
    · exact H
    let L (n : I) := ∃ t : F, p n = p i + (p j-p i)*algebraMap F K t
    have Li : L i := ⟨0, by simp⟩
    have Lj : L j := ⟨1, by simp⟩
    have Lk : L k := ⟨s,hs⟩
    have no : ¬ ∀ n, L n := fun h => hp ⟨p i,p j-p i,h⟩
    obtain ⟨n,hn⟩ := Classical.not_forall.mp no
    have outside (a b : I) (hab : a ≠ b) (ha : L a) (hb : L b) : e a b + e b n + e n a = 0 := by
      have an : a ≠ n := fun h => hn (h ▸ ha)
      have bn : b ≠ n := fun h => hn (h ▸ hb)
      rcases localH a b n hab bn an with H | ⟨t,ht⟩
      · exact H
      obtain ⟨v,hv⟩ := ha; obtain ⟨w,hw⟩ := hb
      apply False.elim (hn _)
      exact ⟨v+(w-v)*t, by rw [ht,hw,hv,map_add,map_mul,map_sub]; ring⟩
    have H₁ := outside i j hij Li Lj
    have H₂ := outside j k hjk Lj Lk
    have H₃ := outside k i hik.symm Lk Li
    linear_combination H₁+H₂+H₃-(alt n i)-(alt n j)-(alt n k)
  let a := Classical.choice (inferInstance : Nonempty I)
  refine ⟨e a, fun i j => ?_⟩
  by_cases ai : a=i
  · subst i; simp [diag]
  by_cases aj : a=j
  · subst j; simpa [diag] using alt i a
  by_cases ij : i=j
  · subst j; simp [diag]
  linear_combination cyc a i j ai ij aj - alt j a
