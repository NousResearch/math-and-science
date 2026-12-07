import Lemmas.BlockNormChart
import Lemmas.SupportSections
import Lemmas.AnchorForms
import Lemmas.ProjectedGood

private theorem srHitBound {K P I V : Type} [Field K] [Fintype P] [AddCommGroup V] [Module K V] (L : P → V →ₗ[K] K) (S : I → K × K →ₗ[K] V) (W : Submodule K V) (uniq : ∀ w ∈ W, w ≠ 0 → ∀ p r, L p w = 0 → L r w = 0 → p = r) (diff : ∀ i j, i ≠ j → ∀ v, v ≠ 0 → S i v - S j v ∈ W ∧ S i v - S j v ≠ 0) (i j : I) (ne : i ≠ j) : (∑ p, SRhit (fun i => L p (S i (0,1))) (fun i => L p (S i (1,0))) i j) ≤ 2 := by
  classical
  let T (v : K × K) := Finset.univ.filter fun p => L p (S i v) = L p (S j v)
  have one (v : K × K) (nv : v ≠ 0) : (T v).card ≤ 1 := by
    apply Finset.card_le_one.2; intro p hp r hr
    obtain ⟨hw,nw⟩ := diff i j ne v nv
    apply uniq _ hw nw
    · rw [map_sub,sub_eq_zero]; exact (Finset.mem_filter.mp hp).2
    · rw [map_sub,sub_eq_zero]; exact (Finset.mem_filter.mp hr).2
  simp only [SRhit,Finset.sum_boole,Nat.cast_id]
  have eq : (Finset.univ.filter fun p => i ≠ j ∧ (L p (S i (0,1)) = L p (S j (0,1)) ∨ L p (S i (1,0)) = L p (S j (1,0)))) = T (0,1) ∪ T (1,0) := by ext; simp [T,ne]
  rw [eq]; exact (Finset.card_union_le ..).trans (Nat.add_le_add (one _ (by simp)) (one _ (by simp)))

theorem srProjections (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (hq : 4 ≤ Fintype.card F) (U : Fin (Fintype.card F) → Submodule F (Fin 4 → K)) (h : SRWeights F K U) : ∃ A B : Fin (Fintype.card F+1) → Fˣ → K, (∀ p, SRgood F K (A p) (B p)) ∧ ∀ i j, i ≠ j → (∑ p, SRhit (A p) (B p) i j) ≤ 2 := by
  classical
  let a : Fin (Fintype.card F) := ⟨0,by omega⟩
  let b : Fin (Fintype.card F) := ⟨1,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  obtain ⟨D,e,c,ker,sur,_,_,_,fib⟩ := srBlockNormChart F K hd U h hab
  obtain ⟨S,sec,back,ne⟩ := srSupportSections U h a D ker
  obtain ⟨L,ann,off,uniq⟩ := srAnchorForms U h hab
  let E : Fˣ ↪ Fin (Fintype.card F) := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let M (i : Fˣ) := S (e.symm i)
  let A (p : Fin (Fintype.card F+1)) (i : Fˣ) := L p (M i (0,1))
  let B (p : Fin (Fintype.card F+1)) (i : Fˣ) := L p (M i (1,0))
  refine ⟨A,B,fun p => ?_,fun i j ij => ?_⟩
  · apply srProjectedGood U h a E (fun i => (e.symm i).property) D ker sur _ (L p) (ann p) (off p)
    · intro i x
      let v := D x
      have hx : M i v = x := back (e.symm i) _ (Submodule.subset_span x.property)
      have split : v.2 • ((0,1) : K × K) + v.1 • ((1,0) : K × K) = v := by ext <;> simp
      calc
        L p x = L p (M i v) := congrArg (L p) hx.symm
        _ = L p (M i (v.2 • (0,1) + v.1 • (1,0))) := congrArg (fun w => L p (M i w)) split.symm
        _ = _ := by simp only [map_add,map_smul,smul_eq_mul,A,B,v]; ring
    · intro i z hz; apply (fib (e.symm i) z).1; simpa using hz
  · apply srHitBound L M _ uniq _ i j ij
    intro i j ij v nv
    refine ⟨?_,ne _ _ (e.symm.injective.ne ij) _ nv⟩
    rw [←ker]; change D (S _ v-S _ v)=0; rw [map_sub,sec,sec,sub_self]
