import Lemmas.ExtendEdgeCycles
import Lemmas.WeightedCycle

def SRpotential (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K] (x : Fˣ → F) (p : Fˣ → K) : Prop := ∃ t : Fˣ → F, ∀ i j, i ≠ j →
  let c := fun (k : Fˣ) => (↑(k⁻¹) : F)
  let d := x j - x i
  algebraMap F K (t j-t i) = algebraMap F K (c i*c j/d)*(p j-p i)^(Fintype.card F+1) - algebraMap F K (d*(c i+c j))

theorem srSlopeCocycle (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (x : Fˣ → F) (p : Fˣ → K) (hx : Function.Injective x) (hp : ¬SRflat F K p) (hw : SRwitness F K (fun i => algebraMap F K (x i)) p) : SRpotential F K x p := by
  classical
  let φ := algebraMap F K
  let σ := FiniteField.frobeniusAlgHom F K
  let N := Algebra.norm F (S := K)
  let X (i : Fˣ) := φ (x i)
  let r (i : Fˣ) := φ (i:F)
  let E (i j : Fˣ) := ((i:F)⁻¹*(j:F)⁻¹/(x j-x i))*N (p j-p i) - (x j-x i)*((i:F)⁻¹+(j:F)⁻¹)
  have norm (z : K) : φ (N z) = z^(Fintype.card F+1) := by simpa [N,φ,hd,Finset.sum_range_succ, Nat.card_eq_fintype_card, add_comm] using FiniteField.algebraMap_norm_eq_pow_sum F K z
  have powN (z : K) : z^(Fintype.card F+1)=z*σ z := by rw [pow_succ]; exact mul_comm _ _
  have mapped (i j : Fˣ) : φ (E i j) = srEdgePolynomial (X i) (X j) (r i)⁻¹ (r j)⁻¹ (p i) (p j) (σ (p i)) (σ (p j)) := by
    simp only [E,map_sub,map_mul,map_add,map_div₀,map_inv₀,norm,powN,srEdgePolynomial,X,r]; ring
  have alt (i j : Fˣ) : E i j = -E j i := by
    apply φ.injective; rw [map_neg,mapped,mapped]; unfold srEdgePolynomial
    rw [show X i-X j=-(X j-X i) by ring, div_neg]; ring
  have diag (i : Fˣ) : E i i=0 := by simp [E]
  have nx {i j : Fˣ} (ne : i ≠ j) : X i-X j ≠ 0 := sub_ne_zero.mpr (fun h => ne (hx (φ.injective h)))
  have nr (i : Fˣ) : r i ≠ 0 := by simp [r,φ]
  have loc (i j k : Fˣ) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) : E i j + E j k + E k i=0 ∨ ∃ t : F, p k=p i+(p j-p i)*φ t := by
    let e : Fin 3 ↪ Fˣ := ⟨![i,j,k], by intro m n; fin_cases m <;> fin_cases n <;> simp [ij,jk,ik,Ne.symm ij,Ne.symm jk,Ne.symm ik]⟩
    have e0 : e 0 = i := rfl
    have e1 : e 1 = j := rfl
    have e2 : e 2 = k := rfl
    obtain ⟨l,H⟩ := hw e
    let G (u : Fin 3) : K := φ (l u:F)
    have nG (u : Fin 3) : G u ≠ 0 := by simp [G,φ]
    have fixed (v : F) : σ (algebraMap F K v) = algebraMap F K v := σ.commutes v
    rcases H with ⟨S,C,W⟩|⟨U,D,_⟩
    · left
      apply φ.injective; rw [map_add,map_add,map_zero,mapped,mapped,mapped]
      apply srWeightedCycle _ _ _ _ _ _ (G 0) (G 1) (G 2) _ _ _ _ _ _ (nx ij.symm) (nx jk.symm) (nx ik) (nr i) (nr j) (nr k) (nG 2)
      · simpa only [Fin.sum_univ_three,e0,e1,e2,G,r,φ] using S
      · simpa only [Fin.sum_univ_three,e0,e1,e2,G,r,X,φ] using C
      · simpa only [Fin.sum_univ_three,e0,e1,e2,powN,map_add,map_mul,fixed,G,X,r,φ] using W
    · right
      refine ⟨-(l 1:F)/(l 2:F), ?_⟩
      change (∑ u, G u) = 0 at U
      change (∑ u, G u*p (e u)) = 0 at D
      simp only [Fin.sum_univ_three] at U D
      change G 0*p i+G 1*p j+G 2*p k=0 at D
      rw [map_div₀,map_neg]; change p k=p i+(p j-p i)*(-G 1/G 2)
      field_simp [nG]; linear_combination D-(p i)*U
  obtain ⟨t,ht⟩ := srExtendEdgeCycles p hp E alt diag loc
  refine ⟨t,fun i j _ => ?_⟩
  rw [←ht i j]; change φ (E i j)=_
  simp only [E,map_sub,map_mul,norm,Units.val_inv_eq_inv_val,map_inv₀,map_add,map_div₀,φ]
