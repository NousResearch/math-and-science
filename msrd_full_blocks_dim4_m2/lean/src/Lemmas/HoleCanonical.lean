import Lemmas.HoleArcIncidence
import Lemmas.TripleWitness
open scoped Classical

theorem srHoleCanonical {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (a b : Fˣ → K) (hg : SRgood F K a b) (ha : SRflat F K a) (hb : SRflat F K b) (na : ¬ ∀ i j, a i = a j) (nb : ¬ ∀ i j, b i = b j) : ∃ (r : Fˣ) (x y : Fˣ → F), (∀ i j, x i = x j ↔ a i = a j) ∧ (∀ i j, y i = y j ↔ b i = b j) ∧ (let R := fun u : Fˣ => r*u^2; let f := fun u : Fˣ => x (R u)*(u:F)+y (R u); SRarc f ∧ ∀ i u, f u = x i*(u:F)+y i ↔ R u = i) := by
  obtain ⟨A,D,hA⟩ := ha; obtain ⟨B,E,hB⟩ := hb
  choose x hx using hA; choose y hy using hB
  let φ := algebraMap F K
  have hD : D ≠ 0 := by intro h; apply na; intro i j; simp [hx,h]
  have hE : E ≠ 0 := by intro h; apply nb; intro i j; simp [hy,h]
  let d := E/D
  have hd0 : d ≠ 0 := div_ne_zero hE hD
  let r : Fˣ := Units.mk0 (Algebra.norm F d) (Algebra.norm_ne_zero_iff.mpr hd0)
  let R (u : Fˣ) := r*u^2
  let z (u : Fˣ) := d*φ (u:F)
  let f (u : Fˣ) := x (R u)*(u:F)+y (R u)
  have hnorm : d^(Fintype.card F+1) = φ (r:F) := by
    have H := FiniteField.algebraMap_norm_eq_pow_sum F K d
    simpa [φ,r,hd,Finset.sum_range_succ,Nat.card_eq_fintype_card,add_comm] using H.symm
  have mark (u : Fˣ) : (z u)^(Fintype.card F+1) = φ (R u:F) := by
    simp only [z,mul_pow,hnorm,← map_pow,R,Units.val_mul,Units.val_pow_eq_pow_val,map_mul]
    rw [pow_succ,FiniteField.pow_card,pow_two]
  have lift (i u : Fˣ) : a i*z u+b i=A*z u+B+E*φ (x i*(u:F)+y i) := by
    rw [hx,hy]; simp only [map_add,map_mul,z,d,φ]; field_simp [hD]; ring
  have line (u : Fˣ) (m n : F) (h : f u=m*(u:F)+n) : (1:K)*(a (R u)*z u+b (R u)) = (A+D*φ m)*z u+(B+E*φ n) := by
    rw [one_mul,lift,show x (R u)*(u:F)+y (R u)=m*(u:F)+n from h]; simp only [map_add,map_mul,z,d]; field_simp [hD]; ring
  have inc (i u : Fˣ) : f u=x i*(u:F)+y i ↔ R u=i := by
    constructor
    · intro h; by_contra hn
      exact hg.1 _ _ hn (z u) (mark u) (by rw [lift,lift,show x (R u)*(u:F)+y (R u)=x i*(u:F)+y i from h])
    · intro h; simp [f,h]
  refine ⟨r,x,y,?_,?_,?_,inc⟩
  · intro i j; rw [hx,hx,add_right_inj,mul_right_inj' hD]; exact φ.injective.eq_iff.symm
  · intro i j; rw [hy,hy,add_right_inj,mul_right_inj' hE]; exact φ.injective.eq_iff.symm
  · apply srHoleArcOfIncidence r x y R (fun _ => rfl) f inc
    intro u v w huv hvw huw m n hu hv hw
    exact hg.2 _ _ _ huv hvw huw _ _ 1 (Or.inr (Or.inr one_ne_zero)) ⟨⟨z u,mark u,line u m n hu⟩,⟨z v,mark v,line v m n hv⟩,⟨z w,mark w,line w m n hw⟩⟩
