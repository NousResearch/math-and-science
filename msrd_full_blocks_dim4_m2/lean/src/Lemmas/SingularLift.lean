import Lemmas.RankLift
import Lemmas.NullGraph
import Lemmas.NormSliceFiber
open scoped Classical

theorem srSingularLift (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (x : Fˣ → F) (p : Fˣ → K) (hx : Function.Injective x) (hp : ¬SRflat F K p) (ht : SRpotential F K x p) : ∃ A B C D E : F, A ≠ 0 ∧ B^2-4*A*C ≠ 0 ∧ (∀ z : F, A*z^2+B*z+C ≠ 0) ∧ ∀ r : Fˣ, x r ^2 + D*x r+E = (r : F)*(A*x r^2+B*x r+C) := by
  classical
  obtain ⟨t,H⟩ := srSingularCombinations F K hd x p hx ht
  let X := Fintype.linearCombination F (srLiftX x)
  let Y := Fintype.linearCombination F (srLiftY x t p)
  let Z := Fintype.linearCombination F (srLiftZ p)
  obtain ⟨⟨f,hf⟩,Yfac⟩ := srNullGraph X Y Z H
  have Fp (i : Fˣ) : f (srLiftX x i) = srLiftZ p i := by simpa [X,Z,Fintype.linearCombination_apply_single] using hf (Pi.single i 1)
  have sur := srRankLift F K x p hp f Fp
  obtain ⟨g,hg⟩ := Yfac sur
  have Gp (i : Fˣ) : g (srLiftX x i) = srLiftY x t p i := by simpa [X,Y,Fintype.linearCombination_apply_single] using hg (Pi.single i 1)
  let φ := algebraMap F K
  let b (i : Fin 3) := f (Pi.single i 1)
  let m (i j : Fin 3) := g (Pi.single j 1) i
  have P (i : Fˣ) : p i=b 1+φ (i:F)*(b 0+φ (x i)*b 2) := by
    have E := Fp i; rw [srThreeMap f] at E
    simp [srLiftX,srLiftZ,Algebra.smul_def,b,φ] at E ⊢; field_simp at E; linear_combination -E
  have nz : b 2 ≠ 0 := by intro e; apply hp; exact ⟨b 1,b 0,fun i => ⟨(i:F),by rw [P,e]; ring⟩⟩
  have non (z : F) : b 0+b 2*φ z ≠ 0 := by
    intro eq; apply hp; refine ⟨b 1,b 2,fun i => ⟨(i:F)*(x i-z),?_⟩⟩
    rw [P,map_mul,map_sub]; change _ = _+b 2*(φ (i:F)*(φ (x i)-φ z)); linear_combination φ (i:F)*eq
  obtain ⟨A,B,C,nA,disc,anis,poly⟩ := srNormSliceFiber F K hd (b 0) (b 2) non nz
  have Eall (s : Fin 3 → F) : dotProduct s (g s)=Algebra.norm F (f s) := by
    obtain ⟨u,eu⟩ := sur s
    change X u=s at eu
    rw [←eu,hg,hf]; exact H u
  have norm (z : F) : m 0 0+z*m 0 2+z*(m 2 0+z*m 2 2)= A*z^2+B*z+C := by
    have E := Eall ![1,0,z]; rw [srThreeMap g,srThreeMap f] at E
    simp [dotProduct,Fin.sum_univ_three,Algebra.smul_def] at E
    rw [←poly]; change _ = Algebra.norm F (b 0 + b 2 * φ z); rw [mul_comm (b 2)]; exact E
  refine ⟨A,B,C,-m 2 1,-m 0 1,nA,disc,anis,fun i => ?_⟩
  have h0 := congrFun (Gp i) 0; have h2 := congrFun (Gp i) 2
  rw [srThreeMap g] at h0 h2
  simp [srLiftX,srLiftY] at h0 h2
  change m 0 0+(i:F)⁻¹*m 0 1+x i*m 0 2 = _ at h0
  change m 2 0+(i:F)⁻¹*m 2 1+x i*m 2 2 = _ at h2
  rw [←norm (x i)]
  have comb : m 0 0+x i*m 0 2+x i*(m 2 0+x i*m 2 2) = (i:F)⁻¹*(x i^2-m 2 1*x i-m 0 1) := by linear_combination h0+(x i)*h2
  rw [comb]; field_simp; ring
