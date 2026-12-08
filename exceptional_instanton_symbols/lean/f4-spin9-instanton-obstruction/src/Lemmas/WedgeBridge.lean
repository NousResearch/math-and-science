import Lemmas.SpinModel
namespace F4Spin9InstantonObstruction
namespace WT
abbrev I := Fin 16
abbrev J := Fin 36
abbrev T := I × I × I
def key (t : IncTuple 3) : T := (t.1 0,t.1 1,t.1 2)
def raw (entry : J → I → I → ℤ) (t : T) (u : I) (g : J) : ℤ :=
  (if t.1 = u then entry g t.2.1 t.2.2 else 0) - (if t.2.1 = u then entry g t.1 t.2.2 else 0) + (if t.2.2 = u then entry g t.1 t.2.1 else 0)
def literal (g : J) (r c : I) : ℤ := let ab := pairs36.getD g.val (0,1); ∑ k : I, gamma9 ab.1 r k * gamma9 ab.2 k c
lemma spin_cast (g : J) (r c : I) : spin9Entry g r c = (literal g r c : ℝ) := by rfl
lemma coeff (t : IncTuple 3) (u : I) (g : J) : (wedge1 (EuclideanSpace.single u 1) (spin9Form g)) t = (raw literal (key t) u g : ℝ) := by
  change (∑ j : Fin 3, ((-1 : ℝ) ^ j.val) * (EuclideanSpace.single u (1:ℝ) : V) (t.1 j) * spin9Entry g (t.1 (j.succAbove 0)) (t.1 (j.succAbove 1))) = _
  rw [Fin.sum_univ_three]
  change ((-1:ℝ)^0 * _ * spin9Entry g (t.1 1) (t.1 2) + (-1)^1 * _ * spin9Entry g (t.1 0) (t.1 2) + (-1)^2 * _ * spin9Entry g (t.1 0) (t.1 1)) = _
  by_cases h0 : t.1 0 = u <;> by_cases h1 : t.1 1 = u <;> by_cases h2 : t.1 2 = u <;> simp [PiLp.single_apply,spin_cast,raw,key,h0,h1,h2] <;> ring
lemma key_inj : Function.Injective key := by
 intro a b h; apply Subtype.ext; funext i
 have h0 := congrArg Prod.fst h
 have h1 := congrArg (fun z : T => z.2.1) h
 have h2 := congrArg (fun z : T => z.2.2) h
 fin_cases i <;> assumption
lemma conclude (cert : ∀ t : IncTuple 3, ∃ (a : J → ℤ) (u : J → I), ∀ s : IncTuple 3, (∑ g, a g * raw literal (key s) (u g) g) = if key s = key t then 72 else 0) : W3 = ⊤ := by
 classical
 apply top_unique
 rw [← (EuclideanSpace.basisFun (IncTuple 3) ℝ).toBasis.span_eq]
 apply Submodule.span_le.mpr
 rintro _ ⟨t,rfl⟩
 obtain ⟨a,u,ha⟩ := cert t
 have hmem : ∑ g, (a g : ℝ) • wedge1 (EuclideanSpace.single (u g) 1) (spin9Form g) ∈ W3 :=
   Submodule.sum_mem _ (fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,_, Submodule.subset_span ⟨g,rfl⟩,rfl⟩))
 have hid : (∑ g, (a g : ℝ) • wedge1 (EuclideanSpace.single (u g) 1) (spin9Form g)) = (72 : ℝ) • (EuclideanSpace.basisFun (IncTuple 3) ℝ t) := by
   ext s
   simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul,coeff,EuclideanSpace.basisFun_apply,PiLp.single_apply]
   have h := congrArg (Int.cast : ℤ → ℝ) (ha s)
   push_cast at h
   simpa [key_inj.eq_iff] using h
 rw [hid] at hmem
 simpa [← smul_assoc] using W3.smul_mem (72:ℝ)⁻¹ hmem
end WT
end F4Spin9InstantonObstruction
