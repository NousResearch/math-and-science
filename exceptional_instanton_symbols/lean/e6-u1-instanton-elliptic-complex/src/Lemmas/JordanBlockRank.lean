import Lemmas.AlbertCoordinateMaps
namespace E6InstantonComplex
noncomputable section
def coordL : (Fin 27 → ℝ) →ₗ[ℝ] AC where
  toFun u := unpackA (toAlbert27 u)
  map_add' u v := by ext <;> simp [unpackA,toAlbert27,mul_add]
  map_smul' r u := by ext <;> simp [unpackA,toAlbert27] <;> ring
lemma basisA_extL (f : AC →ₗ[ℝ] ℝ) (hf : ∀ i, f (unpackA (basisA i)) = 0) : ∀ x, f x = 0 := by
  intro x
  obtain ⟨u, hu⟩ := coord27_surj (packA x)
  have he : u = ∑ i, u i • (Pi.single i (1:ℝ) : Fin 27 → ℝ) := by ext j; simp [Pi.single_apply, Finset.sum_apply]
  have hx : x = coordL u := congrArg unpackA hu.symm
  rw [hx, he, map_sum, map_sum]
  simp only [map_smul, show ∀ i : Fin 27, coordL (Pi.single i 1) = unpackA (basisA i) from fun _ => rfl, hf, smul_zero, Finset.sum_const_zero]
private lemma odot_self_nonneg (x : Octonion) : 0 ≤ odot x x := by exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
private lemma odot_self_zero {x : Octonion} (hx : odot x x = 0) : x = 0 := by
  funext i
  have hh : x i * x i ≤ odot x x := Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  change x i = 0
  nlinarith
lemma jinner_posdef {A : Albert} (h : jinner A A = 0) : A = albertZero := by
  rcases A with ⟨a,b,c,x,y,z⟩
  simp only [jinner, jtrace,jmul] at h
  have hx := odot_self_nonneg x
  have hy := odot_self_nonneg y
  have hz := odot_self_nonneg z
  have ha : a = 0 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c]
  have hb : b = 0 := by nlinarith [sq_nonneg b,sq_nonneg c]
  have hc : c = 0 := by nlinarith [sq_nonneg c]
  have hx' : odot x x = 0 := by nlinarith
  have hy' : odot y y = 0 := by nlinarith
  have hz' : odot z z = 0 := by nlinarith
  simp [albertZero,ha,hb,hc,odot_self_zero hx',odot_self_zero hy',odot_self_zero hz']
lemma basisA_detect (A : Albert) (h : ∀ i, jinner A (basisA i) = 0) : A = albertZero := by
  apply jinner_posdef
  exact basisA_extL (innerL A) (fun i => (jinner_comm _ _).trans (h i)) (unpackA A)
lemma jordanMap_inj : Function.Injective jordanMap := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  have h (i j : Fin 27) : jinner (jmul (packA u) (basisA i)) (basisA j) = 0 := by
    rw [←iJordan_mixed]; exact congrArg (fun w : Form 2 => w (mixedPair i j)) hu
  have hfull (j : Fin 27) : ∀ x, ((innerL (basisA j)).comp (prodL (packA u))) x = 0 := by
    apply basisA_extL
    intro i
    change jinner (jmul (basisA i) (packA u)) (basisA j) = 0
    rw [jprod_comm]; exact h i j
  have H := basisA_detect (packA u) fun j => by
    have hh := hfull j (unpackA albertOne)
    change jinner (jmul albertOne (packA u)) (basisA j) = 0 at hh
    rwa [jprod_comm,jmul_one] at hh
  exact congrArg unpackA H
lemma jordan_block_range : jordanBlock = (jordanMap.domRestrict traceAC.ker).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w ⟨A,hA,rfl⟩
    exact ⟨⟨unpackA A,hA⟩,rfl⟩
  · rintro w ⟨u,rfl⟩
    apply Submodule.subset_span
    exact ⟨packA u.val,u.property,rfl⟩
theorem jordanBlockRank : Module.finrank ℝ jordanBlock = 26 := by
  have hh : Function.Injective (jordanMap.domRestrict traceAC.ker) := fun _ _ h => Subtype.ext (jordanMap_inj h)
  rw [jordan_block_range, LinearMap.finrank_range_of_inj hh]
  have ht : traceAC.range = ⊤ := LinearMap.range_eq_top.mpr (fun z => ⟨(z,0,0,0,0,0),by simp [traceAC]⟩)
  have hi := traceAC.finrank_range_add_finrank_ker
  rw [ht] at hi
  norm_num [AC,Module.finrank_prod] at hi
  omega
end
end E6InstantonComplex
