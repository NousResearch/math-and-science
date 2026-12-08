import Lemmas.CentralCharacters
namespace E8So16InstantonComplex.Central
noncomputable section
set_option maxRecDepth 10000
def P (c : A) : Space →ₗ[ℂ] Space := (128 : ℂ)⁻¹ • ∑ m, ch c m • T m
lemma P_apply (c u) : P c u = (128 : ℂ)⁻¹ • ∑ m, ch c m • T m u := by simp only [P,LinearMap.smul_apply,LinearMap.sum_apply]
lemma cover (u : Space) : ∑ c, P c u = u := by
  simp only [P_apply,← Finset.smul_sum]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul,ch_sum]; simp [ite_smul,smul_smul]; exact T_zero u
lemma eigen (c m : A) (u : Space) : T m (P c u) = ch c m • P c u := by
  simp only [P_apply,map_smul,map_sum,T_add]
  rw [smul_comm (ch c m) (128:ℂ)⁻¹]; apply congrArg ((128:ℂ)⁻¹ • ·)
  rw [Finset.smul_sum]; simp only [smul_smul]
  calc
    _ = ∑ n, ch c (xorIdx m n) • T (xorIdx m (xorIdx m n)) u := (Equiv.sum_comp (xorPerm m) (fun n => ch c n • T (xorIdx m n) u)).symm
    _ = _ := by simp only [xorIdx_twice,ch_add]
lemma pure (c d : A) (u : Space) : P c (P d u) = if c=d then P d u else 0 := by
  rw [P_apply]; simp_rw [eigen,smul_smul]; rw [← Finset.sum_smul,ch_orth]; split <;> simp [smul_smul]
lemma stay (c : A) {u : Space} (hu : u ∈ I) : P c u ∈ I := by rw [P_apply]; apply I.smul_mem; apply I.sum_mem; intro m _; apply I.smul_mem; exact stable m ▸ Submodule.mem_map_of_mem hu
abbrev Sector (c : A) := I.map (P c)
theorem fourier_rank : qRank false W = ∑ c : A, Module.finrank ℂ (Sector c) := by
  refine literal_action.1.trans ?_
  let f : I →ₗ[ℂ] ((c : A) → Sector c) := { toFun := fun u c => ⟨P c u.val,⟨_,u.property,rfl⟩⟩, map_add' := by intro x y; funext c; apply Subtype.ext; exact map_add (P c) x.val y.val, map_smul' := by intro a x; funext c; apply Subtype.ext; exact map_smul (P c) a x.val }
  have hf : Function.Bijective f := by
    constructor
    · intro u v h; apply Subtype.ext; rw [← cover u.val,← cover v.val]; exact Finset.sum_congr rfl fun c _ => congrArg Subtype.val (congrFun h c)
    · intro v; have hm (c) : (v c).val ∈ I := by obtain ⟨x,hx,e⟩ := (v c).property; rw [← e]; exact stay c hx
      refine ⟨⟨∑ c, (v c).val, I.sum_mem fun c _ => hm c⟩,?_⟩; funext c; apply Subtype.ext
      change P c (∑ d, (v d).val) = (v c).val
      have he (d) : P c (v d).val = if c=d then (v d).val else 0 := by obtain ⟨x,_,e⟩ := (v d).property; rw [← e]; exact pure c d x
      simp [map_sum,he]
  exact (LinearEquiv.ofBijective f hf).finrank_eq.trans (Module.finrank_pi_fintype ℂ)
end
end E8So16InstantonComplex.Central
