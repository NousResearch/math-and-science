import Lemmas.CentralPlanes
import Lemmas.AxisCokernel
namespace E8So16InstantonComplex.Central
open private axisWedge_apply all_nonzero from Lemmas.AxisCokernel
noncomputable section
set_option maxRecDepth 10000
abbrev D := rowFilter (notDeleted (k:=4) true)
abbrev Lost := I ⊓ LinearMap.ker D
lemma support_I {u : Space} (hu : u ∈ I) (t : IncTuple 4) (h : ¬ Centered t) : u t = 0 := by obtain ⟨v,_,rfl⟩ := hu; simp [Filter,rowFilter,h]
lemma origin_seed (j) : OnOrigin (seed j) := by
  intro t h; simp only [seed,Filter,rowFilter,LinearMap.coe_mk,AddHom.coe_mk]; split_ifs
  · change cwedge 3 (axis 0) _ _ = 0; rw [axisWedge_apply,ite_eq_right h]
  · rfl
lemma seed_mem (j) : seed j ∈ I := by rw [show I = _ from projected_columns 2 (quarticKeep false W)]; exact Submodule.subset_span ⟨_,rfl⟩
lemma kerD {u : Space} : u ∈ LinearMap.ker D ↔ OnOrigin u := by
  constructor
  · intro h t ht; have e := congrFun (LinearMap.mem_ker.mp h) t; simpa [D,rowFilter,notDeleted,all_nonzero,ht] using e
  · intro h; apply LinearMap.mem_ker.mpr; funext t; by_cases e : t.val 0 = 0 <;> simp [D,rowFilter,notDeleted,all_nonzero,e]; exact h t e
lemma lost_map : Lost.map (P 0) = Sector 0 := by
  apply le_antisymm (Submodule.map_mono inf_le_left) _; change Sector 0 ≤ Lost.map (P 0); rw [sector_seeds]; apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩; exact Submodule.mem_map_of_mem ⟨seed_mem j,kerD.mpr (origin_seed j)⟩
lemma ch0 (m : A) : ch 0 m = 1 := by unfold ch chiZ; simp [symParity,symSgn]
lemma lost_inj : Function.Injective ((P 0).domRestrict Lost) := by
  apply (injective_iff_map_eq_zero _).mpr; intro x h; apply Subtype.ext; funext t
  obtain ⟨hI,hD⟩ := x.property; have ho := kerD.mp hD
  by_cases ht : Centered t
  · by_cases h0 : t.val 0 = 0
    · have e := anchored_avg 0 x.val ho ⟨t,h0⟩ ht; change P 0 x.val = 0 at h; have ev : P 0 x.val t = 0 := congrFun h t
      change P 0 x.val t = (128:ℂ)⁻¹ * (∑ i, ch 0 (t.val i)) * x.val t at e
      rw [ev] at e; simp only [ch0,Fin.sum_univ_four] at e; change x.val t = 0; linear_combination -32 * e
    · exact ho t h0
  · exact support_I hI t ht
lemma deleted_space : I.map D = (splitIdeal 4).map (rowFilter (quarticKeep true W)) := by
  rw [← Submodule.map_comp]; congr 1; apply LinearMap.ext; intro u; funext t
  have hf : notDeleted false t := Or.inl rfl
  by_cases h : notDeleted true t <;> by_cases q : ∀ i, mass t i = (W i).val <;> simp [Filter,D,rowFilter,quarticKeep,h,q,hf]
lemma deletion_loss : qRank true (deletedDecode8 4793490) + Module.finrank ℂ (Sector 0) = qRank false W := by
  have d : deletedDecode8 4793490 = W := by decide +kernel
  rw [d,literal_action.1]; have he := (D.domRestrict I).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq I,Submodule.map_comap_subtype,deleted_space] at he
  have hz := LinearMap.finrank_range_of_inj lost_inj; rw [LinearMap.range_domRestrict,lost_map] at hz
  rw [hz]; exact (congrArg (· + Module.finrank ℂ Lost) (quartic_rank_filtered true W)).trans he
end
end E8So16InstantonComplex.Central
