import Lemmas.QcDropMinor
open private image from Lemmas.QcCert
open private entry fast_eq from Lemmas.QcPackedRank
namespace E7Su8InstantonComplex.QcPacked.Drop
open LowRankCert
private def keepMap : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun x j := if j%70 ≠ 0 then x j else 0
  map_add' x y := by funext j; by_cases h : j%70=0 <;> simp [h]
  map_smul' c x := by funext j; by_cases h : j%70=0 <;> simp [h]
private theorem clip_vec (r : Row) : vec (CubicCert.clipCode r) = keepMap (vec r) := by
  funext j; change _ = if j%70 ≠ 0 then _ else _
  induction r with
  | nil => simp [CubicCert.clipCode,val,vec]
  | cons p r ih =>
    obtain ⟨a,v⟩ := p
    by_cases h : a=j
    · subst a; by_cases hj : j%70=0 <;> simpa [CubicCert.clipCode,vec,val,hj] using congrArg (fun z : ℂ => (if j%70=0 then 0 else v : ℂ)+z) ih
    · by_cases ha : a%70=0 <;> by_cases hj : j%70=0 <;> simpa [CubicCert.clipCode,vec,val,ha,hj,h] using ih
private lemma blockdim (d : Bool) (w : QcWeight) (xs : List QcRaw) (hx : qcList (qcPack w) = xs) (hv : qcSrcOK w xs = true) : Module.finrank ℂ (qcBlock d w) = Module.finrank ℂ (space (xs.map (fast d))) := by
  let r (i : {x // x ∈ xs}) := row d i.val
  have hm := image w xs hx hv
  have he : qcCol d '' {p | qcSource p = w} = Set.range (fun i a => (CubicCert.val (r i) a : ℂ)) := by
    ext v; constructor
    · rintro ⟨p,hp,rfl⟩; have h : qcRaw p ∈ xs := by change qcRaw p ∈ {x | x ∈ xs}; rw [←hm]; exact ⟨p,hp,rfl⟩
      exact ⟨⟨qcRaw p,h⟩,(entry d p).symm⟩
    · rintro ⟨i,rfl⟩; have h := i.property; change i.val ∈ {x | x ∈ xs} at h; rw [←hm] at h; obtain ⟨p,hp,hh⟩ := h; exact ⟨p,hp,by rw [entry]; change (fun t => (CubicCert.val (row d (qcRaw p)) t : ℂ)) = _; rw [hh]⟩
  change Module.finrank ℂ (Submodule.span ℂ _) = _; rw [he,CubicCert.compressed r xs.attach (by simp)]
  have heq : xs.attach.map (fun i => CubicCert.encode (r i)) = xs.map (fast d) := by
    calc
      _ = xs.attach.map (fun i => fast d i.val) := List.map_congr_left (by intro i _; exact (fast_eq d i.val (CubicCert.pairs_eq _)).symm)
      _ = _ := by simp
  rw [heq]
def killed (m : List Row) := m.filter (fun r => (CubicCert.clipCode r).isEmpty)
private lemma rankloss (m : List Row) : Module.finrank ℂ (space (m.map CubicCert.clipCode)) + Module.finrank ℂ (space (killed m)) ≤ Module.finrank ℂ (space m) := by
  let S := space m
  have he : space (m.map CubicCert.clipCode) = S.map keepMap := by
    unfold S space; rw [Submodule.map_span]; congr 1; ext v; constructor
    · rintro ⟨_,hr,rfl⟩; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr; exact ⟨_,⟨q,hq,rfl⟩,(clip_vec q).symm⟩
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩; exact ⟨_,List.mem_map_of_mem hq,clip_vec q⟩
  have sub : space (killed m) ≤ S ⊓ keepMap.ker := by
    apply Submodule.span_le.mpr; rintro _ ⟨q,hq,rfl⟩; obtain ⟨hm,hz⟩ := List.mem_filter.mp hq
    refine ⟨Submodule.subset_span ⟨q,hm,rfl⟩,?_⟩; change keepMap (vec q) = 0
    rw [←clip_vec,List.isEmpty_iff.mp hz]; ext; simp [vec,val]
  have dim := LinearMap.finrank_range_add_finrank_ker (keepMap.domRestrict S)
  rw [LinearMap.range_domRestrict,←Submodule.finrank_map_subtype_eq S,LinearMap.ker_domRestrict,Submodule.map_comap_subtype] at dim
  have : Module.Finite ℂ ↥(S ⊓ keepMap.ker) := Submodule.finiteDimensional_of_le (show S ⊓ keepMap.ker ≤ S from inf_le_left)
  rw [he]; change _ ≤ Module.finrank ℂ S; exact (Nat.add_le_add_left (Submodule.finrank_mono sub) _).trans dim.le
theorem compare (w : QcWeight) (xs : List QcRaw) (m : List Row) (p : List (ℕ × ℕ)) (n k : ℕ) (hx : qcList (qcPack w) = xs) (hv : qcSrcOK w xs = true) (hm : xs.map (fast false) = m) (hf : Module.finrank ℂ (qcBlock false w) = n+k) (hk : rank? 1024 (killed m) = some k) (hl : rank? 1024 (minor (m.map CubicCert.clipCode) p) = some n) : Module.finrank ℂ (qcBlock true w) = n := by
  have hd : xs.map (fast true) = m.map CubicCert.clipCode := by rw [←hm,List.map_map]; rfl
  rw [blockdim _ w xs hx hv,hd]; rw [blockdim _ w xs hx hv,hm] at hf
  have h1 := rankloss m; have h2 := minor_le (m.map CubicCert.clipCode) p
  rw [table_rank hl] at h2; rw [table_rank hk,hf] at h1; omega
end E7Su8InstantonComplex.QcPacked.Drop
