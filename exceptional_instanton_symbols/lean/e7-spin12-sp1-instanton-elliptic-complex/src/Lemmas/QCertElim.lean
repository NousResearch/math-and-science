import Lemmas.QCertMerge
namespace E7Spin12Sp1InstantonComplex
private abbrev K (t : IncTuple 4) := (LinearMap.proj (R:=ℂ) (φ:=fun _ : IncTuple 4 => ℂ) t).ker
private lemma space_le (rs : List QcRow) (S : Submodule ℂ (CF 4)) : qcSpace rs ≤ S ↔ ∀ r ∈ rs, qcVec r ∈ S := by simp [qcSpace,Submodule.span_le,Set.subset_def]
private lemma space_cons (r : QcRow) (rs : List QcRow) : qcSpace (r::rs) = (ℂ ∙ qcVec r) ⊔ qcSpace rs := by unfold qcSpace; rw [← Submodule.span_insert]; congr 1; ext v; simp [eq_comm]
private def cancel (p : QcRow) (t : IncTuple 4) (a : ℤ) (r : QcRow) := if qcVal r t=0 then r else qcMerge a (-(qcVal r t)) r p
private lemma cancel_val (p : QcRow) (t : IncTuple 4) (r : QcRow) : qcVec (cancel p t (qcVal p t) r) t = 0 := by
  unfold cancel; split <;> rename_i h
  · simp [qcVec,h]
  · rw [qc_merge_vec]; simp [qcVec,smul_eq_mul]; ring
private lemma mem_cancel (p : QcRow) (t : IncTuple 4) {a : ℤ} (ha : a ≠ 0) (r : QcRow) (S : Submodule ℂ (CF 4)) (hp : qcVec p ∈ S) : qcVec (cancel p t a r) ∈ S ↔ qcVec r ∈ S := by
  unfold cancel; split; rfl
  rw [qc_merge_vec,S.add_mem_iff_left (S.smul_mem _ hp),S.smul_mem_iff (by exact_mod_cast ha : (a:ℂ)≠0)]
private lemma space_mem (r : QcRow) (rs : List QcRow) (hr : r ∈ rs) : qcVec r ∈ qcSpace rs := (space_le _ _).mp le_rfl _ hr
private lemma space_step (p : QcRow) (rs : List QcRow) (t : IncTuple 4) (ha : qcVal p t ≠ 0) :
    Module.finrank ℂ (qcSpace (p::rs)) = Module.finrank ℂ (qcSpace (rs.map (cancel p t (qcVal p t)))) + 1 := by
  let rs' := rs.map (cancel p t (qcVal p t)); let S := qcSpace rs'
  have he : qcSpace (p::rs) = qcSpace (p::rs') := by
    apply le_antisymm
    · apply (space_le ..).mpr; intro r hr; rcases List.mem_cons.mp hr with rfl|hr
      · exact space_mem _ _ (by simp)
      · apply (mem_cancel p t ha r _ (space_mem _ _ (by simp))).mp; apply space_mem; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hr)
    · apply (space_le ..).mpr; intro r hr; rcases List.mem_cons.mp hr with rfl|hr
      · exact space_mem _ _ (by simp)
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr; exact (mem_cancel p t ha s _ (space_mem _ _ (by simp))).mpr (space_mem _ _ (by simp [hs]))
  have hK : S ≤ K t := by apply (space_le ..).mpr; intro r hr; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr; exact cancel_val p t s
  have hn : qcVec p ∉ S := fun h => ha (Int.cast_eq_zero.mp (hK h : (qcVal p t : ℂ) = 0))
  have hp : qcVec p ≠ 0 := by rintro h; exact hn (h ▸ S.zero_mem)
  have hd := ((Submodule.disjoint_span_singleton' hp).mpr hn).symm.eq_bot
  rw [he,space_cons]; have hh := Submodule.finrank_sup_add_finrank_inf_eq (ℂ ∙ qcVec p) S
  rw [hd] at hh; simpa [S,rs',finrank_span_singleton hp,add_comm] using hh

def qcRank? : ℕ → List QcRow → Option ℕ
  | _,[] => some 0
  | 0,_::_ => none
  | f+1,[]::rs => qcRank? f rs
  | f+1,((t,v)::ps)::rs => let p := (t,v)::ps; let a := qcVal p t; if a=0 then none else (qcRank? f (rs.map (cancel p t a))).map (·+1)
theorem qc_rank_sound (f : ℕ) (rs : List QcRow) (n : ℕ) (h : qcRank? f rs = some n) : Module.finrank ℂ (qcSpace rs) = n := by
  have hem : qcSpace [] = ⊥ := le_bot_iff.mp ((space_le ..).mpr (by simp))
  induction f generalizing rs n with
  | zero => cases rs with
    | nil => cases h; rw [hem]; simp
    | cons => contradiction
  | succ f ih => cases rs with
    | nil => cases h; rw [hem]; simp
    | cons r rs => cases r with
      | nil => change qcRank? f rs = some n at h; rw [space_cons,show qcVec [] = 0 from by ext; simp [qcVec,qcVal],Submodule.span_zero_singleton,bot_sup_eq]; exact ih rs n h
      | cons p ps => obtain ⟨t,v⟩ := p; rw [qcRank?] at h; split at h <;> rename_i ha
                     · contradiction
                     · obtain ⟨m,hm,he⟩ := Option.map_eq_some_iff.mp h; rw [← he,space_step _ _ _ ha]; exact congrArg (·+1) (ih _ m hm)
theorem qc_rank_block (d : Bool) (w : Weight) (f n : ℕ) (h : qcRank? f (qcRows d w) = some n) : Module.finrank ℂ (qBlock d w) = n := (qc_block_rows d w ▸ qc_rank_sound f _ n h)
end E7Spin12Sp1InstantonComplex
