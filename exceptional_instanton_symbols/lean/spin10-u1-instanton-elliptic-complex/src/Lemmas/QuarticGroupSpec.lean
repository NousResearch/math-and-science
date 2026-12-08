import Lemmas.WalshQuarticNumeric

namespace Spin10InstantonComplex.WQ

private theorem mem_pairs' (p : slot × slot) : p ∈ pairs ↔ p.1 < p.2 := by
  rcases p with ⟨a,b⟩; simp [pairs,List.mem_product]

private theorem weights_spec' (v j : ℕ) : (v,j) ∈ weights ↔ j < dGens.length ∧ weightBase dGens[j]! = v := by
  rw [weights_ok]
  constructor
  · intro hm
    obtain ⟨_,hj,he⟩ := List.mem_zipIdx hm
    have hj' : j < dGens.length := by simpa using hj
    exact ⟨hj', by simpa [getElem!_pos dGens j hj'] using he.symm⟩
  · rintro ⟨hj,hv⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨j,by simpa using hj,?_⟩
    simpa [getElem!_pos dGens j hj] using hv

private theorem gen_rep' (z : SG) : ∃ j : ℕ, (weightBase z,j) ∈ weights ∧ dGens[j]! = z := by
  have hall : ∀ x : SG, x ∈ dGens := by decide +kernel
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem (hall z)
  have he' : dGens[j]! = z := by simpa [getElem!_pos dGens j hj] using he
  exact ⟨j,(weights_spec' _ _).mpr ⟨hj,congrArg weightBase he'⟩,he'⟩

private theorem lookup_spec' (w : ℕ) (p : slot × slot) : p ∈ (get w pt).map dec ↔ p.1 < p.2 ∧ wt p = w := by
  rw [pt_ok,get_spec,List.mem_filter,mem_pairs']; simp

theorem mem_groups_iff (w : ℕ) (g : tailIdx 2) : g ∈ groups w ↔ g.1 < g.2.1 ∧ weightTail 2 g = w := by
  rcases g with ⟨a,b,z⟩
  constructor
  · intro hmem
    obtain ⟨⟨v,j⟩,hv,hm⟩ := List.mem_flatMap.mp hmem
    dsimp only at hm
    split at hm
    next hle =>
      obtain ⟨⟨a',b'⟩,hk,he⟩ := List.mem_map.mp hm
      change (a',b',dGens[j]!) = (a,b,z) at he
      cases he
      obtain ⟨hab,he⟩ := (lookup_spec' _ _).mp hk
      have hg := ((weights_spec' _ _).mp hv).2
      refine ⟨hab,?_⟩
      change weightSlot a + (weightSlot b + weightBase dGens[j]!) = w
      change weightSlot a + weightSlot b = w-v at he
      omega
    next => contradiction
  · rintro ⟨hab,he⟩
    obtain ⟨j,hj,hz⟩ := gen_rep' z
    apply List.mem_flatMap.mpr
    refine ⟨(weightBase z,j),hj,?_⟩
    change weightSlot a + (weightSlot b + weightBase z) = w at he
    dsimp only
    rw [ite_eq_left (show weightBase z ≤ w by omega)]
    apply List.mem_map.mpr
    exact ⟨(a,b),(lookup_spec' _ _).mpr ⟨hab,by change weightSlot a + weightSlot b = w-weightBase z; omega⟩,congrArg (fun q : SG => ((a,b,q) : tailIdx 2)) hz⟩

private theorem slice_spec' (j w : ℕ) : w ∈ slice j ↔ ∃ p ∈ pairWeights, ∃ v ∈ gWeights, p+v = w ∧ w/4096 = j := by
  rw [slice,List.mem_eraseDups,List.mem_flatMap]
  constructor
  · rintro ⟨p,hp,hm⟩
    obtain ⟨v,hv,he⟩ := List.mem_filterMap.mp hm
    split at he
    next hj => cases he; exact ⟨p,hp,v,hv,rfl,hj⟩
    next => contradiction
  · rintro ⟨p,hp,v,hv,rfl,hj⟩
    exact ⟨p,hp,List.mem_filterMap.mpr ⟨v,hv,by simp [hj]⟩⟩

private theorem pw_spec' (n : ℕ) : n ∈ pairWeights ↔ ∃ p ∈ pairs, wt p = n := by
  rw [pairWeights_ok,List.mem_eraseDups,List.mem_map]

private theorem gw_spec' (n : ℕ) : n ∈ gWeights ↔ ∃ z : SG, weightBase z = n := by
  simp only [gWeights_ok,List.mem_eraseDups,List.unzip_eq_map,List.mem_map]
  constructor
  · rintro ⟨⟨v,j⟩,h,rfl⟩
    exact ⟨_,((weights_spec' _ _).mp h).2⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨j,hj,_⟩ := gen_rep' g
    exact ⟨(_,j),hj,rfl⟩

private theorem cut_ok' : pairWeights.all (fun p => gWeights.all fun v => decide ((p+v)/4096 ∈ cuts)) = true := by decide +kernel

theorem asc_weight_mem (g : tailIdx 2) (h : g.1 < g.2.1) : weightTail 2 g ∈ keys := by
  rcases g with ⟨a,b,z⟩
  let p := wt (a,b)
  let v := weightBase z
  have hp : p ∈ pairWeights := (pw_spec' _).mpr ⟨(a,b),(mem_pairs' _).mpr h,rfl⟩
  have hv : v ∈ gWeights := (gw_spec' _).mpr ⟨z,rfl⟩
  have hc := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp cut_ok' p hp) v hv)
  have he : weightTail 2 (a,b,z) = p+v := (Nat.add_assoc ..).symm
  rw [he]
  exact List.mem_flatMap.mpr ⟨_,hc,(slice_spec' _ _).mpr ⟨p,hp,v,hv,rfl,rfl⟩⟩

theorem key_has_col {w : ℕ} (hw : w ∈ keys) : ∃ g : tailIdx 2, weightTail 2 g = w := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hw
  obtain ⟨p,hp,v,hv,he,_⟩ := (slice_spec' _ _).mp hj
  obtain ⟨q,_,hq⟩ := (pw_spec' _).mp hp
  obtain ⟨z,hz⟩ := (gw_spec' _).mp hv
  refine ⟨(q.1,q.2,z),?_⟩
  change weightSlot q.1 + (weightSlot q.2 + weightBase z) = w
  change weightSlot q.1 + weightSlot q.2 = p at hq
  omega

private theorem erase_nodup' (l : List Nat) : l.eraseDups.Nodup := by
  have loop (xs acc : List Nat) (h : acc.Nodup) : (List.eraseDupsBy.loop (· == ·) xs acc).Nodup := by
    induction xs generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop] using h
    | cons a xs ih =>
      rw [List.eraseDupsBy.loop]; split <;> apply ih
      · exact h
      · simp_all; grind
  exact loop _ [] (by simp)

theorem keys_nodup : keys.Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun j _ => erase_nodup' _,?_⟩
  have hc : cuts.Nodup := by decide
  apply hc.imp
  intro a b hab x hx y hy he
  subst y
  obtain ⟨_,_,_,_,_,hxa⟩ := (slice_spec' _ _).mp hx
  obtain ⟨_,_,_,_,_,hxb⟩ := (slice_spec' _ _).mp hy
  exact hab (hxa.symm.trans hxb)

end Spin10InstantonComplex.WQ
