import Lemmas.QuarticSumBits
namespace E7Spin12Sp1InstantonComplex.QuarticSumBits
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
def digit (w : Weight) (u : Fin 7) := ((w u+4).toNat/2)
def decode (n : ℕ) (u : Fin 7) : ℤ := 2*(↑((n/coeff u)%5):ℤ)-4
attribute [local irreducible] vecWt genWt srcWt ws
private theorem digit_src (w : Weight) (hw : w ∈ ws) (u : Fin 7) : digit w u < 5 ∧ w u = 2*(digit w u:ℤ)-4 := by
  have hw' : ∃ p : QIx, srcWt p = w := by simpa only [ws, Finset.mem_image,Finset.mem_univ,true_and] using hw
  obtain ⟨p,rfl⟩ := hw'
  have v : ∀ (i : Fin 64) (a : Fin 7), vecWt i a = -1 ∨ vecWt i a = 1 := by decide +kernel
  have t : ∀ (i : Fin 69) (a : Fin 7), genWt i a = -2 ∨ genWt i a = 0 ∨ genWt i a = 2 := by decide +kernel
  simp only [digit, srcWt,Pi.add_apply]; rcases v (p.1.val 0) u with h|h <;> rcases v (p.1.val 1) u with j|j <;> rcases t p.2 u with g|g|g <;> simp [h,j,g]
private theorem expan (w : Weight) : encode w = digit w 0 + 5*digit w 1 + 25*digit w 2 + 125*digit w 3 + 625*digit w 4 + 3125*digit w 5 + 15625*digit w 6 := by
  unfold encode code; rw [Fin.sum_univ_seven]; change digit w 0*1 + digit w 1*5 + digit w 2*25 + digit w 3*125 + digit w 4*625 + digit w 5*3125 + digit w 6*15625 = _; omega
private theorem recover (w : Weight) (hw : w ∈ ws) : decode (encode w) = w ∧ encode w < 78125 := by
  have h := fun u => digit_src w hw u
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6
  rw [expan]; constructor
  · funext i; fin_cases i <;> unfold decode <;> norm_num [coeff] <;> omega
  · omega
def indices := (List.range 78125).filter support.testBit
def word (i : ℕ) := List.ofFn (decode i)
private theorem index_mem (n : ℕ) : n ∈ indices ↔ ∃ w ∈ ws, encode w = n := by
  simp only [indices,List.mem_filter,List.mem_range,support_spec,and_iff_right_iff_imp]; rintro ⟨w,hw,rfl⟩; exact (recover w hw).2
private theorem words_nd : (indices.map word).Nodup := by
  apply List.Nodup.map_on _ (List.nodup_range.filter _); intro a ha b hb he
  obtain ⟨w,hw,rfl⟩ := (index_mem a).mp ha; obtain ⟨v,hv,rfl⟩ := (index_mem b).mp hb
  have h := List.ofFn_injective he; change decode (encode w) = decode (encode v) at h
  rw [(recover w hw).1,(recover v hv).1] at h; rw [h]
private theorem qc_nd : qcWeights.Nodup := Std.TreeSet.distinct_toList.imp (fun h e => h (by simp [e]))
attribute [local irreducible] qcWeights indices
theorem words_perm : (indices.map word).Perm qcWeights := by
  apply (List.perm_ext_iff_of_nodup words_nd qc_nd).mpr
  intro x; rw [List.mem_map,qc_mem_weights]
  constructor
  · rintro ⟨i,hi,rfl⟩; obtain ⟨w,hw,rfl⟩ := (index_mem i).mp hi; exact ⟨w,hw,congrArg List.ofFn (recover w hw).1.symm⟩
  · rintro ⟨w,hw,rfl⟩; exact ⟨encode w,(index_mem _).mpr ⟨w,hw,rfl⟩,congrArg List.ofFn (recover w hw).1⟩
end E7Spin12Sp1InstantonComplex.QuarticSumBits
