import Lemmas.HighestRawPair
namespace E6InstantonComplex.HB
noncomputable section
abbrev Tr := IncTuple 3
abbrev raw (a : IX) (t : IncTuple 2) := pencilWedge 2 (highestMixedAxis a) (gradeRawPair t)
def wt (u : Tr) := highestWeight (u.1 0) + (highestWeight (u.1 1) + highestWeight (u.1 2))
lemma weight_drop (u : Tr) (i : Fin 3) : wt u = highestWeight (u.1 i) + (highestWeight ((drop u i).1 0) + highestWeight ((drop u i).1 1)) := by fin_cases i <;> unfold wt <;> first | rfl | (change _ = highestWeight (u.1 1) + (highestWeight (u.1 0) + highestWeight (u.1 2)); abel) | (change _ = highestWeight (u.1 2) + (highestWeight (u.1 0) + highestWeight (u.1 1)); abel)
lemma raw_away (a : IX) (t : IncTuple 2) (u : Tr) (h : wt u ≠ highestWeight a + (highestWeight (t.1 0) + highestWeight (t.1 1))) : coords 3 (raw a t) u = 0 := by
 rw [wedge_ax]; apply Finset.sum_eq_zero; intro i _; rw [rawPair]; split_ifs with h1 h2 <;> try simp
 exact (h (by rw [weight_drop u i,h1,h2])).elim
private lemma mono (u:Tr) : u.1 0 < u.1 1 ∧ u.1 1 < u.1 2 := ⟨u.2 (by decide),u.2 (by decide)⟩
private lemma same (u v : Tr) (i : Fin 3) (ha : v.1 i = u.1 0) (hd : drop v i = drop u 0) : v=u ∧ i=0 := by
 have h0 := congrArg (fun t : IncTuple 2 => t.1 0) hd; have h1 := congrArg (fun t : IncTuple 2 => t.1 1) hd
 obtain ⟨hu,hu'⟩ := mono u; obtain ⟨hv,hv'⟩ := mono v
 fin_cases i
 · change v.1 1 = u.1 1 at h0; change v.1 2 = u.1 2 at h1; refine ⟨Subtype.ext ?_,rfl⟩; funext j; fin_cases j <;> assumption
 · change v.1 0 = u.1 1 at h0; change v.1 1 = u.1 0 at ha; omega
 · change v.1 0 = u.1 1 at h0; change v.1 2 = u.1 0 at ha; omega
abbrev scale3 (u:Tr) := fac (u.1 0) * (fac (u.1 1) * fac (u.1 2))
lemma scale3_ne (u:Tr) : scale3 u ≠ 0 := mul_ne_zero (fac_ne _) (mul_ne_zero (fac_ne _) (fac_ne _))
theorem raw_diag (u v : Tr) : coords 3 (raw (u.1 0) (drop u 0)) v = if v=u then scale3 u else 0 := by
 rw [wedge_ax,Finset.sum_eq_single (0 : Fin 3)]
 · rw [rawPair]; by_cases h : v=u
   · subst v; simp [scale3]
   · rw [if_neg h]; by_cases ha : v.1 0 = u.1 0
     · have hd : drop v 0 ≠ drop u 0 := fun e => h (same u v 0 ha e).1
       rw [if_neg hd,mul_zero]
     · rw [if_neg ha,mul_zero,zero_mul]
 · intro i _ hi; rw [rawPair]; by_cases ha : v.1 i = u.1 0
   · have hd : drop v i ≠ drop u 0 := fun e => hi (same u v i ha e).2
     rw [if_neg hd,mul_zero]
   · rw [if_neg ha,mul_zero,zero_mul]
 · simp
end
end E6InstantonComplex.HB
