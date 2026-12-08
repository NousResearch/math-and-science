import Lemmas.CIIQuadraticWordImage
namespace CartanClassicalInstantonSymbols
open Bicolor
variable {q k : ℕ}
private lemma headSwap (a b : Bool) (u v : CiiBare q) (c : Fin k → Bool) (x : Fin k → CiiBare q) :
    wedgeWord (Fin.cons a (Fin.cons b c)) (Fin.cons u (Fin.cons v x)) = -wedgeWord (Fin.cons b (Fin.cons a c)) (Fin.cons v (Fin.cons u x)) := by
  have h := cii_joint_perm (Equiv.swap (0 : Fin (k+2)) 1) (Fin.cons b (Fin.cons a c)) (Fin.cons v (Fin.cons u x))
  have hc : Fin.cons b (Fin.cons a c) ∘ Equiv.swap (0 : Fin (k+2)) 1 = Fin.cons a (Fin.cons b c) := Matrix.cons_cons_comp_swap_zero_one _ _ _
  have hx : Fin.cons v (Fin.cons u x) ∘ Equiv.swap (0 : Fin (k+2)) 1 = Fin.cons u (Fin.cons v x) := Matrix.cons_cons_comp_swap_zero_one _ _ _
  simpa only [hc,hx,sgn_swap Fin.zero_ne_one,neg_one_smul] using h
lemma cii_push_pair (a b d : Bool) (u v t : CiiBare q) (c : Fin k → Bool) (x : Fin k → CiiBare q) :
    ciiPush a u (wedgeWord (Fin.cons b (Fin.cons d c)) (Fin.cons v (Fin.cons t x))) = wedgeWord (Fin.cons b (Fin.cons d (Fin.cons a c))) (Fin.cons v (Fin.cons t (Fin.cons u x))) := by
  rw [cii_push_word,headSwap a b u v]
  simpa only [map_neg,neg_neg,cii_push_word] using congrArg (fun z => -(ciiPush b v z)) (headSwap a d u t c x)
lemma cii_cons_swap_succ {T : Type*} (e : T) (x : Fin k → T) (i j : Fin k) :
    Fin.cons e x ∘ Equiv.swap i.succ j.succ = Fin.cons e (x ∘ Equiv.swap i j) := by
  funext l; cases l using Fin.cases with
  | zero => simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero i)) (Ne.symm (Fin.succ_ne_zero j))]
  | succ l =>
    by_cases h : l = i
    · subst l; simp
    by_cases h' : l = j
    · subst l; simp
    simp [Equiv.swap_apply_of_ne_of_ne h h',Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne h) (Fin.succ_injective _ |>.ne h')]
lemma cii_push_quads (b : Bool) (u : CiiBare q) (c : Fin k → Bool) (x : Fin k → CiiBare q) :
    ciiPush b u (quadXX ciiU ciiV c x) = quadXX ciiU ciiV (Fin.cons b c) (Fin.cons u x) ∧
    ciiPush b u (quadXY ciiU ciiV c x) = quadXY ciiU ciiV (Fin.cons b c) (Fin.cons u x) ∧
    ciiPush b u (quadYY ciiU ciiV c x) = quadYY ciiU ciiV (Fin.cons b c) (Fin.cons u x) := by
  simp only [quadXX,quadXY,quadYY,map_sum,map_sub,cii_push_pair,and_self]
theorem cii_push_formal (b : Bool) (u : CiiBare q) :
    (ciiFormalIdeal q k).map (ciiPush b u) ≤ ciiFormalIdeal q (k+1) := by
  rw [ciiFormalIdeal,Submodule.map_sup,leftIdeal,rightIdeal,Submodule.map_span,Submodule.map_span]; apply sup_le
  · apply Submodule.span_le.mpr; rintro _ ⟨w,hw,rfl⟩
    apply (show leftIdeal (k := k+1) (ciiU (q := q)) ciiV ≤ ciiFormalIdeal q (k+1) from le_sup_left)
    apply Submodule.subset_span
    change LeftGenerator _ _ w at hw
    cases hw with
    | xx c x => rw [(cii_push_quads b u c x).1]; exact LeftGenerator.xx _ _
    | xy c x => rw [(cii_push_quads b u c x).2.1]; exact LeftGenerator.xy _ _
    | yy c x => rw [(cii_push_quads b u c x).2.2]; exact LeftGenerator.yy _ _
  · apply Submodule.span_le.mpr; rintro _ ⟨w,hw,rfl⟩
    apply (show rightIdeal (k+3) (CiiBare q) ≤ ciiFormalIdeal q (k+1) from le_sup_right)
    apply Submodule.subset_span
    change RightGenerator _ _ w at hw
    cases hw with
    | diag c x i j ha hc hx => rw [cii_push_word]; exact RightGenerator.diag _ _ i.succ j.succ (by simpa using ha) (by simpa using hc) (by simpa using hx)
    | binom c x i j ha hc hx => rw [map_add,cii_push_word,cii_push_word,← cii_cons_swap_succ]; exact RightGenerator.binom _ _ i.succ j.succ (by simpa using ha) (by simpa using hc) (by simpa using hx)
end CartanClassicalInstantonSymbols
