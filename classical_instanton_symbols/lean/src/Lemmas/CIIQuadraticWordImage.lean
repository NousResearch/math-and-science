import Lemmas.CIIWordDifferential
namespace CartanClassicalInstantonSymbols
open Bicolor
variable {q : ℕ}
def ciiU (j : Fin q) : CiiBare q := (j,0)
def ciiV (j : Fin q) : CiiBare q := (j,1)
noncomputable def ciiFormalIdeal (q k : ℕ) := leftIdeal (k := k) (ciiU (q := q)) ciiV ⊔ rightIdeal (k+2) (CiiBare q)
noncomputable def ciiW2 (b d : Bool) (u v : CiiBare q) := wedgeWord ![b,d] ![u,v]
noncomputable def ciiWSwap (u v : CiiBare q) := ciiW2 true false u v + ciiW2 true false v u
lemma cii_eval_w2 (b d : Bool) (u v : CiiBare q) : ciiWordEv q 2 (ciiW2 b d u v) = ciiUncurry q (ciiColorMinor (ciiColor (ciiRow b) u) (ciiColor (ciiRow d) v)) := by
  funext z; simp [ciiW2,ciiDetWord,Matrix.det_fin_two,ciiUncurry,ciiColorMinor,mul_comm]
lemma cii_eval_wswap (u v : CiiBare q) : ciiWordEv q 2 (ciiWSwap u v) = ciiUncurry q (ciiSwap u v) := by simp [ciiWSwap,ciiSwap,cii_eval_w2,ciiRow]
lemma cii_wswap_mem (u v : CiiBare q) : ciiWSwap u v ∈ rightIdeal 2 (CiiBare q) := by
  by_cases h : u=v
  · subst v; have hm : ciiW2 true false u u ∈ rightIdeal 2 _ := Submodule.subset_span (RightGenerator.diag _ _ 0 1 rfl (by decide) rfl); exact Submodule.add_mem _ hm hm
  · have H := RightGenerator.binom ![true,false] ![u,v] 0 1 (by decide) (by decide) h
    have he : ![u,v] ∘ Equiv.swap (0:Fin 2) 1 = ![v,u] := by funext i; fin_cases i <;> simp
    rw [he] at H; exact Submodule.subset_span H
lemma cii_quad0 (c : Fin 0 → Bool) (x : Fin 0 → CiiBare q) : ciiWordEv q 2 (quadXX ciiU ciiV c x) = ciiUncurry q (ciiOmega 0 0) ∧ ciiWordEv q 2 (quadXY ciiU ciiV c x) = ciiUncurry q (ciiOmega 0 1 + ciiOmega 1 0) ∧ ciiWordEv q 2 (quadYY ciiU ciiV c x) = ciiUncurry q (ciiOmega 1 1) := by
  constructor
  · funext z; simp [quadXX,ciiDetWord,Matrix.det_fin_two,ciiUncurry,ciiOmega,ciiColorMinor,ciiRow,ciiU,ciiV,mul_comm]
  constructor
  · funext z; simp [quadXY,ciiDetWord,Matrix.det_fin_two,ciiUncurry,ciiOmega,ciiColorMinor,ciiRow,ciiU,ciiV,← Finset.sum_add_distrib,-Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  · funext z; simp [quadYY,ciiDetWord,Matrix.det_fin_two,ciiUncurry,ciiOmega,ciiColorMinor,ciiRow,ciiU,ciiV,mul_comm]
lemma cii_eval_right_mem {w : ExteriorWords 2 (CiiBare q)} (hw : RightGenerator 2 _ w) : ciiWordEv q 2 w ∈ (ciiColorSpan q).map (ciiUncurry q) := by
  let S := (ciiColorSpan q).map (ciiUncurry q)
  have hm (u v : CiiBare q) : ciiUncurry q (ciiSwap u v) ∈ S := ⟨_,Submodule.subset_span (Or.inl ⟨u,v,rfl⟩),rfl⟩
  have hpair (c : Fin 2 → Bool) (x : Fin 2 → CiiBare q) : ciiWordEv q 2 (wedgeWord c x) = ciiUncurry q (ciiColorMinor (ciiColor (ciiRow (c 0)) (x 0)) (ciiColor (ciiRow (c 1)) (x 1))) := by
    funext z; simp [ciiDetWord,Matrix.det_fin_two,ciiUncurry,ciiColorMinor,ciiRow,mul_comm]
  cases hw with
  | diag c x i j ha hc hx =>
    have hi : i=0 := Fin.ext (by omega); have hj : j=1 := Fin.ext (by omega); subst i; subst j
    rw [hpair]; apply (S.smul_mem_iff (show (2:ℂ) ≠ 0 by norm_num)).mp
    cases h0 : c 0 <;> cases h1 : c 1 <;> try exact False.elim (hc (h0.trans h1.symm))
    · convert S.neg_mem (hm (x 1) (x 1)) using 1; funext z; simp [ciiUncurry,ciiSwap,ciiColorMinor,ciiRow,hx]; ring
    · convert hm (x 1) (x 1) using 1; funext z; simp [ciiUncurry,ciiSwap,ciiColorMinor,ciiRow,hx]; ring
  | binom c x i j ha hc _ =>
    have hi : i=0 := Fin.ext (by omega); have hj : j=1 := Fin.ext (by omega); subst i; subst j
    rw [map_add,hpair,hpair]; cases h0 : c 0 <;> cases h1 : c 1 <;> try exact False.elim (hc (h0.trans h1.symm))
    · convert S.neg_mem (hm (x 0) (x 1)) using 1; funext z; simp [ciiUncurry,ciiSwap,ciiColorMinor,ciiRow]; ring
    · convert hm (x 0) (x 1) using 1; funext z; simp [ciiUncurry,ciiSwap,ciiColorMinor,ciiRow]
theorem cii_eval_quadratic (q : ℕ) : (ciiFormalIdeal q 0).map (ciiWordEv q 2) = (ciiColorSpan q).map (ciiUncurry q) := by
  apply le_antisymm
  · rw [ciiFormalIdeal,Submodule.map_sup,leftIdeal,rightIdeal,Submodule.map_span,Submodule.map_span]; apply sup_le
    · apply Submodule.span_le.mpr; rintro _ ⟨w,hw,rfl⟩; change LeftGenerator _ _ w at hw; cases hw with
      | xx c x => exact ⟨_,Submodule.subset_span (Or.inr (Or.inl rfl)),(cii_quad0 c x).1.symm⟩
      | xy c x => exact ⟨_,Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl))),(cii_quad0 c x).2.1.symm⟩
      | yy c x => exact ⟨_,Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl))),(cii_quad0 c x).2.2.symm⟩
    · apply Submodule.span_le.mpr; rintro _ ⟨_,hw,rfl⟩; exact cii_eval_right_mem hw
  · let c : Fin 0 → Bool := Fin.elim0; let x : Fin 0 → CiiBare q := Fin.elim0
    have hL : leftIdeal (k := 0) (ciiU (q := q)) ciiV ≤ ciiFormalIdeal q 0 := le_sup_left
    have hR : rightIdeal 2 (CiiBare q) ≤ ciiFormalIdeal q 0 := le_sup_right
    rw [ciiColorSpan,Submodule.map_span]; apply Submodule.span_le.mpr; rintro _ ⟨_,hg,rfl⟩; rcases hg with ⟨u,v,rfl⟩|rfl|rfl|rfl
    · exact ⟨_,hR (cii_wswap_mem u v),cii_eval_wswap u v⟩
    · exact ⟨_,hL (Submodule.subset_span (LeftGenerator.xx c x)),(cii_quad0 c x).1⟩
    · exact ⟨_,hL (Submodule.subset_span (LeftGenerator.xy c x)),(cii_quad0 c x).2.1⟩
    · exact ⟨_,hL (Submodule.subset_span (LeftGenerator.yy c x)),(cii_quad0 c x).2.2⟩
end CartanClassicalInstantonSymbols
