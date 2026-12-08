import Lemmas.CIIWordRightFactor
namespace CartanClassicalInstantonSymbols
open Bicolor
variable {k q : ℕ}
private lemma stripLeft {w : ExteriorWords (k+3) (CiiBare q)} (hw : LeftGenerator (k := k+1) ciiU ciiV w) : ∃ b u z, LeftGenerator (k := k) ciiU ciiV z ∧ ciiPush b u z = w := by
  cases hw with
  | xx c x =>
    cases c using Fin.consCases with | cons a c =>
    cases x using Fin.consCases with | cons t x =>
    exact ⟨a,t,_,LeftGenerator.xx c x,(cii_push_quads a t c x).1⟩
  | xy c x =>
    cases c using Fin.consCases with | cons a c =>
    cases x using Fin.consCases with | cons t x =>
    exact ⟨a,t,_,LeftGenerator.xy c x,(cii_push_quads a t c x).2.1⟩
  | yy c x =>
    cases c using Fin.consCases with | cons a c =>
    cases x using Fin.consCases with | cons t x =>
    exact ⟨a,t,_,LeftGenerator.yy c x,(cii_push_quads a t c x).2.2⟩
theorem cii_eval_formal_succ (q k : ℕ) :
    (ciiFormalIdeal q (k+1)).map (ciiWordEv q (k+3)) = Submodule.map₂ (ciiWedgeE q (k+2)) (ciiOnes q) ((ciiFormalIdeal q k).map (ciiWordEv q (k+2))) := by
  let S := (ciiFormalIdeal q (k+1)).map (ciiWordEv q (k+3))
  let P := Submodule.map₂ (ciiWedgeE q (k+2)) (ciiOnes q) ((ciiFormalIdeal q k).map (ciiWordEv q (k+2)))
  have intoP (b : Bool) (u : CiiBare q) (z : ExteriorWords (k+2) (CiiBare q)) (hz : z ∈ ciiFormalIdeal q k) : ciiWordEv q (k+3) (ciiPush b u z) ∈ P := by
    rw [cii_eval_push]; apply Submodule.apply_mem_map₂; exact Submodule.subset_span ⟨_,u,rfl⟩; exact ⟨z,hz,rfl⟩
  apply le_antisymm
  · rw [ciiFormalIdeal,Submodule.map_sup,leftIdeal,rightIdeal,Submodule.map_span,Submodule.map_span]; apply sup_le
    · apply Submodule.span_le.mpr; rintro _ ⟨w,hw,rfl⟩
      obtain ⟨b,u,z,hz,rfl⟩ := stripLeft (k := k) hw
      apply intoP; apply (show leftIdeal (k := k) (ciiU (q := q)) ciiV ≤ ciiFormalIdeal q k from le_sup_left); exact Submodule.subset_span hz
    · apply Submodule.span_le.mpr; rintro _ ⟨w,hw,rfl⟩
      obtain ⟨b,u,z,hz,rfl⟩ := cii_strip_right (k := k) hw
      apply intoP; apply (show rightIdeal (k+2) (CiiBare q) ≤ ciiFormalIdeal q k from le_sup_right); exact Submodule.subset_span hz
  · apply Submodule.map₂_le.mpr; rintro f hf _ ⟨z,hz,rfl⟩
    suffices h : ciiOnes q ≤ S.comap ((ciiWedgeE q (k+2)).flip (ciiWordEv q (k+2) z)) from h hf
    apply Submodule.span_le.mpr; rintro _ ⟨r,u,rfl⟩
    obtain ⟨b,rfl⟩ : ∃ b, ciiRow b = r := by fin_cases r; exact ⟨true,rfl⟩; exact ⟨false,rfl⟩
    exact ⟨ciiPush b u z,cii_push_formal b u ⟨z,hz,rfl⟩,cii_eval_push b u z⟩
theorem cii_eval_higher (q : ℕ) : (ciiFormalIdeal q 1).map (ciiWordEv q 3) = ciiCubicIdeal q ∧ (ciiFormalIdeal q 2).map (ciiWordEv q 4) = ciiQuarticIdeal q := by
  have h : (ciiFormalIdeal q 1).map (ciiWordEv q 3) = ciiCubicIdeal q := by
    rw [ciiCubicIdeal,← cii_eval_quadratic]; exact cii_eval_formal_succ q 0
  refine ⟨h,?_⟩
  rw [ciiQuarticIdeal,← h]; exact cii_eval_formal_succ q 1
end CartanClassicalInstantonSymbols
