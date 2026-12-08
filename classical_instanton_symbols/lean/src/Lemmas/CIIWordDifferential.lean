import Lemmas.CIIEvaluationEquiv
namespace CartanClassicalInstantonSymbols
open Bicolor
variable {q k : ℕ}
noncomputable def ciiPushFree (b : Bool) (u : CiiBare q) := ((signs (k+1) (CiiBare q)).mkQ).comp (prepend (k := k) b u)
lemma cii_prepend_letter (b : Bool) (u : CiiBare q) (c : Fin k → Bool) (x : Fin k → CiiBare q) : ciiPushFree b u (letter c x) = wedgeWord (Fin.cons b c) (Fin.cons u x) := by simp [ciiPushFree,prepend,letter,wedgeWord]
lemma cii_eval_pushFree (b : Bool) (u : CiiBare q) : (ciiWordEv q (k+1)).comp (ciiPushFree b u) = (ciiWedgeE q k (ciiColor (ciiRow b) u)).comp (ciiFreeEv q k) := by
  apply Finsupp.lhom_ext; rintro ⟨c,x⟩ t
  have he : Finsupp.single (c,x) t = t • letter c x := by simp [letter,Finsupp.smul_single]
  simp [he,cii_prepend_letter,cii_eval_prefix]
noncomputable def ciiPush (b : Bool) (u : CiiBare q) : ExteriorWords k (CiiBare q) →ₗ[ℂ] ExteriorWords (k+1) (CiiBare q) :=
  (signs k (CiiBare q)).liftQ (ciiPushFree b u) (by intro w hw; apply LinearMap.mem_ker.mpr; apply cii_eval_injective; rw [map_zero]; have h := DFunLike.congr_fun (cii_eval_pushFree b u) w; simpa [LinearMap.comp_apply,LinearMap.mem_ker.mp (cii_signs_le q k hw)] using h)
lemma cii_push_word (b : Bool) (u : CiiBare q) (c : Fin k → Bool) (x : Fin k → CiiBare q) : ciiPush b u (wedgeWord c x) = wedgeWord (Fin.cons b c) (Fin.cons u x) := cii_prepend_letter _ _ _ _
lemma cii_eval_push (b : Bool) (u : CiiBare q) (w : ExteriorWords k (CiiBare q)) : ciiWordEv q _ (ciiPush b u w) = ciiWedgeE q k (ciiColor (ciiRow b) u) (ciiWordEv q k w) := by
  obtain ⟨f,rfl⟩ := (signs k (CiiBare q)).mkQ_surjective w; exact DFunLike.congr_fun (cii_eval_pushFree b u) f
noncomputable def ciiWordD (j : Fin q) : ExteriorWords k (CiiBare q) →ₗ[ℂ] ExteriorWords (k+1) (CiiBare q) := (2:ℂ)⁻¹ • (ciiPush true (j,0) + ciiPush false (j,1))
theorem cii_eval_symbol (j : Fin q) (w : ExteriorWords k (CiiBare q)) : ciiWordEv q _ (ciiWordD j w) = ciiSymEv j (ciiWordEv q _ w) := by
  simp [ciiWordD,ciiSymEv,cii_eval_push,ciiRow]
end CartanClassicalInstantonSymbols
