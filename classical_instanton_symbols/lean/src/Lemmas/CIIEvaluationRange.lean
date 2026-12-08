import Lemmas.CIIWordEvaluation
namespace CartanClassicalInstantonSymbols
open Bicolor
noncomputable def ciiDets (q k : ℕ) : Submodule ℂ (CiiEval q k) := Submodule.span ℂ {f | ∃ c x, f = ciiDetWord c x}
lemma cii_word_range (q k : ℕ) : (ciiWordEv q k).range = ciiDets q k := by
  have h : (ciiWordEv q k).range = (ciiFreeEv q k).range := by ext f; constructor; rintro ⟨z,rfl⟩; obtain ⟨w,rfl⟩ := (signs k (CiiBare q)).mkQ_surjective z; exact ⟨w,rfl⟩; rintro ⟨z,rfl⟩; exact ⟨(signs k (CiiBare q)).mkQ z,rfl⟩
  rw [h,ciiFreeEv,Finsupp.range_linearCombination]; apply congrArg (Submodule.span ℂ); ext f; constructor
  · rintro ⟨⟨c,x⟩,rfl⟩; exact ⟨c,x,rfl⟩
  · rintro ⟨c,x,rfl⟩; exact ⟨(c,x),rfl⟩
lemma cii_dets_succ (q k : ℕ) : ciiDets q (k+1) = Submodule.map₂ (ciiWedgeE q k) (ciiOnes q) (ciiDets q k) := by
  unfold ciiDets ciiOnes; rw [Submodule.map₂_span_span]; apply congrArg (Submodule.span ℂ); ext f; constructor
  · rintro ⟨c,x,rfl⟩; let z := ciiColor (ciiRow (c 0)) (x 0); refine ⟨z,⟨_,_,rfl⟩,ciiDetWord (Fin.tail c) (Fin.tail x),⟨_,_,rfl⟩,?_⟩
    dsimp [z]; rw [← cii_eval_prefix]; simp
  · rintro ⟨_,⟨r,u,rfl⟩,_,⟨c,x,rfl⟩,rfl⟩; obtain ⟨b,hb⟩ : ∃ b, ciiRow b = r := by fin_cases r; exact ⟨true,rfl⟩; exact ⟨false,rfl⟩
    refine ⟨Fin.cons b c, Fin.cons u x,?_⟩; rw [cii_eval_prefix,hb]
theorem cii_eval_range (q k : ℕ) : (ciiWordEv q k).range = ciiEvalIdeal (⊤ : Submodule ℝ (Alt (Fin q × Fin 4) k)) := by
  rw [cii_word_range]; induction k with
  | zero =>
    apply le_antisymm
    · apply Submodule.span_le.mpr; rintro _ ⟨c,x,rfl⟩; refine Submodule.subset_span ⟨ciiMinor (Fin.elim0 : Fin 0 → Fin q × Fin 4),trivial,?_⟩; funext v; simp [ciiDetWord,ciiEv,ciiMinor_apply]
    · apply Submodule.span_le.mpr; rintro _ ⟨w,_,rfl⟩
      let c : Fin 0 → Bool := Fin.elim0; let x : Fin 0 → CiiBare q := Fin.elim0
      have he : ciiEv w = (w (fun i => i.elim0) : ℂ) • ciiDetWord c x := by funext v; simp [ciiDetWord,ciiEv,Subsingleton.elim v (fun i => i.elim0)]
      rw [he]; exact (ciiDets _ _).smul_mem _ (Submodule.subset_span ⟨_,_,rfl⟩)
  | succ k ih => rw [cii_dets_succ, ih, ← cii_next_eq, cii_next_top]
end CartanClassicalInstantonSymbols
