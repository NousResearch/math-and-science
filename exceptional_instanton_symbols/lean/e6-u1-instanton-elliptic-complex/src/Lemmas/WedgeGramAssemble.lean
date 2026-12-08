import Lemmas.WedgeGramDotReplay
import Lemmas.WedgeGramHalfTransport
namespace E6InstantonComplex.WGPacked.Q
private lemma reps : ∀ g : WGGrade, ∃ t : Fin 4, ∃ i : Fin 8, let k := Fin.ofNat 64 (t.val*8 + i.val); g = k ∨ g = k ^^^ 32 := by decide +kernel
private theorem byGroups (P : WGGrade → Prop) (A : ∀ i : Fin 8, P (Fin.ofNat 64 (0+i.val))) (B : ∀ i : Fin 8, P (Fin.ofNat 64 (8+i.val))) (C : ∀ i : Fin 8, P (Fin.ofNat 64 (16+i.val))) (D : ∀ i : Fin 8, P (Fin.ofNat 64 (24+i.val))) (T : ∀ a, P a → P (a ^^^ 32)) (g : WGGrade) : P g := by
  obtain ⟨t,i,ht⟩ := reps g
  have h : P (Fin.ofNat 64 (t.val*8+i.val)) := by fin_cases t <;> first | exact A i | exact B i | exact C i | exact D i
  rcases ht with e|e
  · exact e ▸ h
  · exact e ▸ T _ h
attribute [local irreducible] test matrix wgBlock wgIP
theorem assemble (A : ∀ i : Fin 8, test (matrix (Fin.ofNat 64 (0+i.val))) = true) (B : ∀ i : Fin 8, test (matrix (Fin.ofNat 64 (8+i.val))) = true) (C : ∀ i : Fin 8, test (matrix (Fin.ofNat 64 (16+i.val))) = true) (D : ∀ i : Fin 8, test (matrix (Fin.ofNat 64 (24+i.val))) = true) (g : WGGrade) : wgIP (wgBlock g) = 0 := by
  exact byGroups (fun a => wgIP (wgBlock a) = 0) (fun i => sound _ (A i)) (fun i => sound _ (B i)) (fun i => sound _ (C i)) (fun i => sound _ (D i)) Half.transport g
end E6InstantonComplex.WGPacked.Q
