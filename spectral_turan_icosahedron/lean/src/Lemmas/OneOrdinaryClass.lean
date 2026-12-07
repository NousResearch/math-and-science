import Lemmas.OneClassAverage
import Lemmas.SampledMaskPath
open scoped Classical

theorem icoOneOrdinaryClass {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R U : Finset (Fin n)) (hu : U ⊆ R) (a b e : Fin 3) (hab : b ≠ a) (hae : e ≠ a) (hbe : e ≠ b) (D : ℝ) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) : let A := icoPart c a \ R; let B := icoPart c b \ R; let C := icoPart c e \ R; 6*⌊D⌋₊+3 ≤ B.card → 9*⌊D⌋₊+3 ≤ C.card → (∑ v ∈ A, (A.filter (G.Adj v)).card)*B.card*C.card + 2*(∑ v ∈ U, (A.filter (G.Adj v)).card*(B.filter (G.Adj v)).card*(C.filter (G.Adj v)).card) ≤ 4*(A.card+U.card)*B.card*C.card + 2*U.card*A.card*(2^U.card*(6*⌊D⌋₊+2)*C.card + B.card*(2^U.card*(9*⌊D⌋₊+2))) := by
  intro A B C hb hc
  obtain ⟨X,Y,hX,hY,hgood⟩ := icoSampledMaskPath G c R U a b e hab hae hbe D hf hed
  have mask (x y : Fin n) : icoMask G U x ∩ icoMask G U y = U.filter (fun v => G.Adj v x ∧ G.Adj v y) := by ext v; simp [icoMask]; tauto
  simp_rw [mask] at hgood
  have hA := icoMaskAuxNoPath G c R ∅ B C a b e hab hae hbe D hf hed (by rfl) (by rfl) (by simp) (by simp) hb hc
  simp only [Finset.union_empty] at hA
  have dis : Disjoint A U := Finset.disjoint_left.mpr fun _ hv hvU => (Finset.mem_sdiff.mp hv).2 (hu hvU)
  apply (icoOneClassAverage G A B C U X Y dis hgood hA).trans
  gcongr
