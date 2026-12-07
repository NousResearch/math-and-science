import Lemmas.BenchmarkFree
open SpectralTuranIcosahedron
theorem icoBestExists (n : ℕ) : ∃ G : SimpleGraph (Fin n), icoBest G := by
  classical
  let s := (Finset.univ : Finset (SimpleGraph (Fin n))).filter icoFree
  have hmem (G : SimpleGraph (Fin n)) : G ∈ s ↔ icoFree G := by simp [s]
  obtain ⟨G,hG,hmax⟩ := s.exists_max_image icoRad ⟨_, (hmem _).2 (icoBenchmarkFree n)⟩
  exact ⟨G,(hmem _).1 hG,fun H hH => hmax H ((hmem H).2 hH)⟩
