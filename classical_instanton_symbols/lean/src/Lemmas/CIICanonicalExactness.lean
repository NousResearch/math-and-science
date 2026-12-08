import Lemmas.QuaternionRowOrbit
import Lemmas.CIICanonicalOne
import Lemmas.CIIHigherWordImage
import Lemmas.CIICoefficientDifferential
import Lemmas.CIICoefficientLefschetz
import Lemmas.CIIWordExactness

namespace CartanClassicalInstantonSymbols
open Bicolor

/-- Below the middle degree, every closed colored-word class has a preimage. -/
theorem cii_word_exact {q k : ℕ} (j : Fin q) (hk : k + 2 < q)
    (w : ExteriorWords (k+2) (CiiBare q)) (hw : ciiWordD j w ∈ ciiFormalIdeal q (k+1)) :
    ∃ t : ExteriorWords (k+1) (CiiBare q), w - ciiWordD j t ∈ ciiFormalIdeal q k :=
  cii_word_exact_of_coeff j (fun v => cii_coeff_d j v) (fun v => cii_coeff_l v) hk w hw

/-- Evaluation transports word preimages, including their ideal remainders. -/
theorem cii_evaluated_exact {q k : ℕ} (j : Fin q) (hk : k + 2 < q) :
    ciiClosedLift j (k+1) ((ciiFormalIdeal q k).map (ciiWordEv q (k+2)))
      ((ciiFormalIdeal q (k+1)).map (ciiWordEv q (k+3))) := by
  intro f hf hdf
  rw [← cii_eval_range] at hf
  obtain ⟨w, rfl⟩ := hf
  obtain ⟨v, hv, he⟩ := hdf
  rw [← cii_eval_symbol] at he
  have hw : ciiWordD j w ∈ ciiFormalIdeal q (k+1) := (cii_eval_injective q _ he) ▸ hv
  obtain ⟨t, ht⟩ := cii_word_exact j hk w hw
  refine ⟨ciiWordEv q (k+1) t, ?_, w - ciiWordD j t, ht, ?_⟩
  · rw [← cii_eval_range]; exact ⟨t, rfl⟩
  · rw [map_sub, cii_eval_symbol]

theorem cii_canonical (q : ℕ) (j : Fin q) : ciiExactBelow q (Pi.single (j,0) 1) := by
  refine ⟨fun h => cii_canonical_one h j, ?_, ?_⟩
  · intro h
    apply (cii_quadratic_exact_transfer j).1
    rw [← cii_eval_quadratic, ← (cii_eval_higher q).1]
    exact cii_evaluated_exact (k := 0) j h
  · intro h
    apply (cii_quadratic_exact_transfer j).2
    rw [← (cii_eval_higher q).1, ← (cii_eval_higher q).2]
    exact cii_evaluated_exact (k := 1) j h
end CartanClassicalInstantonSymbols
