import Lemmas.QuarticOrbits
namespace E7Spin12Sp1InstantonComplex
abbrev QcRaw := Fin 64 × Fin 64 × Fin 69
def qcG (w : Weight) (g : Fin 69) := (List.finRange 7).all fun u => decide (|w u - genWt g u| ≤ 2)
def qcI (w : Weight) (g : Fin 69) (i : Fin 64) := (List.finRange 7).all fun u => decide (|w u - genWt g u - vecWt i u| = 1)
def qcSources (w : Weight) : List QcRaw := ((List.finRange 69).filter (qcG w)).flatMap fun g => ((List.finRange 64).filter (qcI w g)).flatMap fun i => ((List.finRange 64).filter (fun j => decide (i < j) && (List.finRange 7).all fun u => decide (vecWt i u + vecWt j u + genWt g u = w u))).map fun j => (i,j,g)
private lemma sign_cases (i : Fin 64) (u : Fin 7) : vecWt i u = 1 ∨ vecWt i u = -1 := by unfold vecWt paritySign; split <;> split <;> simp
theorem qc_mem (w : Weight) (i j : Fin 64) (g : Fin 69) : (i,j,g) ∈ qcSources w ↔ i < j ∧ ∀ u, vecWt i u + vecWt j u + genWt g u = w u := by
  simp only [qcSources, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, List.mem_map, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨g',hg,i',hi,j',⟨hlt,he⟩,rfl,rfl,rfl⟩; exact ⟨hlt, fun u => he u trivial⟩
  · rintro ⟨hlt,he⟩; refine ⟨g,?_,i,?_,j,⟨hlt,fun u _ => he u⟩,rfl,rfl,rfl⟩
    · simp only [qcG,List.all_eq_true,decide_eq_true_eq]; intro u _; rw [← he u]; rcases sign_cases i u with h|h <;> rcases sign_cases j u with h'|h' <;> rw [h,h'] <;> simp
    · simp only [qcI,List.all_eq_true,decide_eq_true_eq]; intro u _; rw [← he u]; ring_nf; rcases sign_cases j u with h|h <;> simp [h]
theorem qcert_sources (w : Weight) (p : QIx) : (p.1.val 0,p.1.val 1,p.2) ∈ qcSources w ↔ srcWt p = w := by
  rw [qc_mem, and_iff_right (p.1.property (show (0:Fin 2)<1 by decide))]; exact funext_iff.symm
end E7Spin12Sp1InstantonComplex
