import Lemmas.WeightCert
import Lemmas.SplitSuccRows
namespace F4Sp3Sp1InstantonComplex
private theorem piece_single {k : ℕ} (a : CF k) (w : ℤ) (i : Fin 28) : piece w (cwedge (Pi.single i (1:ℂ)) a) = cwedge (Pi.single i (1:ℂ)) (piece (w-wt i) a) := by
  ext t
  simp only [piece,cwedge,LinearMap.coe_mk,AddHom.coe_mk]
  conv_lhs => arg 3; rw [← Finset.sum_const_zero (s:=Finset.univ (α:=Fin (k+1))) (M:=ℂ)]
  rw [← Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl; intro j _
  have he := Fin.sum_univ_succAbove (fun l => wt (t.val l)) j
  by_cases h : t.val j = i
  · have hh : (∑ j,wt (t.val j))=w ↔ (∑ l,wt ((t.val ∘ j.succAbove) l))=w-wt i := by simp only [Function.comp_apply]; rw [h] at he; omega
    simp only [hh,mul_ite,mul_zero]
  · simp [Pi.single_eq_of_ne h]
theorem graded_succ {k : ℕ} (S : Submodule ℂ (CF k)) (hg : Graded S) : Graded (csucc S) := by
  intro a ha w
  change piece w a ∈ csucc S
  let s : S → CF k := Subtype.val
  have hspan : Submodule.span ℂ (Set.range s) = S := by simp [s]
  have hrows := csucc_span_rows s
  rw [hspan] at hrows
  suffices hh : csucc S ≤ (csucc S).comap (piece w) from hh ha
  rw [hrows,Submodule.span_le]
  rintro _ ⟨⟨i,u⟩,rfl⟩
  rw [← hrows]; change piece w (cwedge (Pi.single i 1) u.val) ∈ csucc S
  rw [piece_single]; exact Submodule.mem_iSup_of_mem (Pi.single i (1:ℂ)) (Submodule.mem_map_of_mem (hg u u.property _))
end F4Sp3Sp1InstantonComplex
