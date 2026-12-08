import Lemmas.QuartZeroFullCA
import Lemmas.QuartZeroFullCB
import Lemmas.QuartZeroFullCC
import Lemmas.QuartZeroFullCD
import Lemmas.QuartZeroFullCE
import Lemmas.QuartZeroFullCE2
import Lemmas.QuartZeroFullCF
import Lemmas.QuartZeroFullCG
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Fast
set_option maxHeartbeats 1000000
attribute [local irreducible] b runF id fn
theorem lower : 1820 ≤ Module.finrank ℂ (Sparse.space (quartBlock false 13619756937612)) := by
  have t (j : Fin 57) : b (32*j.val) (min 32 (1820-32*j.val)) = true := by
    have hj := j.isLt
    by_cases h : j.val<8
    · convert cA ⟨j.val,h⟩ using 2; omega
    by_cases h1 : j.val<16
    · convert cB ⟨j.val-8,by omega⟩ using 2 <;> (try dsimp) <;> omega
    by_cases h2 : j.val<24
    · convert cC ⟨j.val-16,by omega⟩ using 2 <;> (try dsimp) <;> omega
    by_cases h3 : j.val<32
    · convert cD ⟨j.val-24,by omega⟩ using 2 <;> (try dsimp) <;> omega
    by_cases h4 : j.val<36
    · convert cEa ⟨j.val-32,by omega⟩ using 2 <;> (try dsimp) <;> omega
    by_cases h5 : j.val<40
    · convert cEb ⟨j.val-36,by omega⟩ using 2 <;> (try dsimp) <;> omega
    by_cases h6 : j.val<48
    · convert cF ⟨j.val-40,by omega⟩ using 2 <;> (try dsimp) <;> omega
    by_cases h7 : j.val<56
    · convert cG ⟨j.val-48,by omega⟩ using 2 <;> (try dsimp) <;> omega
    · convert cH using 2 <;> omega
  let r (i : Fin 1820) := idRow (id i.val)
  have h (i : Fin 1820) : runF i.val = true := by
    have hj : i.val/32 < 57 := by have := i.isLt; omega
    have ht := t ⟨i.val/32,hj⟩
    unfold b at ht; apply List.all_eq_true.mp ht
    exact List.mem_range'.mpr ⟨i.val%32,by have := i.isLt; dsimp; omega,by dsimp; omega⟩
  have hl := finrank_span_eq_card (lowerLI r fn (by intro i; have hi := h i; unfold runF at hi; exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hi).2).trans (by simp [Nat.shiftLeft_eq])))
  rw [Fintype.card_fin] at hl; rw [←hl,blockEq,MP.same]; apply Submodule.finrank_mono
  apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩; apply Submodule.subset_span
  have hi := h i; unfold runF at hi
  exact ⟨r i,List.mem_map.mpr ⟨Large.decode (id i.val),Large.id_ok (Bool.and_eq_true_iff.mp hi).1,rfl⟩,rfl⟩
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Fast
