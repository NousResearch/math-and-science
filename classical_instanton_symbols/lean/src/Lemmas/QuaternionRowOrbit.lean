import Lemmas.SingletonShuffle
import Lemmas.QuaternionRowGeometry
import Lemmas.SymbolPullback
namespace CartanClassicalInstantonSymbols
def ciiExactBelow (q : ℕ) (ξ : Fin q × Fin 4 → ℝ) : Prop := (1 < q → ExactAt1 (K_CII1 q) ξ) ∧ (2 < q → ExactAt2 (K_CII1 q) ξ) ∧ (3 < q → ExactAt3 (K_CII1 q) ξ)

open scoped Quaternion Matrix
open Matrix

private theorem cii_pull_unitary {q : ℕ} (U : Matrix (Fin q) (Fin q) ℍ) (hU : U ∈ unitary _) (w : Alt (Fin q × Fin 4) 2) (hw : w ∈ K_CII1 q) : altPull (rowIso U hU) w ∈ K_CII1 q := by
  let f := rowIso U hU
  induction hw using Submodule.span_induction with
  | mem _ hw =>
    rcases hw with ⟨T, hs, rfl, α, B, hα, hB, hT⟩
    let T' := f.symm.toLinearMap.comp (T.comp f.toLinearMap)
    have adj (x y : Fin q × Fin 4 → ℝ) : dotProduct (f.symm x) y = dotProduct x (f y) := by simpa [f] using (rowIso_dot U hU (f.symm x) y).symm
    have hs' (u v) : dotProduct (T' u) v = - dotProduct u (T' v) := by
      change dotProduct (f.symm (T (f u))) v = - dotProduct u (f.symm (T (f v)))
      rw [adj, hs, dotProduct_comm u, adj, dotProduct_comm (T (f v))]
    refine Submodule.subset_span ⟨T', hs', ?_, α, U * B * star U, hα, ?_, ?_⟩
    · ext v; exact (adj _ _).symm
    · have hB' : star B = -B := by apply Matrix.ext; exact hB
      have hh : star (U * B * star U) = -(U * B * star U) := by simp [star_mul, hB', mul_assoc]
      exact fun i j => congrFun (congrFun hh i) j
    · have hact (x : Fin q × Fin 4 → ℝ) : rowPack _ (T x) = α • rowPack _ x - rowPack _ x ᵥ* B := by
        funext i; obtain ⟨a,b,c,d⟩ := hT x i; exact Quaternion.ext _ _ a b c d
      intro X i
      have hh : rowPack _ (T' X) = α • rowPack _ X - rowPack _ X ᵥ* (U * B * star U) := by
        change rowPack _ (f.symm (T (f X))) = _
        rw [rowIso_symm_pack, hact, sub_vecMul, smul_vecMul, rowIso_pack, vecMul_vecMul, (Unitary.mem_iff.mp hU).2, vecMul_one, vecMul_vecMul, vecMul_vecMul, mul_assoc]
      have hi := congrFun hh i
      exact ⟨congrArg QuaternionAlgebra.re hi, congrArg QuaternionAlgebra.imI hi, congrArg QuaternionAlgebra.imJ hi, congrArg QuaternionAlgebra.imK hi⟩
  | zero => simp
  | add u v _ _ hu hv => simpa only [map_add] using (K_CII1 q).add_mem hu hv
  | smul a u _ hu => simpa only [map_smul] using (K_CII1 q).smul_mem a hu

theorem cii_transport (q : ℕ) (j : Fin q) (ξ : Fin q × Fin 4 → ℝ) (hξ : ξ ≠ 0) : ciiExactBelow q (Pi.single (j,0) 1) → ciiExactBelow q ξ := by
  intro h
  obtain ⟨r, hr, U, hU, hrow⟩ := rowIso_normalize j ξ hξ
  let f := rowIso U hU
  have hK (w) : altPull f w ∈ K_CII1 q ↔ w ∈ K_CII1 q := by
    refine ⟨fun hw => ?_, cii_pull_unitary U hU w⟩
    have hback : rowIso (star U) (Unitary.star_mem hU) = f.symm := by ext x : 1; rfl
    have hh := cii_pull_unitary (star U) (Unitary.star_mem hU) _ hw
    simpa only [hback, altPull_inverse] using hh
  let x : Fin q × Fin 4 → ℝ := Pi.single (j,0) 1
  have hs := symbol_smul (K_CII1 q) r hr.ne' x
  have hd (t) : dotProduct (r • x) (f t) = dotProduct ξ t := by rw [← hrow]; exact rowIso_dot U hU ξ t
  have ht := symbol_pullback (K_CII1 q) f hK (r • x) ξ hd
  exact ⟨fun hq => ht.1 (hs.1 (h.1 hq)), fun hq => ht.2.1 (hs.2.1 (h.2.1 hq)), fun hq => ht.2.2 (hs.2.2 (h.2.2 hq))⟩
end CartanClassicalInstantonSymbols
