import Lemmas.CubicPairsB
import Lemmas.CubicPairsC
import Lemmas.CubicPairsD
namespace E7Spin12Sp1InstantonComplex.CubicCert
private theorem byChunk (P : ℕ → ℕ → Prop) (h0 : ∀ i : Fin 8, P 0 i) (h1 : ∀ i : Fin 8, P 1 i) (h2 : ∀ i : Fin 8, P 2 i) (h3 : ∀ i : Fin 8, P 3 i) (h4 : ∀ i : Fin 8, P 4 i) (h5 : ∀ i : Fin 8, P 5 i) (h6 : ∀ i : Fin 8, P 6 i) (h7 : ∀ i : Fin 8, P 7 i) (h8 : ∀ i : Fin 5, P 8 i) (g : G) : P (g.val / 8) (g.val % 8) := by
  have j := g.isLt; change g.val < 69 at j
  have h : g.val/8 ≤ 8 := by omega
  let i : Fin 8 := ⟨g.val%8,by omega⟩
  interval_cases b : g.val / 8 <;> first | exact h0 i | exact h1 i | exact h2 i | exact h3 i | exact h4 i | exact h5 i | exact h6 i | exact h7 i | exact h8 ⟨g.val%8,by omega⟩
theorem pairs_eq (g : G) : pairs g = (row2 g).map atom := by
  have h := byChunk (fun j i => chk2 j i = true) pair0 pair1 pair2 pair3 pair4 pair5 pair6 pair7 pair8 g
  change decide (pairs ⟨(g.val%8+8*(g.val/8))%69,_⟩ = (row2 ⟨(g.val%8+8*(g.val/8))%69,_⟩).map atom) = true at h
  have e : (⟨(g.val%8+8*(g.val/8))%69,Nat.mod_lt _ (by decide)⟩ : G) = g := Fin.ext (by change (g.val%8+8*(g.val/8))%69=g.val; rw [Nat.mod_add_div,Nat.mod_eq_of_lt g.isLt])
  rw [e] at h; exact of_decide_eq_true h
end E7Spin12Sp1InstantonComplex.CubicCert
