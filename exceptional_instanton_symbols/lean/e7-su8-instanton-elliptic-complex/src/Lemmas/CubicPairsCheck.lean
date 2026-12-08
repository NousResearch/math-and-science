import Lemmas.CubicPC1
import Lemmas.CubicPC2
import Lemmas.CubicPC3
import Lemmas.CubicPC45
import Lemmas.CubicPC67
namespace E7Su8InstantonComplex.CubicCert
private theorem byChunk (P : ℕ → ℕ → Prop) (h0 : ∀ i : Fin 8, P 0 i) (h1 : ∀ i : Fin 8, P 1 i) (h2 : ∀ i : Fin 8, P 2 i) (h3 : ∀ i : Fin 8, P 3 i) (h4 : ∀ i : Fin 8, P 4 i) (h5 : ∀ i : Fin 8, P 5 i) (h6 : ∀ i : Fin 8, P 6 i) (h7 : ∀ i : Fin 8, P 7 i) (g : G) : P (g.val / 8) (g.val % 8) := by
  have j := g.isLt; change g.val < 63 at j
  let i : Fin 8 := ⟨g.val%8,by omega⟩
  have hb : g.val / 8 ≤ 7 := by omega
  interval_cases b : g.val / 8 <;> first | exact h0 i | exact h1 i | exact h2 i | exact h3 i | exact h4 i | exact h5 i | exact h6 i | exact h7 i
theorem pairs_eq (g : G) : pairs g = (row2 g).map atom := by
  have he := byChunk (fun b i => pchk b i = true) pairChk0 pairChk1 pairChk2 pairChk3 pairChk4 pairChk5 pairChk6 pairChk7 g
  change decide (pairs ⟨(g.val%8+8*(g.val/8))%63,_⟩ = (row2 ⟨(g.val%8+8*(g.val/8))%63,_⟩).map atom) = true at he
  have e : (⟨(g.val%8+8*(g.val/8))%63,Nat.mod_lt _ (by decide)⟩ : G) = g := Fin.ext (by change (g.val%8+8*(g.val/8))%63=g.val; rw [Nat.mod_add_div,Nat.mod_eq_of_lt g.isLt])
  rw [e] at he; exact of_decide_eq_true he
end E7Su8InstantonComplex.CubicCert
