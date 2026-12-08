import Lemmas.CIIQuadraticWordImage
import Lemmas.CIIKoszulExact
namespace CartanClassicalInstantonSymbols
open Bicolor
variable {q k : ℕ}
abbrev CiiPos (q : ℕ) := Lex (Fin q × Fin 2)
def ciiOccupied (d : Fin 4) (s : Fin 2) : Bool := if s=0 then (d==1 || d==3) else (d==2 || d==3)
noncomputable def ciiSupport (x : CiiWord q) : Finset (CiiPos q) := Finset.univ.filter fun p => ciiOccupied (x (ofLex p).1) p.2
noncomputable def ciiStateOf (S : Finset (CiiPos q)) : CiiWord q := fun j => if toLex (j,0) ∈ S then (if toLex (j,1) ∈ S then 3 else 1) else (if toLex (j,1) ∈ S then 2 else 0)
@[simp] theorem cii_card_support (x : CiiWord q) : (ciiSupport x).card = ciiDegree x := by
  change (Finset.univ.filter fun p : Fin q × Fin 2 => ciiOccupied (x p.1) p.2).card = _
  simp only [Finset.card_filter,Fintype.sum_prod_type,Fin.sum_univ_two,ciiDegree]
  apply Finset.sum_congr rfl; intro i _; generalize x i = v; fin_cases v <;> norm_num [ciiWeight,ciiOccupied]
lemma cii_mem_support (x : CiiWord q) (j : Fin q) (s : Fin 2) : toLex (j,s) ∈ ciiSupport x ↔ ciiOccupied (x j) s := by unfold ciiSupport; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)
@[simp] lemma cii_support_state (S : Finset (CiiPos q)) : ciiSupport (ciiStateOf S) = S := by
  apply Finset.ext; intro z; obtain ⟨⟨j,s⟩,rfl⟩ := (@toLex (Fin q × Fin 2)).surjective z
  rw [cii_mem_support]; fin_cases s <;> by_cases a : toLex (j,0) ∈ S <;> by_cases b : toLex (j,1) ∈ S <;> simp [ciiStateOf,ciiOccupied,a,b]
@[simp] lemma cii_state_support (x : CiiWord q) : ciiStateOf (ciiSupport x) = x := by
  funext j; simp only [ciiStateOf,cii_mem_support]; generalize x j = v; fin_cases v <;> rfl
noncomputable def ciiSubsetWord (q k : ℕ) : Set.powersetCard (CiiPos q) k ≃ {x : CiiWord q // ciiDegree x = k} where
  toFun S := ⟨ciiStateOf S.val, by rw [← cii_card_support,cii_support_state]; exact S.property⟩
  invFun x := ⟨ciiSupport x.val, by change (ciiSupport x.val).card = k; simpa using x.property⟩
  left_inv _ := Subtype.ext (cii_support_state _)
  right_inv _ := Subtype.ext (cii_state_support _)
noncomputable def ciiTupleWord (q k : ℕ) : (Fin k ↪o CiiPos q) ≃ {x : CiiWord q // ciiDegree x = k} := Set.powersetCard.ofFinEmbEquiv.trans (ciiSubsetWord q k)
end CartanClassicalInstantonSymbols
