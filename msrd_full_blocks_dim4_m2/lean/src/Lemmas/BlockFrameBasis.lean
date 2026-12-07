import Lemmas.BlockQuotient
noncomputable section

abbrev srBlockBasis {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {t : ℕ} (U : Fin t → Submodule F (Fin 4 → K)) (h : SRWeights F K U) (i : Fin t) := Module.finBasisOfFinrankEq F (U i) (h.1 i)

def srFrame {K : Type} {I : Type} (x y : I → (Fin 4 → K)) (i j:I) := ![x i,y i,x j,y j]

def srBracket {K I : Type} [Field K] (x y : I → (Fin 4 → K)) (i j : I) := (Pi.basisFun K (Fin 4)).det (srFrame x y i j)

theorem srBracket_symm {K I : Type} [Field K] (x y : I → (Fin 4 → K)) (i j : I) : srBracket x y i j=srBracket x y j i := by
  let s : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hh : srFrame x y j i ∘ s = srFrame x y i j := by funext l; fin_cases l <;> rfl
  have hs : Equiv.Perm.sign s = 1 := by decide
  unfold srBracket; rw [←hh,AlternatingMap.map_perm,hs,one_smul]

theorem srBlockFrameBasis {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {t : ℕ} (U : Fin t → Submodule F (Fin 4 → K)) (h : SRWeights F K U) (i j : Fin t) (ij : i≠j) : ∃ B : Module.Basis (Fin 4) K (Fin 4 → K), ⇑B = srFrame (fun i => (srBlockBasis U h i 0 : Fin 4 → K)) (fun i => (srBlockBasis U h i 1 : Fin 4 → K)) i j := by
  classical
  let e := srBlockBasis U h
  let v := srFrame (fun i => (e i 0 : Fin 4 → K)) (fun i => (e i 1 : Fin 4 → K)) i j
  let W := Submodule.span K (Set.range v)
  have cover (k : Fin t) (h0 : (e k 0 : Fin 4 → K) ∈ W) (h1 : (e k 1 : Fin 4 → K) ∈ W) : Submodule.span K (U k : Set (Fin 4 → K)) ≤ W := by
    apply Submodule.span_le.mpr
    intro x hx
    let z : U k := ⟨x,hx⟩
    have E := congrArg (fun w : U k => (w : Fin 4 → K)) ((e k).sum_repr z)
    simp only [Fin.sum_univ_two,Submodule.coe_add,Submodule.coe_smul_of_tower] at E
    rw [←show _ = x from E]; exact W.add_mem (W.smul_of_tower_mem _ h0) (W.smul_of_tower_mem _ h1)
  have mem (l : Fin 4) : v l ∈ W := Submodule.subset_span ⟨_,rfl⟩
  have hs : ⊤ ≤ W := by rw [←srTwoBlocks F K U h ij]; exact sup_le (cover i (mem 0) (mem 1)) (cover j (mem 2) (mem 3))
  have dim : Fintype.card (Fin 4) = Module.finrank K (Fin 4 → K) := by simp
  exact ⟨basisOfTopLeSpanOfCardEqFinrank v hs dim, coe_basisOfTopLeSpanOfCardEqFinrank v hs dim⟩
