import Lemmas.QuadraticChunks
namespace E8E7Sp1InstantonComplex
noncomputable section
namespace QCert
private def tup (n : Nat) (h : ip n < jp n) : IncTuple 2 := ⟨![ip n,jp n], by rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; exact h⟩
private def ev (n : Nat) : CF 2 →ₗ[ℂ] ℂ := if h : 0 < ip n ∧ ip n < jp n then LinearMap.proj (tup n h.2) else 0
private lemma eval_f (n : Nat) (d : Bool) (g : G) : ev n (rowFilter (notDeleted d) (splitForm g)) = (val n g : ℂ) := by
  classical
  by_cases h : 0 < ip n ∧ ip n < jp n
  · have hh : notDeleted d (tup n h.2) := Or.inr (by intro j; fin_cases j; exact h.1.ne'; exact (h.1.trans h.2).ne')
    rw [ev,dite_eq_left h,LinearMap.proj_apply]; change (if notDeleted d _ then _ else _) = _; rw [ite_eq_left hh]; simp [val,h,splitForm,tup]
  · simp [ev,val,h]
private def D (g : G) : CF 2 →ₗ[ℂ] ℂ := ((dual g).map fun (n,a) => (a:ℂ) • ev n).sum
private lemma D_f (g h : G) (d : Bool) : D g (rowFilter (notDeleted d) (splitForm h)) = (score g h : ℂ) := by
  unfold D score
  induction dual g with
  | nil => simp
  | cons p l ih => obtain ⟨n,a⟩ := p; simp [ih,eval_f, smul_eq_mul]
abbrev F (d : Bool) (g : G) := rowFilter (notDeleted d) (splitForm g)
theorem filtered_independent (d : Bool) : LinearIndependent ℂ (F d) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have he := congrArg (D i) hc
  simp only [F,map_sum,map_smul,D_f,dual_cert,Int.cast_ite,Int.cast_ofNat,Int.cast_zero,map_zero] at he
  simpa [smul_eq_mul,Finset.sum_ite_eq] using he
private def incl : Fin 133 → Fin 136 := Fin.castLE (by decide)
theorem full (d : Bool) : idealDim false 2 d = 136 := by
  have h : {u | ∃ g : G, (false = false ∨ g.val < 133) ∧ u = splitForm g} = Set.range splitForm := by ext u; simp [eq_comm]
  unfold idealDim; rw [splitIdeal,h,Submodule.map_span,←Set.range_comp]; exact (finrank_span_eq_card (filtered_independent d)).trans (Fintype.card_fin _)
theorem e7 (d : Bool) : idealDim true 2 d = 133 := by
  have h : {u | ∃ g : G, (true = false ∨ g.val < 133) ∧ u = splitForm g} = Set.range (splitForm ∘ incl) := by
    ext u; constructor
    · rintro ⟨g,hg,rfl⟩; exact ⟨⟨g.val,hg.resolve_left (by decide)⟩,rfl⟩
    · rintro ⟨g,rfl⟩; exact ⟨incl g,Or.inr g.isLt,rfl⟩
  unfold idealDim; rw [splitIdeal,h,Submodule.map_span,←Set.range_comp]; exact (finrank_span_eq_card ((filtered_independent d).comp incl (Fin.castLE_injective _))).trans (Fintype.card_fin _)
end QCert
theorem ranks_two : idealDim true 2 false = 133 ∧ idealDim false 2 false = 136 ∧ idealDim false 2 true = 136 := ⟨QCert.e7 _,QCert.full _,QCert.full _⟩
end
end E8E7Sp1InstantonComplex
