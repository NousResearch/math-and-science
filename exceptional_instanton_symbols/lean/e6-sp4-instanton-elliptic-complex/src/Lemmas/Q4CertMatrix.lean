import Lemmas.Q4CertProfile
namespace E6Sp4InstantonComplex
private def q4Drop {k} (t : IncTuple (k+1)) (l : Fin (k+1)) : IncTuple k := ⟨t.val ∘ l.succAbove,t.property.comp (Fin.strictMono_succAbove l)⟩
def q4ZWedge {k} (i : Fin 42) (v : IncTuple k → ℤ) (t : IncTuple (k+1)) : ℤ := ∑ l, if t.val l=i then (-1:ℤ)^l.val * v (q4Drop t l) else 0
lemma q4ZWedge_cast {k} (i : Fin 42) (v : IncTuple k → ℤ) (t : IncTuple (k+1)) : ((q4ZWedge i v t : ℤ) : ℂ) = cwedge (Pi.single i 1) (fun u => (v u : ℂ)) t := by
  simp only [q4ZWedge, Int.cast_sum, cwedge,LinearMap.coe_mk,AddHom.coe_mk]; apply Finset.sum_congr rfl; intro l _; by_cases h : t.val l=i <;> simp [h,q4Drop]
def q4Z4 (d : Bool) (x : Fin 42 × Fin 42 × Fin 36) (t : IncTuple 4) : ℤ := if d && decide (∃ j, t.val j = 0) then 0 else q4ZWedge x.1 (q4ZWedge x.2.1 (fun s : IncTuple 2 => splitEntry x.2.2 (s.val 0) (s.val 1))) t
def q4Raw (p : Q4Ix) := (p.1.val 0,p.1.val 1,p.2)
lemma q4Z4_spec (d : Bool) (p : Q4Ix) (t : IncTuple 4) : (q4Z4 d (q4Raw p) t : ℂ) = q4Col d p t := by
  have h (u : IncTuple 3) : (q4ZWedge (p.1.val 1) (fun s : IncTuple 2 => splitEntry p.2 (s.val 0) (s.val 1)) u : ℂ) = cwedge (Pi.single (p.1.val 1) 1) (splitForm p.2) u := q4ZWedge_cast _ _ _
  have he : (q4Z4 false (q4Raw p) t : ℂ) = q4Col false p t := by
    change (q4ZWedge _ _ t : ℂ) = cwedge _ _ t
    rw [q4ZWedge_cast]; dsimp only [q4Raw]; rw [funext h]
  cases d
  · exact he
  · by_cases hh : ∃ j, t.val j=0
    · simp [q4Z4,q4Col,erase,hh]
    · simpa [q4Z4,q4Col,erase,hh,q4Raw] using he
attribute [local irreducible] q4Source q4Row q4Block q4Col q4Z4
abbrev Q4Src (w : Q4Weight) := {p : Q4Ix // q4Source p = w}
abbrev Q4Dst (w : Q4Weight) := {t : IncTuple 4 // q4Row t = w}
def q4IntMatrix (d : Bool) (w : Q4Weight) : Matrix (Q4Dst w) (Q4Src w) ℤ := fun t p => q4Z4 d (q4Raw p.val) t.val
noncomputable def q4Matrix (d : Bool) (w : Q4Weight) : Matrix (Q4Dst w) (Q4Src w) ℂ := (q4IntMatrix d w).map Int.cast
private def liftW (w : Q4Weight) : (Q4Dst w → ℂ) →ₗ[ℂ] CF 4 where
  toFun v t := if h : q4Row t = w then v ⟨t,h⟩ else 0
  map_add' v u := by funext t; by_cases h : q4Row t = w <;> simp [h]
  map_smul' c v := by funext t; by_cases h : q4Row t = w <;> simp [h]
private theorem lift_inj (w : Q4Weight) : Function.Injective (liftW w) := by
  intro v u h; funext t; simpa [liftW,t.property] using congrFun h t.val
private theorem lift_col (w : Q4Weight) (d : Bool) (p : Q4Src w) : liftW w ((q4Matrix d w).col p) = q4Col d p.val := by
  funext t; by_cases ht : q4Row t = w
  · simpa [liftW,ht,q4Matrix,q4IntMatrix,Matrix.col,Matrix.map_apply] using q4Z4_spec d p.val t
  · have hh : q4Col d p.val t = 0 := by by_contra hn; exact ht ((q4_column_profile d p.val t hn).trans p.property)
    simp [liftW,ht,hh]
set_option maxRecDepth 8192
theorem q4_block_matrix_rank (d : Bool) (w : Q4Weight) : Module.finrank ℂ (q4Block d w) = (q4Matrix d w).rank := by
  rw [Matrix.rank_eq_finrank_span_cols]; let A := Submodule.span ℂ (Set.range (q4Matrix d w).col)
  have hh : A.map (liftW w) = q4Block d w := by
    unfold A q4Block; rw [Submodule.map_span]; congr 1; ext v; constructor
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩; exact ⟨p.val,p.property,(lift_col w d p).symm⟩
    · rintro ⟨p,hp,rfl⟩; exact ⟨_,⟨⟨p,hp⟩,rfl⟩,lift_col w d ⟨p,hp⟩⟩
  rw [←hh]; exact (Submodule.equivMapOfInjective (liftW w) (lift_inj w) A).finrank_eq.symm
end E6Sp4InstantonComplex
