import Lemmas.QuarticRows
namespace E6Su6Sp1InstantonComplex.QuarticRows
abbrev Row (A : Type*) := List (A × ℤ)
def val {A : Type*} [DecidableEq A] (l : Row A) (a : A) := (l.map (fun p => if p.1 = a then p.2 else 0)).sum
private theorem val_add {A : Type*} [DecidableEq A] (l m : Row A) (a : A) : val (l++m) a = val l a + val m a := by simp [val]
private theorem val_flat {A B : Type*} [DecidableEq A] (l : List B) (f : B → Row A) (a : A) : val (l.flatMap f) a = (l.map (fun b => val (f b) a)).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.flatMap_cons,val_add,List.map_cons,List.sum_cons,ih]
private theorem val_flatFin {A : Type*} [DecidableEq A] {n} (f : Fin n → Row A) (a : A) : val ((List.ofFn f).flatten) a = ∑ j, val (f j) a := by
  rw [List.flatten_eq_flatMap,val_flat,List.map_ofFn,List.sum_ofFn]; rfl
private def insertAt {k} (i : Fin 40) (j : Fin (k+1)) (p : IncTuple k × ℤ) : Row (IncTuple (k+1)) :=
  let f := j.insertNth (α:=fun _ => Fin 40) i p.1.val
  if h : StrictMono f then [(⟨f,h⟩,(-1:ℤ)^j.val * p.2)] else []
private def dropAt {k} (j : Fin (k+1)) (t : IncTuple (k+1)) : IncTuple k := ⟨j.removeNth t.val,t.property.comp (Fin.strictMono_succAbove j)⟩
private theorem val_insertAt {k} (i : Fin 40) (j : Fin (k+1)) (p : IncTuple k × ℤ) (t : IncTuple (k+1)) : val (insertAt i j p) t = if t.val j = i ∧ p.1 = dropAt j t then (-1:ℤ)^j.val * p.2 else 0 := by
  have hiff : j.insertNth (α:=fun _ => Fin 40) i p.1.val = t.val ↔ t.val j = i ∧ p.1 = dropAt j t := by
    rw [Fin.insertNth_eq_iff]; simp only [eq_comm (a:=i),Subtype.ext_iff,dropAt]
  unfold insertAt; dsimp only
  split <;> rename_i hh
  · have hh' : (⟨j.insertNth i p.1.val,hh⟩ : IncTuple (k+1)) = t ↔ t.val j = i ∧ p.1 = dropAt j t := Subtype.ext_iff.trans hiff
    simp only [val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hh']
  · have hn : ¬ (t.val j = i ∧ p.1 = dropAt j t) := fun h => hh ((hiff.mpr h).symm ▸ t.property)
    simp [hn,val]
def wedgeRow {k} (i : Fin 40) (l : Row (IncTuple k)) : Row (IncTuple (k+1)) := (List.ofFn (fun j => l.flatMap (insertAt i j))).flatten
theorem wedgeRow_spec {k} (i : Fin 40) (l : Row (IncTuple k)) (t : IncTuple (k+1)) : val (wedgeRow i l) t = zWedge i (val l) t := by
  rw [wedgeRow,val_flatFin]; apply Finset.sum_congr rfl; intro j _
  change val (l.flatMap (insertAt i j)) t = if t.val j = i then (-1:ℤ)^j.val * val l (dropAt j t) else 0
  rw [val_flat]; simp_rw [val_insertAt]; by_cases h : t.val j = i
  · simp only [h,true_and,ite_true,val,←List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro p _; split <;> simp_all
  · simp [h]
private def twoTuple (i j : Fin 40) (h : i < j) : IncTuple 2 := ⟨![i,j],Fin.strictMono_iff_lt_succ.mpr (fun k => by fin_cases k; exact h)⟩
private def pairEntry (g : Fin 38) (i j : Fin 40) : Row (IncTuple 2) := if h : i < j then if splitEntry g i j = 0 then [] else [(twoTuple i j h,splitEntry g i j)] else []
private theorem val_pairEntry (g : Fin 38) (i j : Fin 40) (t : IncTuple 2) : val (pairEntry g i j) t = if i = t.val 0 ∧ j = t.val 1 then zTwo g t else 0 := by
  unfold pairEntry; split <;> rename_i h
  · have he : twoTuple i j h = t ↔ i = t.val 0 ∧ j = t.val 1 := by
      constructor
      · intro h'; subst t; exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩; apply Subtype.ext; funext a; fin_cases a <;> rfl
    split <;> rename_i hz
    · by_cases e : i = t.val 0 ∧ j = t.val 1
      · obtain ⟨rfl,rfl⟩ := e; simpa [val,zTwo] using hz.symm
      · simp [val,e]
    · simp [val,he]; split <;> simp_all [zTwo]
  · have hn : ¬(i = t.val 0 ∧ j = t.val 1) := by rintro ⟨rfl,rfl⟩; exact h (t.property (by decide : (0 : Fin 2) < 1))
    simp [val,hn]
def twoRow (g : Fin 38) := (List.ofFn (fun i : Fin 40 => (List.ofFn (pairEntry g i)).flatten)).flatten
theorem twoRow_spec (g : Fin 38) (t : IncTuple 2) : val (twoRow g) t = zTwo g t := by
  simp only [twoRow,val_flatFin,val_pairEntry,ite_and]; simp
def threeRow (p : Fin 40 × Fin 38) := wedgeRow p.1 (twoRow p.2)
theorem threeRow_spec (p : Fin 40 × Fin 38) : val (threeRow p) = zThree p := by
  funext t; rw [threeRow,wedgeRow_spec]; congr 2; funext s; exact twoRow_spec _ _
def fourRow (p : Ix) := wedgeRow p.1 (threeRow p.2)
theorem fourRow_spec (p : Ix) : val (fourRow p) = zFour p := by
  funext t; rw [fourRow,wedgeRow_spec,threeRow_spec]; rfl
def eraseRow {k} (i : Fin 40) (r : Row (IncTuple k)) := r.filter (fun p => decide (¬∃ j, p.1.val j=i))
theorem eraseRow_spec {k} (i : Fin 40) (r : Row (IncTuple k)) (t : IncTuple k) : val (eraseRow i r) t = if ∃ j, t.val j=i then 0 else val r t := by
  induction r with
  | nil => simp [eraseRow,val]
  | cons p l ih =>
    simp only [eraseRow,List.filter_cons] at *
    by_cases h : ∃ j, p.1.val j=i <;> by_cases he : p.1=t <;> by_cases ht : ∃ j, t.val j=i <;> simp_all [val]
def castRow {k} (r : Row (IncTuple k)) : CF k := fun t => (val r t : ℂ)
theorem cast_eraseRow {k} (i : Fin 40) (r : Row (IncTuple k)) : erase i (castRow r) = castRow (eraseRow i r) := by
  funext t; change (if ∃ j, t.val j=i then 0 else (val r t : ℂ)) = (val (eraseRow i r) t : ℂ); rw [eraseRow_spec]; split <;> simp

theorem four_sparse : C4a = Submodule.span ℂ (Set.range (fun p => castRow (fourRow p))) := by
  apply z_rows_spec.2.trans
  apply congrArg (fun v : Ix → CF 4 => Submodule.span ℂ (Set.range v))
  exact funext (fun p => funext (fun t => congrArg (fun z : ℤ => (z:ℂ)) (congrFun (fourRow_spec p).symm t)))
theorem deleted_four_sparse (i : Fin 40) : C4a.map (erase i) = Submodule.span ℂ (Set.range (fun p => castRow (eraseRow i (fourRow p)))) := by
  rw [four_sparse,Submodule.map_span,←Set.range_comp]; congr 1; congr 1; funext p; exact cast_eraseRow _ _
end E6Su6Sp1InstantonComplex.QuarticRows
