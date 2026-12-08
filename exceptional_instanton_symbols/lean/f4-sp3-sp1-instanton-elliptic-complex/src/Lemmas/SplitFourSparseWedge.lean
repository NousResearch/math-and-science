import Lemmas.SplitSparseCheck
import Lemmas.SplitZRows
namespace F4Sp3Sp1InstantonComplex.FourSparse
open ZRows
private theorem val_add {A : Type*} [DecidableEq A] (l m : Row A) (a : A) : val (l++m) a = val l a + val m a := by simp [val]
private theorem val_flat {A B : Type*} [DecidableEq A] (l : List B) (f : B → Row A) (a : A) : val (l.flatMap f) a = (l.map (fun b => val (f b) a)).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.flatMap_cons,val_add,List.map_cons,List.sum_cons,ih]
private theorem val_flatFin {A : Type*} [DecidableEq A] {n} (f : Fin n → Row A) (a : A) : val ((List.ofFn f).flatten) a = ∑ j, val (f j) a := by
  rw [List.flatten_eq_flatMap,val_flat,List.map_ofFn,List.sum_ofFn]; rfl
private def insertAt {k} (i : Fin 28) (j : Fin (k+1)) (p : IncTuple k × ℤ) : Row (IncTuple (k+1)) :=
  let f := j.insertNth (α:=fun _ => Fin 28) i p.1.val
  if h : StrictMono f then [(⟨f,h⟩,(-1:ℤ)^j.val * p.2)] else []
private def dropAt {k} (j : Fin (k+1)) (t : IncTuple (k+1)) : IncTuple k := ⟨j.removeNth t.val,t.property.comp (Fin.strictMono_succAbove j)⟩
private theorem val_insertAt {k} (i : Fin 28) (j : Fin (k+1)) (p : IncTuple k × ℤ) (t : IncTuple (k+1)) : val (insertAt i j p) t = if t.val j = i ∧ p.1 = dropAt j t then (-1:ℤ)^j.val * p.2 else 0 := by
  have hiff : j.insertNth (α:=fun _ => Fin 28) i p.1.val = t.val ↔ t.val j = i ∧ p.1 = dropAt j t := by
    rw [Fin.insertNth_eq_iff]; simp only [eq_comm (a:=i),Subtype.ext_iff,dropAt]
  unfold insertAt; dsimp only
  split <;> rename_i hh
  · have hh' : (⟨j.insertNth i p.1.val,hh⟩ : IncTuple (k+1)) = t ↔ t.val j = i ∧ p.1 = dropAt j t := Subtype.ext_iff.trans hiff
    simp only [val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hh']
  · have hn : ¬ (t.val j = i ∧ p.1 = dropAt j t) := fun h => hh ((hiff.mpr h).symm ▸ t.property)
    simp [hn,val]
def wedgeRow {k} (i : Fin 28) (l : Row (IncTuple k)) : Row (IncTuple (k+1)) := (List.ofFn (fun j => l.flatMap (insertAt i j))).flatten
theorem wedgeRow_spec {k} (i : Fin 28) (l : Row (IncTuple k)) (t : IncTuple (k+1)) : val (wedgeRow i l) t = zWedge i (val l) t := by
  rw [wedgeRow,val_flatFin]; apply Finset.sum_congr rfl; intro j _
  change val (l.flatMap (insertAt i j)) t = if t.val j = i then (-1:ℤ)^j.val * val l (dropAt j t) else 0
  rw [val_flat]; simp_rw [val_insertAt]; by_cases h : t.val j = i
  · simp only [h,true_and,ite_true,val,←List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro p _; split <;> simp_all
  · simp [h]
private def twoTuple (i j : Fin 28) (h : i < j) : IncTuple 2 := ⟨![i,j],Fin.strictMono_iff_lt_succ.mpr (fun k => by fin_cases k; exact h)⟩
private noncomputable def pairEntry (g : Fin 24) (i j : Fin 28) : Row (IncTuple 2) := if h : i < j then if fastSplitEntry g i j = 0 then [] else [(twoTuple i j h,fastSplitEntry g i j)] else []
private theorem val_pairEntry (g : Fin 24) (i j : Fin 28) (t : IncTuple 2) : val (pairEntry g i j) t = if i = t.val 0 ∧ j = t.val 1 then zTwo g t else 0 := by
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
noncomputable def twoRow (g : Fin 24) := (List.ofFn (fun i : Fin 28 => (List.ofFn (pairEntry g i)).flatten)).flatten
private theorem twoRow_spec (g : Fin 24) (t : IncTuple 2) : val (twoRow g) t = zTwo g t := by
  simp only [twoRow,val_flatFin,val_pairEntry,ite_and]; simp
noncomputable def fourRow (p : Fin 28 × Fin 28 × Fin 24) := wedgeRow p.1 (wedgeRow p.2.1 (twoRow p.2.2))
theorem fourRow_spec (p : Fin 28 × Fin 28 × Fin 24) : val (fourRow p) = zFour p := by
  funext t; simp only [fourRow,wedgeRow_spec,zFour,zThree]; congr 2; funext u; rw [wedgeRow_spec]; congr 2; funext s; exact twoRow_spec _ _
end F4Sp3Sp1InstantonComplex.FourSparse
