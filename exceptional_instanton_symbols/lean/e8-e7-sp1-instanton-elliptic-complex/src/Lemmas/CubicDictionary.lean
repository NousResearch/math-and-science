import Lemmas.RankRows
import Lemmas.SparseReplay
namespace E8E7Sp1InstantonComplex.CubicDictionary
abbrev U := Fin 112
abbrev G := Fin 136
abbrev ZRow (α : Type*) := List (α × ℤ)
def val {α : Type*} [DecidableEq α] (r : ZRow α) (a : α) : ℤ := (r.map (fun p => if p.1 = a then p.2 else 0)).sum
private theorem val_flat {A B : Type*} [DecidableEq A] (l : List B) (f : B → ZRow A) (a : A) : val (l.flatMap f) a = (l.map (fun b => val (f b) a)).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.flatMap_cons,show ∀ m n : ZRow A, val (m++n) a = val m a + val n a by simp [val],List.map_cons,List.sum_cons,ih]
private theorem val_flatFin {A : Type*} [DecidableEq A] {n} (f : Fin n → ZRow A) (a : A) : val ((List.ofFn f).flatten) a = ∑ j, val (f j) a := by
  rw [List.flatten_eq_flatMap,val_flat,List.map_ofFn,List.sum_ofFn]; rfl
def zWedge {k : ℕ} (a : U) (v : IncTuple k → ℤ) (t : IncTuple (k+1)) : ℤ := ∑ j : Fin (k+1), if t.1 j = a then (-1:ℤ)^j.val * v ⟨t.1 ∘ j.succAbove,t.2.comp (Fin.strictMono_succAbove j)⟩ else 0
lemma zWedge_spec {k : ℕ} (a : U) (v : IncTuple k → ℤ) : cwedge k (axis a) (fun t => (v t : ℂ)) = fun t => (zWedge a v t : ℂ) := by
  funext t; simp only [cwedge,zWedge,LinearMap.coe_mk,AddHom.coe_mk,axis,Pi.single_apply,Int.cast_sum]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp_all
private def insertAt {k} (i : U) (j : Fin (k+1)) (p : IncTuple k × ℤ) : ZRow (IncTuple (k+1)) :=
  let f := j.insertNth (α:=fun _ => U) i p.1.val
  if h : StrictMono f then [(⟨f,h⟩,(-1:ℤ)^j.val * p.2)] else []
private def dropAt {k} (j : Fin (k+1)) (t : IncTuple (k+1)) : IncTuple k := ⟨j.removeNth t.val,t.property.comp (Fin.strictMono_succAbove j)⟩
private theorem val_insertAt {k} (i : U) (j : Fin (k+1)) (p : IncTuple k × ℤ) (t : IncTuple (k+1)) : val (insertAt i j p) t = if t.val j = i ∧ p.1 = dropAt j t then (-1:ℤ)^j.val * p.2 else 0 := by
  have hiff : j.insertNth (α:=fun _ => U) i p.1.val = t.val ↔ t.val j = i ∧ p.1 = dropAt j t := by
    rw [Fin.insertNth_eq_iff]; simp only [eq_comm (a:=i),Subtype.ext_iff,dropAt]
  unfold insertAt; dsimp only; split <;> rename_i hh
  · have hh' : (⟨j.insertNth i p.1.val,hh⟩ : IncTuple (k+1)) = t ↔ t.val j = i ∧ p.1 = dropAt j t := Subtype.ext_iff.trans hiff
    simp only [val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hh']
  · have hn : ¬ (t.val j = i ∧ p.1 = dropAt j t) := fun h => hh ((hiff.mpr h).symm ▸ t.property)
    simp [hn,val]
def wedgeRow {k} (i : U) (l : ZRow (IncTuple k)) : ZRow (IncTuple (k+1)) := (List.ofFn (fun j => l.flatMap (insertAt i j))).flatten
lemma wedgeRow_spec {k} (i : U) (l : ZRow (IncTuple k)) (t : IncTuple (k+1)) : val (wedgeRow i l) t = zWedge i (val l) t := by
  rw [wedgeRow,val_flatFin]; apply Finset.sum_congr rfl; intro j _
  change val (l.flatMap (insertAt i j)) t = if t.val j = i then (-1:ℤ)^j.val * val l (dropAt j t) else 0
  rw [val_flat]; simp_rw [val_insertAt]; by_cases h : t.val j = i
  · simp only [h,true_and,ite_true,val,←List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro p _; split <;> simp_all
  · simp [h]
def q (g : G) (i j : U) := bSign i * splitOp g (flipIx i) j
def twoTuple (i j : U) (h : i < j) : IncTuple 2 := ⟨![i,j],Fin.strictMono_iff_lt_succ.mpr (fun k => by fin_cases k; exact h)⟩
private def pairEntry (g : G) (i j : U) : ZRow (IncTuple 2) := if h : i < j then if q g i j = 0 then [] else [(twoTuple i j h,q g i j)] else []
private theorem val_pairEntry (g : G) (i j : U) (t : IncTuple 2) : val (pairEntry g i j) t = if i = t.val 0 ∧ j = t.val 1 then q g (t.val 0) (t.val 1) else 0 := by
  unfold pairEntry; split <;> rename_i h
  · have he : twoTuple i j h = t ↔ i = t.val 0 ∧ j = t.val 1 := by
      constructor
      · rintro rfl; exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩; apply Subtype.ext; funext a; fin_cases a <;> rfl
    split <;> rename_i hz
    · by_cases e : i = t.val 0 ∧ j = t.val 1
      · obtain ⟨rfl,rfl⟩ := e; simpa [val] using hz.symm
      · simp [val,e]
    · simp [val,he]; split <;> simp_all
  · have hn : ¬(i = t.val 0 ∧ j = t.val 1) := by rintro ⟨rfl,rfl⟩; exact h (t.property (by decide : (0 : Fin 2) < 1))
    simp [val,hn]
def twoRow (g : G) := (List.ofFn (fun i : U => (List.ofFn (pairEntry g i)).flatten)).flatten
lemma twoRow_spec (g : G) (t : IncTuple 2) : val (twoRow g) t = q g (t.val 0) (t.val 1) := by simp only [twoRow,val_flatFin,val_pairEntry,ite_and]; simp
def keep (d : Bool) (t : IncTuple 3) : Bool := !d || decide (t.val 0 ≠ 0)
def clip (d : Bool) (r : ZRow (IncTuple 3)) := r.filter (fun p => keep d p.1)
lemma clip_val (d : Bool) (r : ZRow (IncTuple 3)) (t : IncTuple 3) : val (clip d r) t = if keep d t then val r t else 0 := by
  induction r with
  | nil => simp [clip,val]
  | cons p r ih => by_cases hp : keep d p.1 <;> by_cases ht : keep d t <;> by_cases e : p.1=t <;> simp_all [clip,val]
private lemma keep_iff (d : Bool) (t : IncTuple 3) : keep d t = true ↔ notDeleted d t := by
  have ht : t.val 0 ≠ 0 ↔ ∀ j, t.val j ≠ 0 := by
    constructor
    · intro h j hj; apply h; apply le_antisymm _ (Fin.zero_le _); exact (t.2.monotone (Fin.zero_le j)).trans hj.le
    · exact fun h => h 0
  cases d <;> simp [keep,notDeleted,ht]
abbrev P (e : Bool) := U × Fin (RankRows.nG e)
def raw (e d : Bool) (p : P e) := clip d (wedgeRow p.1 (twoRow (RankRows.gen e p.2)))
lemma col_spec (e d : Bool) (p : P e) : (RankRows.cub e d).col p = fun t => (val (raw e d p) t : ℂ) := by
  classical
  let g := RankRows.gen e p.2
  have h2 : splitForm g = fun s => (val (twoRow g) s : ℂ) := by funext s; rw [twoRow_spec]; rfl
  funext t; change (if notDeleted d t then cwedge 2 (axis p.1) (splitForm g) t else 0) = _
  rw [h2,zWedge_spec,raw,clip_val,wedgeRow_spec]; by_cases h : keep d t = true
  · simp [h,(keep_iff d t).mp h,g]
  · simp [h,mt (keep_iff d t).mpr h]
end E8E7Sp1InstantonComplex.CubicDictionary
