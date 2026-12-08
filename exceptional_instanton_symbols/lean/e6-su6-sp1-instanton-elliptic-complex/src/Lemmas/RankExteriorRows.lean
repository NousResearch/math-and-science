import Lemmas.SplitDefs
namespace E6Su6Sp1InstantonComplex.RankExterior
abbrev U := Fin 40
abbrev G := Fin 38
abbrev Ix := U × U × G
abbrev Row (A : Type*) := List (A × ℤ)
def val {A : Type*} [DecidableEq A] (l : Row A) (a : A) := (l.map (fun p => if p.1 = a then p.2 else 0)).sum
private theorem expand {k : ℕ} (x : U → ℂ) (a : CF k) : cwedge x a = ∑ i, x i • cwedge (Pi.single i (1:ℂ)) a := by
  ext t
  simp only [cwedge,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
  simp [Pi.single_apply,ite_mul,mul_ite,mul_comm,mul_left_comm,mul_assoc]
theorem succ_rows {k : ℕ} {I : Type*} (v : I → CF k) : csucc (Submodule.span ℂ (Set.range v)) = Submodule.span ℂ (Set.range (fun p : U × I => cwedge (Pi.single p.1 (1:ℂ)) (v p.2))) := by
  apply le_antisymm
  · apply iSup_le; intro x
    rw [Submodule.map_le_iff_le_comap,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change cwedge x (v i) ∈ Submodule.span ℂ (Set.range (fun p : U × I => cwedge (Pi.single p.1 (1:ℂ)) (v p.2)))
    rw [expand]; apply Submodule.sum_mem; intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j,i),rfl⟩)
  · apply Submodule.span_le.mpr; rintro _ ⟨⟨j,i⟩,rfl⟩
    exact Submodule.mem_iSup_of_mem (Pi.single j (1:ℂ)) (Submodule.mem_map_of_mem (Submodule.subset_span ⟨i,rfl⟩))
def zWedge {k : ℕ} (i : U) (a : IncTuple k → ℤ) (t : IncTuple (k+1)) : ℤ := ∑ j : Fin (k+1), if t.1 j = i then (-1:ℤ)^j.val * a ⟨t.1 ∘ j.succAbove,t.2.comp (Fin.strictMono_succAbove j)⟩ else 0
theorem zWedge_spec {k : ℕ} (i : U) (a : IncTuple k → ℤ) : cwedge (Pi.single i (1:ℂ)) (fun t => (a t : ℂ)) = fun t => (zWedge i a t : ℂ) := by
  ext t; simp only [cwedge,zWedge,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,Int.cast_sum]
  apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
def z2 (g : G) (t : IncTuple 2) := splitEntry g (t.1 0) (t.1 1)
def z3 (p : U × G) := zWedge p.1 (z2 p.2)
def z4 (p : Ix) := zWedge p.1 (z3 p.2)
theorem cubic_span : C3a = Submodule.span ℂ (Set.range (fun p t => (z3 p t : ℂ))) := by
  rw [C3a,C2a,succ_rows]; simp_rw [show splitForm = fun g t => (z2 g t : ℂ) from rfl,zWedge_spec]; rfl
theorem quartic_span : C4a = Submodule.span ℂ (Set.range (fun p t => (z4 p t : ℂ))) := by
  rw [C4a,cubic_span,succ_rows]; simp_rw [zWedge_spec]; rfl
private theorem val_flat {A B : Type*} [DecidableEq A] (l : List B) (f : B → Row A) (a : A) : val (l.flatMap f) a = (l.map (fun b => val (f b) a)).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.flatMap_cons,show ∀ m n : Row A, val (m++n) a = val m a + val n a by simp [val],List.map_cons,List.sum_cons,ih]
private theorem val_flatFin {A : Type*} [DecidableEq A] {n} (f : Fin n → Row A) (a : A) : val ((List.ofFn f).flatten) a = ∑ j, val (f j) a := by
  rw [List.flatten_eq_flatMap,val_flat,List.map_ofFn,List.sum_ofFn]; rfl
private def insertAt {k} (i : U) (j : Fin (k+1)) (p : IncTuple k × ℤ) : Row (IncTuple (k+1)) :=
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
def wedgeRow {k} (i : U) (l : Row (IncTuple k)) : Row (IncTuple (k+1)) := (List.ofFn (fun j => l.flatMap (insertAt i j))).flatten
theorem wedgeRow_spec {k} (i : U) (l : Row (IncTuple k)) (t : IncTuple (k+1)) : val (wedgeRow i l) t = zWedge i (val l) t := by
  rw [wedgeRow,val_flatFin]; apply Finset.sum_congr rfl; intro j _
  change val (l.flatMap (insertAt i j)) t = if t.val j = i then (-1:ℤ)^j.val * val l (dropAt j t) else 0
  rw [val_flat]; simp_rw [val_insertAt]; by_cases h : t.val j = i
  · simp only [h,true_and,ite_true,val,←List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro p _; split <;> simp_all
  · simp [h]
def twoTuple (i j : U) (h : i < j) : IncTuple 2 := ⟨![i,j],Fin.strictMono_iff_lt_succ.mpr (fun k => by fin_cases k; exact h)⟩
private def pairEntry (g : G) (i j : U) : Row (IncTuple 2) := if h : i < j then if splitEntry g i j = 0 then [] else [(twoTuple i j h,splitEntry g i j)] else []
private theorem val_pairEntry (g : G) (i j : U) (t : IncTuple 2) : val (pairEntry g i j) t = if i = t.val 0 ∧ j = t.val 1 then z2 g t else 0 := by
  unfold pairEntry; split <;> rename_i h
  · have he : twoTuple i j h = t ↔ i = t.val 0 ∧ j = t.val 1 := by
      constructor
      · rintro rfl; exact ⟨rfl,rfl⟩
      · rintro ⟨rfl,rfl⟩; apply Subtype.ext; funext a; fin_cases a <;> rfl
    split <;> rename_i hz
    · by_cases e : i = t.val 0 ∧ j = t.val 1
      · obtain ⟨rfl,rfl⟩ := e; simpa [val,z2] using hz.symm
      · simp [val,e]
    · simp [val,he]; split <;> simp_all [z2]
  · have hn : ¬(i = t.val 0 ∧ j = t.val 1) := by rintro ⟨rfl,rfl⟩; exact h (t.property (by decide : (0 : Fin 2) < 1))
    simp [val,hn]
def row2 (g : G) := (List.ofFn (fun i : U => (List.ofFn (pairEntry g i)).flatten)).flatten
theorem row2_spec (g : G) (t : IncTuple 2) : val (row2 g) t = z2 g t := by
  simp only [row2,val_flatFin,val_pairEntry,ite_and]; simp
def row3 (p : U × G) := wedgeRow p.1 (row2 p.2)
def row4 (p : Ix) := wedgeRow p.1 (row3 p.2)
theorem row3_spec (p : U × G) : val (row3 p) = z3 p := by
  funext t; rw [row3,wedgeRow_spec]; exact congrArg (fun a => zWedge p.1 a t) (funext (row2_spec p.2))
theorem row4_spec (p : Ix) : val (row4 p) = z4 p := by
  funext t; rw [row4,wedgeRow_spec]; exact congrArg (fun a => zWedge p.1 a t) (row3_spec _)
theorem quartic_sparse_span : C4a = Submodule.span ℂ (Set.range (fun p t => (val (row4 p) t : ℂ))) := by simp only [row4_spec,quartic_span]
end E6Su6Sp1InstantonComplex.RankExterior
