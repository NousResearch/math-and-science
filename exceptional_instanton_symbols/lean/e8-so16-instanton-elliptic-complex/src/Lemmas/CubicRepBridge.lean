import Lemmas.CubicRepColumns
import Lemmas.QuarticBlocks
open private qhom mass_step colsDrop from Lemmas.QuarticBlocks
namespace E8So16InstantonComplex.CRep
def weight (p : Col 1) : Weight 3 := fun i => ⟨(fastMask p.1 >>> i.val)%2 + (quarticRelMass p.2 i).val,by have := (quarticRelMass p.2 i).isLt; omega⟩
lemma weight_eq (p : Col 1) (t : IncTuple 3) (h : wedgeCol 1 p t ≠ 0) (i : Fin 8) : mass t i = (weight p i).val := by
 have e := mass_step p.1 _ t h _ (qhom p.2) i
 simpa only [weight,qbit,fast_eq] using e
def accum (f : Fin 8 → ℕ) := (List.ofFn (fun i : Fin 8 => (f i) <<< i.val)).sum
def axisFor (w : Weight 3) (g : Fin 120) := unmask (accum fun i => (w i).val-(quarticRelMass g i).val)
private lemma sumBits : ∀ a : CubAxis, unmask (accum (fun i => (fastMask a >>> i.val)%2)) = a := by decide +kernel
lemma axisFor_eq (p : Col 1) : axisFor (weight p) p.2 = p.1 := by
 unfold axisFor; simp only [weight,Nat.add_sub_cancel]; apply sumBits
def cols (w : Weight 3) : List (Col 1) := (List.finRange 120).filterMap fun g => let p : Col 1 := (axisFor w g,g); if weight p = w then some p else none
lemma mem_cols (p : Col 1) (w : Weight 3) : p ∈ cols w ↔ weight p = w := by
 unfold cols; rw [List.mem_filterMap]; constructor
 · rintro ⟨g,_,h⟩; dsimp only at h; split at h <;> simp_all
 · rintro rfl; refine ⟨p.2,List.mem_finRange _,?_⟩; simp [axisFor_eq]
def idx (t : IncTuple 3) := key (t.1 0) (t.1 1) (t.1 2)
lemma good (d : Bool) (t : IncTuple 3) : admiss d (t.1 0) (t.1 1) (t.1 2) = true ↔ notDeleted d t := by
 have h : t.val 0 < t.val 1 := t.2 (by decide : (0 : Fin 3) < 1)
 have h' : t.val 1 < t.val 2 := t.2 (by decide : (1 : Fin 3) < 2)
 simp only [admiss,decide_eq_true_eq,h,h',true_and,notDeleted]; constructor
 · rintro (he|he); exact Or.inl he
   right; intro j; fin_cases j <;> simp_all <;> omega
 · rintro (he|he); exact Or.inl he; exact Or.inr (he 0)
lemma block_eq (d : Bool) (w : Weight 3) (t : IncTuple 3) (p : Col 1) : blockMatrix 1 d w t p = if weight p = w then (Sparse.val (gen d p) (idx t) : ℂ) else 0 := by
 classical
 simp only [blockMatrix,rowFilter,LinearMap.coe_mk,AddHom.coe_mk]
 unfold idx; rw [gen_val]
 by_cases hz : wedgeCol 1 p t = 0
 · have hc : cubZ (t.1 0) (t.1 1) (t.1 2) p = 0 := by rw [cubic_entry] at hz; exact_mod_cast hz
   simp [hz,hc]
 · have he : (∀ i, mass t i = (w i).val) ↔ weight p = w := by
     constructor
     · intro H; funext i; exact Fin.ext ((weight_eq p t hz i).symm.trans (H i))
     · rintro rfl; exact weight_eq p t hz
   rw [cubic_entry]; simp only [he,good]; split_ifs <;> simp_all
lemma key_surj (u : Key) : ∃ i j k, key i j k = u := by
 refine ⟨⟨u.val/16384,by omega⟩,⟨(u.val/128)%128,by omega⟩,⟨u.val%128,by omega⟩,?_⟩
 apply Fin.ext; change _/16384*16384+(_/128%128)*128+_%128 = _; omega
lemma mkT (i j k : CubAxis) (h : i<j) (h' : j<k) : ∃ t : IncTuple 3, idx t = key i j k := by
 let t : IncTuple 3 := ⟨![i,j,k],Fin.strictMono_iff_lt_succ.mpr (by intro a; fin_cases a <;> assumption)⟩
 exact ⟨t,rfl⟩
def rows (d : Bool) (w : Weight 3) := (cols w).map (gen d)
def atCol (d : Bool) (w : Weight 3) (a : Fin (rows d w).length) := (cols w).get ⟨a.val,by simpa only [rows,List.length_map] using a.isLt⟩
lemma atCol_mem (d : Bool) (w : Weight 3) (a) : atCol d w a ∈ cols w := List.get_mem _ _
lemma atCol_surj (d : Bool) (w : Weight 3) (p : Col 1) (hp : p ∈ cols w) : ∃ a, atCol d w a = p := by
 obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp; exact ⟨⟨i.val,by simpa only [rows,List.length_map] using i.isLt⟩,hi⟩
lemma mat_eval (d : Bool) (w : Weight 3) (a) (u : Key) : Sparse.mat (rows d w) a u = (Sparse.val (gen d (atCol d w a)) u : ℂ) := by
 change (Sparse.val (((cols w).map (gen d))[a.val]) u : ℂ) = _
 rw [List.getElem_map]; rfl
theorem block_rank (d : Bool) (w : Weight 3) : (blockMatrix 1 d w).rank = (Sparse.mat (rows d w)).rank := by
 classical
 let A := blockMatrix 1 d w
 let B := Sparse.mat (rows d w)
 have e1 : A.rank = (A.submatrix id (atCol d w)).rank := by
   apply colsDrop; intro p; by_cases h : p ∈ cols w
   · obtain ⟨a,ha⟩ := atCol_surj d w p h; exact Or.inr ⟨a,Or.inl (by rw [ha])⟩
   · left; funext t; change blockMatrix 1 d w t p = 0; rw [block_eq,ite_eq_right (fun he => h ((mem_cols p w).mpr he))]
 have e2 : (A.submatrix id (atCol d w)).transpose = B.submatrix id idx := by
   ext a t; change blockMatrix 1 d w t (atCol d w a) = Sparse.mat (rows d w) a (idx t)
   rw [block_eq,ite_eq_left ((mem_cols _ _).mp (atCol_mem d w a)),mat_eval]
 have e3 : B.rank = (B.submatrix id idx).rank := by
   apply colsDrop; intro u; obtain ⟨i,j,k,rfl⟩ := key_surj u
   by_cases hh : i<j ∧ j<k
   · obtain ⟨t,ht⟩ := mkT i j k hh.1 hh.2; exact Or.inr ⟨t,Or.inl (by rw [ht])⟩
   · left; funext a; change Sparse.mat (rows d w) a (key i j k) = 0; rw [mat_eval,gen_val]; simp [admiss]; intro h1 h2; exact (hh ⟨h1,h2⟩).elim
 exact e1.trans ((Matrix.rank_transpose _).symm.trans ((congrArg Matrix.rank e2).trans e3.symm))
end E8So16InstantonComplex.CRep
namespace E8So16InstantonComplex
theorem cubic_rep_replay (d : Bool) (w : Weight 3) (s : List CRep.Key) (r : ℕ) (h : Sparse.replay s (CRep.rows d w) = some r) : (blockMatrix 1 d w).rank = r := (CRep.block_rank d w).trans (Sparse.matrix_rank_of_replay _ s r h)
end E8So16InstantonComplex
