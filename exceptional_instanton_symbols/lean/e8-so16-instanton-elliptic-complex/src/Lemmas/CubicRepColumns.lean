import Lemmas.CubicEntries
import Lemmas.AxisCharacter
import Lemmas.SparseReplay
open private decode from Lemmas.XorCoordinates
namespace E8So16InstantonComplex
namespace CRep
abbrev Key := Fin 2097152
def key (i j k : CubAxis) : Key := ⟨i.val*16384+j.val*128+k.val, by omega⟩
lemma key_inj {i j k a b c : CubAxis} : key i j k = key a b c ↔ i=a ∧ j=b ∧ k=c := by
 constructor
 · intro h; have h' := congrArg Fin.val h; change _*16384+_*128+_ = _*16384+_*128+_ at h'; constructor
   · apply Fin.ext; omega
   constructor <;> apply Fin.ext <;> omega
 · rintro ⟨rfl,rfl,rfl⟩; rfl
def fastMask (y : CubAxis) := let a := y.val%64; let b := 2*a+(BitVec.ofNat 8 a).cpop.toNat%2; if y.val<64 then b else 255 ^^^ b
lemma fast_eq : ∀ a : CubAxis, fastMask a = splitMask a := by decide +kernel
def mate (g : Fin 120) (y : CubAxis) := unmask (symRow g (fastMask y))
def coeff (g : Fin 120) (y : CubAxis) := symCharacter g (BitVec.ofNat 8 (fastMask y))
set_option maxHeartbeats 2400000 in
private lemma mate_ok : ∀ (g : Fin 120) (y : CubAxis), fastMask (mate g y) = symRow g (fastMask y) := by decide +kernel
lemma qrule (x y : CubAxis) (g : Fin 120) : cubQ x y g = if x=mate g y then coeff g y else 0 := by
 change symEntry g (splitMask x) (splitMask y) = _
 rw [symCharacter_entry,← fast_eq x,← fast_eq y]; unfold coeff
 have he : fastMask x = symRow g (fastMask y) ↔ x=mate g y := by
   rw [← mate_ok]; constructor
   · intro h; simpa only [fast_eq,decode] using congrArg unmask h
   · exact congrArg fastMask
 simp only [he]
def admiss (d : Bool) (i j k : CubAxis) : Bool := decide (i<j ∧ j<k ∧ (d=false ∨ i≠0))
def emit (d : Bool) (i j k : CubAxis) (z : ℤ) : Option (Key × ℤ) := if admiss d i j k && (z != 0) then some (key i j k,z) else none
def hit (u : Key) (x : Option (Key × ℤ)) : ℤ := match x with | none => 0 | some (v,z) => if u=v then z else 0
lemma hit_emit (d : Bool) (i j k a b c : CubAxis) (z : ℤ) : hit (key i j k) (emit d a b c z) = if i=a ∧ j=b ∧ k=c then (if admiss d i j k then z else 0) else 0 := by
 by_cases h : i=a ∧ j=b ∧ k=c
 · obtain ⟨rfl,rfl,rfl⟩ := h; by_cases hz : z=0 <;> by_cases he : admiss d i j k = true <;> simp [emit,hit,hz,he]
 · by_cases hz : z=0 <;> by_cases he : admiss d a b c = true <;> simp [emit,hit,hz,he,key_inj,h]
def piece (s : Fin 3) (d : Bool) (p : Col 1) (y : CubAxis) :=
 let x := mate p.2 y; let z := coeff p.2 y
 match s.val with | 0 => emit d p.1 x y z | 1 => emit d x p.1 y (-z) | _ => emit d x y p.1 z
lemma sum3 (s : Fin 3) (d : Bool) (p : Col 1) (i j k : CubAxis) : (∑ y : CubAxis, hit (key i j k) (piece s d p y)) = if admiss d i j k then (match s.val with | 0 => if i=p.1 then cubQ j k p.2 else 0 | 1 => if j=p.1 then -(cubQ i k p.2) else 0 | _ => if k=p.1 then cubQ i j p.2 else 0) else 0 := by
 fin_cases s <;> simp only [piece,hit_emit]
 · rw [Finset.sum_eq_single k]
   · rw [qrule]; split_ifs <;> simp_all
   · intro b _ hb; simp [Ne.symm hb]
   · simp
 · rw [Finset.sum_eq_single k]
   · simp only [qrule]; split_ifs <;> simp_all
   · intro b _ hb; simp [Ne.symm hb]
   · simp
 · rw [Finset.sum_eq_single j]
   · rw [qrule]; split_ifs <;> simp_all
   · intro b _ hb; simp [Ne.symm hb]
   · simp
lemma flatval (l : List (Option (Key × ℤ))) (u : Key) : Sparse.val (l.filterMap id) u = (l.map (hit u)).sum := by
 induction l with
 | nil => rfl
 | cons p l ih => cases p with
   | none => simpa [List.filterMap_cons,hit] using ih
   | some p => obtain ⟨v,z⟩ := p; change (if u=v then z else 0)+_ = _+_; rw [ih]; rfl
lemma val_perm (X Y : Sparse.Row 2097152) (h : X.Perm Y) (u : Key) : Sparse.val X u = Sparse.val Y u := by
 induction h with
 | nil => rfl
 | cons p h ih => cases p; simp [Sparse.val,ih]
 | swap a b l => cases a; cases b; simp [Sparse.val]; omega
 | trans _ _ h1 h2 => exact h1.trans h2
def gen (d : Bool) (p : Col 1) : Sparse.Row 2097152 := (((List.ofFn (piece 0 d p) ++ List.ofFn (piece 1 d p) ++ List.ofFn (piece 2 d p)).filterMap id).mergeSort (fun a b => a.1 ≤ b.1))
theorem gen_val (d : Bool) (p : Col 1) (i j k : CubAxis) : Sparse.val (gen d p) (key i j k) = if admiss d i j k then cubZ i j k p else 0 := by
 unfold gen; rw [val_perm _ _ (List.mergeSort_perm _ _),flatval]
 simp only [List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
 rw [sum3,sum3,sum3]; simp only [cubZ]; split_ifs <;> simp_all
end CRep
open CRep
theorem cubic_rep_column_model (d : Bool) (p : Col 1) (i j k : CubAxis) : Sparse.val (gen d p) (key i j k) = if admiss d i j k then cubZ i j k p else 0 := gen_val d p i j k
end E8So16InstantonComplex
