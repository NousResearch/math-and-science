import Lemmas.QuarticSparseColumns
import Lemmas.AxisCharacter
import Lemmas.SparseReplay
namespace E8So16InstantonComplex.QuarticSparse
open private fastOK from Lemmas.QuarticSparseColumns
open private decode from Lemmas.XorCoordinates
abbrev Key := Ax × Ax × Ax × Ax
abbrev Size := 268435456
def ix (t : Key) : Fin Size := ⟨t.1.val + 128*t.2.1.val + 16384*t.2.2.1.val + 2097152*t.2.2.2.val,by have := t.1.isLt; have := t.2.1.isLt; have := t.2.2.1.isLt; have := t.2.2.2.isLt; unfold Size; omega⟩
lemma ix_inj : Function.Injective ix := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
  have hz := congrArg Fin.val eq
  change a.val + 128*b.val + 16384*c.val + 2097152*d.val = e.val + 128*f.val + 16384*g.val + 2097152*h.val at hz
  have hb : ∀ x : Ax, x.val < 128 := fun x => x.isLt
  have hh : a=e ∧ b=f ∧ c=g ∧ d=h := by have := hb a; have := hb b; have := hb c; have := hb d; have := hb e; have := hb f; have := hb g; have := hb h; simp only [Fin.ext_iff]; omega
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hh; rfl
lemma ix_surj : Function.Surjective ix := by
  intro k; let p (n : ℕ) := Fin.ofNat 128 n
  refine ⟨(p k.val,p (k.val/128),p (k.val/128/128),p (k.val/128/128/128)),Fin.ext ?_⟩
  change k.val%128 + 128*(k.val/128%128) + 16384*(k.val/128/128%128) + 2097152*(k.val/128/128/128%128) = k.val
  have h : k.val < 268435456 := k.isLt; omega
inductive Slot | ab | ac | ad | bc | bd | cd deriving DecidableEq
namespace Slot
def put : Slot → Key → Key
 | .ab,(a,b,c,d) => (a,b,c,d)
 | .ac,(a,b,c,d) => (a,c,b,d)
 | .ad,(a,b,c,d) => (a,c,d,b)
 | .bc,(a,b,c,d) => (c,a,b,d)
 | .bd,(a,b,c,d) => (c,a,d,b)
 | .cd,(a,b,c,d) => (c,d,a,b)
def pull : Slot → Key → Key
 | .ab,(a,b,c,d) => (a,b,c,d)
 | .ac,(a,b,c,d) => (a,b,c,d) |> fun t => (t.1,t.2.2.1,t.2.1,t.2.2.2)
 | .ad,(a,b,c,d) => (a,d,b,c)
 | .bc,(a,b,c,d) => (b,c,a,d)
 | .bd,(a,b,c,d) => (b,d,a,c)
 | .cd,(a,b,c,d) => (c,d,a,b)
lemma eq_put (s : Slot) (k l : Key) : k = s.put l ↔ s.pull k = l := by cases s <;> simp [put,pull,Prod.ext_iff,and_comm,and_left_comm,and_assoc]
def sign : Slot → ℤ | .ac | .bd => -1 | _ => 1
end Slot
def good (d : Bool) (k : Key) := k.1 < k.2.1 ∧ k.2.1 < k.2.2.1 ∧ k.2.2.1 < k.2.2.2 ∧ (d=false ∨ k.1 ≠ 0)
instance (d k) : Decidable (good d k) := by unfold good; infer_instance
def mate (g : Gen) (j : Ax) := unmask (symRow g (fastMask j))
def coef (g : Gen) (j : Ax) : ℤ := let m := fastMask j; if fastMask (mate g j) = symRow g m then symCharacter g (BitVec.ofNat 8 m) else 0
lemma coefficient (g : Gen) (i j : Ax) : quarticRelZ g i j = if i = mate g j then coef g j else 0 := by
  change symEntry g (splitMask i) (splitMask j) = _
  rw [symCharacter_entry]; by_cases h : i = mate g j
  · subst i; simp [coef,fastOK]
  · have hn : splitMask i ≠ symRow g (splitMask j) := by intro e; exact h (by unfold mate; rw [fastOK,← e,decode])
    simp [hn,h]
end E8So16InstantonComplex.QuarticSparse
