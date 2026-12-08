import Lemmas.SplitDefs
namespace E7Spin12Sp1InstantonComplex
namespace AxisTable
def uv (g : Fin 69) := pairs15.getD ((g.val-6)/4) (0,1)
def compMask (j : Fin 64) := 63 ^^^ smask j
def tag (j : Fin 64) := (smask j,j.val%2)
def dest (g : Fin 69) (j : Fin 64) : ℕ × ℕ :=
  let m := compMask j; let t := j.val%2
  if g.val<6 then (m,1-t) else if g.val<66 then (m ^^^ (1 <<< (uv g).1) ^^^ (1 <<< (uv g).2),1-t) else if g.val=66 then (m,1-t) else (m,t)
def coeff (g : Fin 69) (j : Fin 64) : ℤ :=
  let m := compMask j; let t := j.val%2; let a := g.val-6
  let β := -(paritySign t) * paritySign (pop6 (smask j &&& 21))
  β * (if g.val<6 then paritySign (sbit m g.val) else if g.val<66 then if sbit m (uv g).1 = a%4/2 ∧ sbit m (uv g).2 = a%2 then paritySign (pop6 (m &&& ((1 <<< (uv g).1)-1)) + pop6 (m &&& ((1 <<< (uv g).2)-1))) else 0 else if g.val=66 then paritySign (1-t) else if 1-t=g.val-67 then 1 else 0)
def destIx (g : Fin 69) (j : Fin 64) : Fin 64 := Fin.ofNat 64 ((dest g j).1/2*2+(dest g j).2)
private lemma entryTag (g : Fin 69) (i j : Fin 64) : splitEntry g i j = if tag i = dest g j then coeff g j else 0 := by
  by_cases h : g.val<6 <;> by_cases k : g.val<66 <;> by_cases l : g.val=66 <;> simp only [splitEntry,tag,dest,coeff,uv,compMask,h,k,l,ite_true,ite_false,Prod.mk.injEq,mul_ite,mul_zero]
  all_goals split_ifs <;> simp_all
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem dest_valid : ∀ (g : Fin 69) (j : Fin 64), tag (destIx g j) = dest g j := by decide +kernel
private theorem tag_inj : ∀ i j : Fin 64, tag i = tag j → i=j := by decide +kernel
theorem entry (g : Fin 69) (i j : Fin 64) : splitEntry g i j = if i = destIx g j then coeff g j else 0 := by
  rw [entryTag, ← dest_valid]
  have he : tag i = tag (destIx g j) ↔ i = destIx g j := ⟨tag_inj _ _,fun h => congrArg tag h⟩
  simp only [he]
end AxisTable
end E7Spin12Sp1InstantonComplex
