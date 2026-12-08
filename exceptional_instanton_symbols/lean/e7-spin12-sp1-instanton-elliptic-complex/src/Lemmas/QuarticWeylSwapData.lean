import Lemmas.AxisSymmetry
namespace E7Spin12Sp1InstantonComplex.QuarticWeyl
open AxisTable
def swN (q : Fin 5) (i : ℕ) := if i=q.val then q.val+1 else if i=q.val+1 then q.val else i
private def newMask (q : Fin 5) (i : Fin 64) := let m := smask i; m ^^^ (((sbit m q.val ^^^ sbit m (q.val+1))*3) <<< q.val)
def swI (q : Fin 5) (i : Fin 64) := Fin.ofNat 64 (newMask q i / 2 * 2 + i.val % 2)
def swS (q : Fin 5) (i : Fin 64) := paritySign ((i.val%2) + (sbit (smask i) q.val * sbit (smask i) (q.val+1)))
private def swG (q : Fin 5) (g : Fin 69) := Fin.ofNat 69 (if g.val < 6 then swN q g.val else if g.val < 66 then let a := g.val-6; let pr := uv g; let x := swN q pr.1; let y := swN q pr.2; 6 + 4*(pairs15.idxOf (min x y,max x y)) + (if x<y then a%4 else 2*(a%2)+a%4/2) else g.val)
private def gs (q : Fin 5) (g : Fin 69) := paritySign (sbit (([442721857769029239744,442721857770035871744,442721923739726905344,442992073746671468544,511897148045440057344] : List ℕ).getD q.val 0) g.val)
private def cert (q : Fin 5) := ∀ (g : Fin 69) (j : Fin 64), let h := swG q g; let i := destIx h j; destIx g (swI q j) = swI q i ∧ swS q i * swS q j * coeff g (swI q j) = gs q g * coeff h j
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem c0 : cert 0 := by unfold cert; decide +kernel
private theorem c1 : cert 1 := by unfold cert; decide +kernel
private theorem c2 : cert 2 := by unfold cert; decide +kernel
private theorem c3 : cert 3 := by unfold cert; decide +kernel
private theorem c4 : cert 4 := by unfold cert; decide +kernel
private theorem invol : ∀ q i, swI q (swI q i) = i := by decide +kernel
def swP (q : Fin 5) : Equiv.Perm (Fin 64) := ⟨swI q,swI q,invol q,invol q⟩
theorem swap_entries (q : Fin 5) (g : Fin 69) : ∃ (h : Fin 69) (s : ℤ), ∀ i j, swS q i * swS q j * splitEntry g (swP q i) (swP q j) = s * splitEntry h i j := by
  have hc : cert q := by fin_cases q <;> first | exact c0 | exact c1 | exact c2 | exact c3 | exact c4
  refine ⟨swG q g,gs q g,?_⟩; intro i j
  obtain ⟨hd,hc⟩ := hc g j
  simp only [entry]; change _ * (if swP q i = destIx g (swI q j) then _ else _) = _; rw [hd]
  change _ * (if swP q i = swP q (destIx (swG q g) j) then _ else _) = _
  simp only [Equiv.apply_eq_iff_eq]; split_ifs with h
  · subst i; exact hc
  · simp
end E7Spin12Sp1InstantonComplex.QuarticWeyl
