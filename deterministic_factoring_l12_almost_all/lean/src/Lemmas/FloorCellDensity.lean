import Mathlib
namespace V7
noncomputable section
/-- The floor map on the odd residues modulo the actual M=2^(bitLen(p)+2). -/
def floorModulus (p : ℕ) := 2^(p.size+2)
instance (p : ℕ) : NeZero (floorModulus p) := ⟨by dsimp [floorModulus];positivity⟩
def floorCell {p : ℕ} (u : (ZMod (floorModulus p))ˣ) : ZMod p := ((p*(u:ZMod (floorModulus p)).val/floorModulus p : ℕ) : ZMod p)
theorem floorCellDensity (p : ℕ) [NeZero p] (T : Finset (ZMod p)) :
  2*T.card ≤ (Finset.univ.filter (fun u : (ZMod (floorModulus p))ˣ => floorCell u ∈ T)).card := by
  classical
  let M := floorModulus p
  have hp : 0 < p := NeZero.pos p
  have h4 : 4*p<M := by dsimp [M,floorModulus];rw [pow_add];norm_num; nlinarith [Nat.lt_size_self p]
  let t (x : ZMod p) := x.val*M/p
  let z (x : ZMod p) (b : Fin 2) := 2*((t x+1)/2)+1+2*b.val
  have ho (x) (b) : Odd (z x b) := ⟨((t x+1)/2)+b.val,by dsimp [z];ring⟩
  let u (x : ZMod p) (b : Fin 2) : (ZMod M)ˣ := ZMod.unitOfCoprime (z x b) ((Nat.coprime_two_right.mpr (ho x b)).pow_right _)
  have halfBounds (x : ZMod p) (b : Fin 2) : t x < z x b ∧ z x b ≤ t x+4 := by have := b.isLt;dsimp [z];omega
  have hbounds (x : ZMod p) (b : Fin 2) : x.val*M ≤ p*z x b ∧ p*z x b < (x.val+1)*M := by
    obtain ⟨hl,hu⟩ := halfBounds x b
    have H := Nat.lt_mul_div_succ (x.val*M) hp
    have H' := Nat.div_mul_le_self (x.val*M) p
    change x.val*M < p*(t x+1) at H;change t x*p ≤ x.val*M at H'
    constructor
    · exact H.le.trans (Nat.mul_le_mul_left p hl)
    · have h := Nat.mul_le_mul_left p hu;nlinarith
  have hval (x : ZMod p) (b : Fin 2) : ((u x b : (ZMod M)ˣ) : ZMod M).val = z x b := by
    rw [show ((u x b : (ZMod M)ˣ) : ZMod M) = (z x b:ℕ) from ZMod.coe_unitOfCoprime ..,ZMod.val_natCast,Nat.mod_eq_of_lt]
    have hx := ZMod.val_lt x
    have h := (hbounds x b).2.trans_le (Nat.mul_le_mul_right M (show x.val+1 ≤ p from hx))
    exact (Nat.mul_lt_mul_left hp).mp h
  have hf (x : ZMod p) (b : Fin 2) : floorCell (u x b) = x := by
    unfold floorCell
    rw [hval x b,Nat.div_eq_of_lt_le (hbounds x b).1 (hbounds x b).2,ZMod.natCast_zmod_val]
  let f (z : ZMod p × Fin 2) := u z.1 z.2
  let D := T.product (Finset.univ : Finset (Fin 2))
  let B := Finset.univ.filter (fun u : (ZMod M)ˣ => floorCell u ∈ T)
  have maps : Set.MapsTo f (↑D) (↑B) := by
    intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hf x.1 x.2) ▸ (Finset.mem_product.mp (show x ∈ D from hx)).1⟩
  have inj : Function.Injective f := by
    intro ⟨x,b⟩ ⟨y,c⟩ h
    have he := congrArg floorCell h
    change floorCell (u x b) = floorCell (u y c) at he
    rw [hf,hf] at he;subst y
    have e := congrArg (fun v : (ZMod M)ˣ => (v:ZMod M).val) h
    change ((u x b : (ZMod M)ˣ) : ZMod M).val = ((u x c : (ZMod M)ˣ) : ZMod M).val at e
    rw [hval,hval] at e
    have hb : b=c := Fin.ext (by dsimp only [z] at e;omega)
    rw [hb]
  change 2*T.card ≤ B.card
  have hd : D.card=T.card*2 := (Finset.card_product T (Finset.univ : Finset (Fin 2))).trans (by simp)
  rw [Nat.mul_comm,← hd];exact Finset.card_le_card_of_injOn f maps inj.injOn
end
end V7
