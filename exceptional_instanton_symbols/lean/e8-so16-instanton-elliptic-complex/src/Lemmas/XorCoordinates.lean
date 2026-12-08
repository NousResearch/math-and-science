import Lemmas.PullForms
import Lemmas.OrbitMask
namespace E8So16InstantonComplex
private abbrev EvenMask := {z : Fin 256 // pop8 z.val % 2 = 0}
private theorem validMask : ∀ i : Fin 128, splitMask i < 256 ∧ pop8 (splitMask i) % 2 = 0 := by decide +kernel
private def mkMask (i : Fin 128) : EvenMask := ⟨⟨splitMask i,(validMask i).1⟩,(validMask i).2⟩
private theorem mkMask_inj : Function.Injective mkMask := by
  intro i j h
  have e : splitMask i = splitMask j := congrArg (fun z : EvenMask => z.1.val) h
  apply (orbit_distance_zero_iff i j).mp
  rw [e,Nat.xor_self]; decide
private theorem evenCard : Fintype.card EvenMask = 128 := by decide +kernel
private noncomputable def maskEquiv : Fin 128 ≃ EvenMask := Equiv.ofBijective mkMask ((Fintype.bijective_iff_injective_and_card _).mpr ⟨mkMask_inj,by rw [Fintype.card_fin,evenCard]⟩)
def unmask (s : ℕ) : Fin 128 := Fin.ofNat 128 (if s < 128 then s/2 else (s ^^^ 255)/2+64)
private theorem decode : ∀ i : Fin 128, unmask (splitMask i) = i := by decide +kernel
private theorem encode (z : EvenMask) : splitMask (unmask z.val.val) = z.val.val := by
  obtain ⟨i,rfl⟩ := maskEquiv.surjective z
  change splitMask (unmask (splitMask i)) = splitMask i
  rw [decode]
private theorem parity : ∀ a b : Fin 256, pop8 (a.val ^^^ b.val) % 2 = (pop8 a.val + pop8 b.val) % 2 := by decide +kernel
private theorem xor_even (i m : Fin 128) : pop8 (splitMask i ^^^ splitMask m) % 2 = 0 := by
  have h := parity ⟨_,(validMask i).1⟩ ⟨_,(validMask m).1⟩
  exact h.trans (by rw [Nat.add_mod, (validMask i).2, (validMask m).2])
def xorIdx (m i : Fin 128) := unmask (splitMask i ^^^ splitMask m)
lemma xorIdx_mask (m i : Fin 128) : splitMask (xorIdx m i) = splitMask i ^^^ splitMask m := encode ⟨⟨_,Nat.xor_lt_two_pow (n:=8) (validMask i).1 (validMask m).1⟩, xor_even i m⟩
lemma xorIdx_twice (m i : Fin 128) : xorIdx m (xorIdx m i) = i := by rw [xorIdx,xorIdx_mask,Nat.xor_xor_cancel_right,decode]
def xorPerm (m : Fin 128) : Equiv.Perm (Fin 128) := ⟨xorIdx m,xorIdx m,xorIdx_twice m,xorIdx_twice m⟩
def xorChange (m : Fin 128) : CV ≃ₗ[ℂ] CV := LinearEquiv.funCongrLeft ℂ ℂ (xorPerm m)
lemma xorChange_basis (m i : Fin 128) : xorChange m (csBasis i) = csBasis (xorIdx m i) := by
  ext j
  change csBasis i (xorIdx m j) = csBasis (xorIdx m i) j
  have h : xorIdx m j = i ↔ j = xorIdx m i := ⟨fun h => by rw [← h,xorIdx_twice],fun h => by rw [h,xorIdx_twice]⟩
  simp [csBasis,Pi.single_apply,h]
lemma pullOne_xor_axis (m : Fin 128) : pullOne (xorChange m) (axis 0) = axis m := by
  have hz : splitMask 0 = 0 := by decide +kernel
  have h0 : xorIdx m 0 = m := by rw [xorIdx,hz,Nat.zero_xor,decode]
  funext i; unfold pullOne; rw [xorChange_basis,Module.Basis.constr_basis]
  have he : xorIdx m i = 0 ↔ i = m := by
    constructor
    · intro h; exact (xorIdx_twice m i).symm.trans ((congrArg (xorIdx m) h).trans h0)
    · intro h; rw [h]; simpa only [h0] using xorIdx_twice m 0
  simp [axis,Pi.single_apply,he]
end E8So16InstantonComplex
