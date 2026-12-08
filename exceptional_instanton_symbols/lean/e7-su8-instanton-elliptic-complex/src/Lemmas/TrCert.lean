import Lemmas.TrPullEntry
namespace E7Su8InstantonComplex
noncomputable section
def trPartner (g : Fin 63) : Fin 63 := if h : g.val<35 then ⟨g.val+28,by omega⟩ else ⟨g.val-28,by omega⟩
def trMix {M : Type*} [AddCommGroup M] (f : Fin 63 → M) (g : Fin 63) : M := if g.val<7 then f g else if g.val<35 then f g - f (trPartner g) else f (trPartner g) + f g
def trPhase (g : Fin 63) : ℤ × ℤ := if 7≤g.val ∧ g.val<35 then (2,0) else (0,2)
def trCheck (g : Fin 63) (i j : Fin 70) : Bool := i ≥ j || (let b := trMix (fun s => splitEntry s i j) g; let p := trPhase g; trR g i j == p.1*b && trI g i j == p.2*b)
abbrev trSc (g : Fin 63) : ℂ := ((trPhase g).1 : ℂ) + ((trPhase g).2 : ℂ)*Complex.I
abbrev trP (g : Fin 63) := trPull trSplitE 2 (trCast (su8Form g))
theorem trMixOfCheck (hc : ∀ g i j, trCheck g i j = true) (g : Fin 63) : trP g = trSc g • trMix splitForm g := by
  funext t
  have h := hc g (t.val 0) (t.val 1)
  have he := t.property (by decide : (0:Fin 2) < 1)
  simp [trCheck,not_le.mpr he] at h
  unfold trP; rw [trPullEntry,h.1,h.2]; change _ = _ * (trMix splitForm g t)
  unfold trMix trSc; split_ifs <;> simp [splitForm] <;> ring
end
end E7Su8InstantonComplex
