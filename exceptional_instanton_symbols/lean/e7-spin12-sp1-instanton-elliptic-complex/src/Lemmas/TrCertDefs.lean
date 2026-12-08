import Lemmas.TrPullEntry
namespace E7Spin12Sp1InstantonComplex
noncomputable section
def trOld (g : Fin 69) : Fin 69 := ([0,21,38,51,60,65,1,2,11,12,3,4,13,14,5,6,15,16,7,8,17,18,9,10,19,20,22,23,30,31,24,25,32,33,26,27,34,35,28,29,36,37,39,40,45,46,41,42,47,48,43,44,49,50,52,53,56,57,54,55,58,59,61,62,63,64,66,67,68] : List (Fin 69)).getD g.val 0
def trRoot (b : Fin 15) (s : Fin 4) : Fin 69 := ⟨6+4*b.val+s.val,by omega⟩
def trBlock (g : Fin 69) : Fin 15 := ⟨((g.val-6)/4)%15,by omega⟩
def trSlot (g : Fin 69) : Fin 4 := ⟨(g.val-6)%4,by omega⟩
def trHad {M : Type*} [AddCommGroup M] (s : Fin 4) (a b c d : M) : M := match s with
  | 0 => a+b+c+d | 1 => a-b+c-d | 2 => a+b-c-d | 3 => a-b-c+d
def trMix {M : Type*} [AddCommGroup M] (f : Fin 69 → M) (g : Fin 69) : M := if g.val < 6 ∨ g = 66 then f g else if g.val < 66 then let v := fun s => f (trRoot (trBlock g) s); trHad (trSlot g) (v 0) (v 1) (v 2) (v 3) else if g=67 then f 67-f 68 else f 67+f 68
def trPhase (g : Fin 69) : ℤ × ℤ := if g.val<6 ∨ g=66 then (0,2) else if g.val<66 then match trSlot g with | 0 => (2,0) | 1 => (0,2) | 2 => (0,2) | 3 => (-2,0) else if g=67 then (2,0) else (0,-2)
def trCheck (g : Fin 69) (i j : Fin 64) : Bool := i ≥ j || (let b := trMix (fun s => splitEntry s i j) g; let p := trPhase g; trRe (trOld g) i j == p.1*b && trIm (trOld g) i j == p.2*b)
theorem trPull_of_check (hc : ∀ g i j, trCheck g i j = true) (g : Fin 69) (t : IncTuple 2) : cpull splitE 2 (scalarCast (trForm (trOld g))) t = ((trPhase g).1 + (trPhase g).2 * Complex.I) * (trMix (fun s => splitEntry s (t.val 0) (t.val 1)) g : ℤ) := by
  have h := hc g (t.val 0) (t.val 1)
  have he := t.property (by decide : (0:Fin 2) < 1)
  simp [trCheck,not_le.mpr he] at h
  rw [trPullEntry,h.1,h.2]; push_cast; ring
end
end E7Spin12Sp1InstantonComplex
