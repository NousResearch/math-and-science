import Lemmas.StackMultiplicationFrame
import Lemmas.StackDivision
import Lemmas.StackBinarySubtraction
namespace V7.SL
open Block
inductive Bin where | add | sub | mul | div | mod deriving DecidableEq, Repr
def Bin.val : Bin → ℕ → ℕ → ℕ
  | .add => Nat.add | .sub => Nat.sub | .mul => Nat.mul | .div => Nat.div | .mod => Nat.mod
def store {k : ℕ} (s : ℕ) (v : Fin k → ℕ) : Mem (k+s) := Fin.append (fun i => (v i).bits) (fun _ => [])
theorem Bin.valSize (o : Bin) (a b : ℕ) : (o.val a b).size ≤ a.size+b.size+1 := by
  have ha := Nat.size_le.mp (le_refl a.size)
  have hb := Nat.size_le.mp (le_refl b.size)
  cases o with
  | add =>
    apply Nat.size_le.mpr
    have H := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_add_right a.size b.size)
    have J := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_add_left b.size a.size)
    change a+b < _; rw [pow_succ]; omega
  | mul =>
    have h : (a*b).size ≤ a.size+b.size := by
      apply Nat.size_le.mpr; rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_le ha hb.le (by positivity)
    exact h.trans (by omega)
  | sub => exact (Nat.size_le_size (Nat.sub_le a b)).trans (by omega)
  | div => exact (Nat.size_le_size (Nat.div_le_self a b)).trans (by omega)
  | mod => exact (Nat.size_le_size (Nat.mod_le a b)).trans (by omega)
structure Kernel where
  n : ℕ
  fit : n ≤ 8
  left : Fin n
  right : Fin n
  result : Fin n
  sep : left ≠ right
  run : Cmd n

def Bin.kernel : Bin → Kernel
  | .add => ⟨4, by decide, 0, 1, 0, by decide, Ripple.add⟩
  | .sub => ⟨4, by decide, 0, 1, 0, by decide, Ripple.sub.seq (clear 3)⟩
  | .mul => ⟨7, by decide, 4, 6, 0, by decide, .seq Block.Mul.mul ((clear 4).seq (clear 6))⟩
  | .div => ⟨8, by decide, 0, 1, 0, by decide, Division.divmod.seq (clear 1)⟩
  | .mod => ⟨8, by decide, 0, 1, 1, by decide, Division.divmod.seq (clear 0)⟩
abbrev blanks (n : ℕ) : Mem n := fun _ => []
abbrev Kernel.input (p : Kernel) (a b : ℕ) := wr (wr (blanks p.n) p.left a.bits) p.right b.bits
abbrev Kernel.output (p : Kernel) (z : ℕ) := wr (blanks p.n) p.result z.bits
private theorem transportMem {n : ℕ} {c : Cmd n} {s : ℕ} {m m' r r' : Mem n} (h : Runs c m s r) (ha : m = m') (hb : r = r') : Runs c m' s r' := ha ▸ hb ▸ h

theorem localRuns (o : Bin) (a b : ℕ) : Runs o.kernel.run (o.kernel.input a b) (100*(a.size+b.size+1)^2) (o.kernel.output (o.val a b)) := by
  cases o with
  | add =>
    have H := Ripple.addRuns a b
    apply transportMem (H.mono (by ring_nf; omega)) <;> funext i <;> fin_cases i <;> rfl
  | sub =>
    let M := Ripple.mem (a-b).bits [] [] (Ripple.flag (decide (a<b)))
    have C := clearRuns (3 : Fin 4) M
    have hc : (M 3).length ≤ 1 := by change (Ripple.flag _).length ≤ 1; unfold Ripple.flag; split <;> decide
    have H := (Ripple.subRuns a b).seq C
    apply transportMem (H.mono (by ring_nf; omega)) <;> funext i <;> fin_cases i <;> rfl
  | mul =>
    let M := Mul.store (a*b).bits [] [] [] a.bits [] b.bits
    have C := clearRuns (4 : Fin 7) M
    have D := clearRuns (6 : Fin 7) (wr M 4 [])
    have H := (Mul.mulRuns a b).seq (C.seq D)
    have hc : (M 4).length = a.size := Nat.size_eq_bits_len _
    have hd : (wr M 4 [] 6).length = b.size := Nat.size_eq_bits_len _
    apply transportMem (H.mono (by rw [hc,hd]; ring_nf; omega)) <;> funext i <;> fin_cases i <;> rfl
  | div =>
    have C := clearRuns (1 : Fin 8) (Division.outputs (a/b) (a%b))
    have H := (Division.divmodRuns a b).seq C
    have hc : ((Division.outputs (a/b) (a%b)) 1).length = (a%b).size := Nat.size_eq_bits_len _
    have h := Nat.size_le_size (Nat.mod_le a b)
    apply transportMem (H.mono (by rw [hc]; ring_nf; omega)) <;> funext i <;> fin_cases i <;> rfl
  | mod =>
    have C := clearRuns (0 : Fin 8) (Division.outputs (a/b) (a%b))
    have H := (Division.divmodRuns a b).seq C
    have hc : ((Division.outputs (a/b) (a%b)) 0).length = (a/b).size := Nat.size_eq_bits_len _
    have h := Nat.size_le_size (Nat.div_le_self a b)
    apply transportMem (H.mono (by rw [hc]; ring_nf; omega)) <;> funext i <;> fin_cases i <;> rfl
end V7.SL
