import Lemmas.AxisRankMatrix
namespace Spin10InstantonComplex
private theorem xorComm32 (a b c : Fin 32) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by rw [← Fin.xor_assoc (n:=5) rfl,Fin.xor_comm a b,Fin.xor_assoc (n:=5) rfl]
def rowXor : {k : ℕ} → (Fin k → Fin 32) → Fin 32
  | 0,_ => 0
  | n+1, f => f 0 ^^^ rowXor (fun i : Fin n => f i.succ)
private theorem xorDelete {n : ℕ} (f : Fin (n+1) → Fin 32) (j : Fin (n+1)) : rowXor f = f j ^^^ rowXor (f ∘ j.succAbove) := by
  induction n with
  | zero => fin_cases j; simp [rowXor]
  | succ n ih =>
    refine Fin.cases ?_ (fun p => ?_) j
    · rfl
    · change f 0 ^^^ rowXor (fun i => f i.succ) = f p.succ ^^^ ((f ∘ p.succ.succAbove) 0 ^^^ rowXor (fun i => (f ∘ p.succ.succAbove) i.succ))
      rw [ih (fun i => f i.succ) p]
      simpa [Function.comp_def] using xorComm32 (f 0) (f p.succ) (rowXor (fun i => f (p.succAbove i).succ))
def baseXor (g : SG) : Fin 32 := ⟨16+ g.elim 0 (fun p => (evenIdx16 (applyGamma p.1.1 (applyGamma p.1.2 0).1).1).val), by cases g with | none => decide | some p => change 16+ (evenIdx16 _).val < 32; omega⟩
private def raw (g : SG) (r c : Fin 32) : ℤ :=
  match g with
  | none => if c.val = r.val+16 then 1 else 0
  | some p => let b := applyGamma p.val.2 (evenBit5 ⟨c.val%16,Nat.mod_lt _ (by decide)⟩); let d := applyGamma p.val.1 b.1; if r.val < 16 ∧ 16 ≤ c.val ∧ r.val = (evenIdx16 d.1).val then b.2.2*d.2.2 else 0
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem base_xor : ∀ (g : SG) (r c : Fin 32), raw g r c ≠ 0 → r ^^^ c = baseXor g := by decide +kernel
def colXor : (n : ℕ) → tailIdx n → Fin 32
  | 0,g => baseXor g
  | n+1,(a,g) => a ^^^ colXor n g
theorem tailZ_xor_support (n : ℕ) (g : tailIdx n) (t : IncTuple (n+2)) (h : tailZ n g t ≠ 0) : rowXor t.val = colXor n g := by
  induction n with
  | zero =>
    have hb : raw g (t.val 0) (t.val 1) ≠ 0 := by cases g <;> exact h
    simpa [rowXor,colXor] using base_xor g (t.val 0) (t.val 1) hb
  | succ n ih =>
    rcases g with ⟨a,g⟩
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show wedgeZ (n+2) a (tailZ n g) t ≠ 0 from h)
    let u : IncTuple (n+2) := ⟨t.val ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove _)⟩
    have he : a = t.val j := by by_contra hn; simp [hn] at hj
    have hu : tailZ n g u ≠ 0 := by intro hz; exact hj (mul_eq_zero_of_right _ hz)
    rw [xorDelete t.val j, ← he]; exact congrArg (fun x : Fin 32 => a ^^^ x) (ih g u hu)
end Spin10InstantonComplex
