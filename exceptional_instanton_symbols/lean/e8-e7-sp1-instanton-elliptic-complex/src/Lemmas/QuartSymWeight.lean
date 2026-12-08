import Lemmas.RankSlices
import Lemmas.AxisMoves
import Mathlib.Data.Nat.Digits.Defs
namespace E8E7Sp1InstantonComplex.QuartSym
set_option maxHeartbeats 0
set_option maxRecDepth 8192
abbrev Profile := Fin 9 → Fin 25
def digit (i : Fin 112) (j : Fin 9) : ℕ := Replay.wt i.val / 32^j.val % 32
def encN {n} (v : Fin n → ℕ) : ℕ := Nat.ofDigits 32 (List.ofFn v)
def encodeW (v : Profile) : ℕ := encN fun j => (v j).val
private theorem single_spec : ∀ i : Fin 112, encN (digit i) = Replay.wt i.val := by decide +kernel
private theorem bounded : ∀ (i : Fin 112) (j : Fin 9), digit i j ≤ 6 := by decide +kernel
def profile (f : Fin 4 → Fin 112) : Profile := fun j => ⟨∑ l, digit (f l) j, by rw [Fin.sum_univ_four]; have := bounded (f 0) j; have := bounded (f 1) j; have := bounded (f 2) j; have := bounded (f 3) j; omega⟩
private lemma enc_add {n} (v u : Fin n → ℕ) : encN (fun j => v j + u j) = encN v + encN u := by
  induction n with
  | zero => simp [encN]
  | succ n ih => simp only [encN,List.ofFn_succ,Nat.ofDigits_cons]; change _ + 32*encN (fun j : Fin n => v j.succ + u j.succ) = _; rw [ih (fun j => v j.succ) (fun j => u j.succ)]; unfold encN; omega
theorem pack_profile (f : Fin 4 → Fin 112) : encodeW (profile f) = ∑ l, Replay.wt (f l).val := by
  change encN (fun j => ∑ l, digit (f l) j) = _
  simp only [Fin.sum_univ_four,enc_add,single_spec]
theorem encodeW_inj : Function.Injective encodeW := by
  intro v u h
  have hh := Nat.ofDigits_inj_of_len_eq (b:=32) (by decide) (L1 := List.ofFn fun j => (v j).val) (L2 := List.ofFn fun j => (u j).val) (by simp) (by intro a ha; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha; have := (v j).isLt; omega) (by intro a ha; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha; have := (u j).isLt; omega) h
  have hv := List.ofFn_injective hh
  funext j; exact Fin.ext (congrFun hv j)
def coord (q j : Fin 9) : Fin 9 := if q.val < 7 then Fin.ofNat 9 (axSwap q.val j.val) else j
def negDigit (q j : Fin 9) : Bool := (q.val == 7 && j.val < 8) || (q.val == 8 && j.val == 8)
def moveW (q : Fin 9) (v : Profile) : Profile := fun j => if negDigit q j then Fin.rev (v (coord q j)) else v (coord q j)
private theorem one_move : ∀ (q : Fin 9) (i : Fin 112) (j : Fin 9), digit (axMove q i) j = if negDigit q j then 6 - digit i (coord q j) else digit i (coord q j) := by decide +kernel
private theorem coord_id : ∀ q j, coord q (coord q j) = j := by decide +kernel
private theorem neg_id : ∀ q j, negDigit q (coord q j) = negDigit q j := by decide +kernel
theorem moveW_inv (q : Fin 9) (v : Profile) : moveW q (moveW q v) = v := by funext j; simp only [moveW,neg_id,coord_id]; split <;> simp_all
theorem profile_move (q : Fin 9) (f : Fin 4 → Fin 112) : profile (axMove q ∘ f) = moveW q (profile f) := by
  funext j; apply Fin.ext; change (∑ l, digit (axMove q (f l)) j) = _
  simp_rw [one_move]; by_cases h : negDigit q j = true
  · simp only [h,ite_true,moveW,Fin.rev,profile,Fin.sum_univ_four]; have := bounded (f 0) (coord q j); have := bounded (f 1) (coord q j); have := bounded (f 2) (coord q j); have := bounded (f 3) (coord q j); omega
  · simp [moveW,profile,h]
end E8E7Sp1InstantonComplex.QuartSym
