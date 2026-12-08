import Lemmas.AxisSparseMatrix
namespace E8So16InstantonComplex
abbrev SymByte := BitVec 8
def symParity (s : SymByte) := s.getLsbD 0 ^^ s.getLsbD 1 ^^ s.getLsbD 2 ^^ s.getLsbD 3 ^^ s.getLsbD 4 ^^ s.getLsbD 5 ^^ s.getLsbD 6 ^^ s.getLsbD 7
def symSgn (b : Bool) : ℤ := if b then -1 else 1
private def obs (g : Fin 120) (s : ℕ) := splitOp g ((symRow g s) ^^^ 255) s
private def pair (g : Fin 120) := pairs28.getD ((g.val-8)/4) (0,1)
private def ia (g : Fin 120) : SymByte := 1 <<< (pair g).1
private def ib (g : Fin 120) : SymByte := 1 <<< (pair g).2
private def typ (g : Fin 120) := (g.val-8)%4
def symOcc (g : Fin 120) : SymByte := if g.val < 8 then 0 else ia g ||| ib g
def symPat (g : Fin 120) : SymByte := if g.val < 8 then 0 else match typ g with | 0 => ib g | 1 => ia g | 2 => 0 | _ => ia g ||| ib g
private def ph (g : Fin 120) : SymByte := if g.val < 8 then 1 <<< g.val else (ia g - 1) ^^^ (ib g - 1)
private def minus (g : Fin 120) := decide (g.val < 8 ∨ typ g = 1)
private def active (g : Fin 120) (s : SymByte) : ℤ := if s &&& symOcc g = symPat g then symSgn (minus g ^^ symParity (s &&& ph g)) else 0
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000
private def batch (k : Fin 15) := (List.range 8).all fun l => (List.range 256).all fun s => let g := Fin.ofNat 120 (8*k.val+l); decide (obs g s = active g (BitVec.ofNat 8 s))
private theorem rawOK (k : Fin 15) : batch k = true := by fin_cases k <;> decide +kernel
private lemma raw (g : Fin 120) (s : ℕ) (hs : s < 256) : obs g s = active g (BitVec.ofNat 8 s) := by
  let k : Fin 15 := ⟨g.val/8,by omega⟩
  have h := List.all_eq_true.mp (rawOK k) (g.val%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have h' := of_decide_eq_true (List.all_eq_true.mp h s (List.mem_range.mpr hs))
  change obs (Fin.ofNat 120 (8*k.val+g.val%8)) s = active _ _ at h'
  have e : Fin.ofNat 120 (8*k.val+g.val%8) = g := by apply Fin.ext; simp [k, Nat.div_add_mod]
  simpa only [e] using h'
private theorem bOK : ∀ i : Fin 128, bSgn (splitMask i) = symSgn (symParity (BitVec.ofNat 8 (splitMask i) &&& 170)) := by decide +kernel
local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
local instance : Std.Associative Bool.xor := ⟨Bool.xor_assoc⟩
lemma symParity_add (s d : SymByte) : symParity (s ^^^ d) = (symParity s ^^ symParity d) := by simp only [symParity,BitVec.getLsbD_xor]; ac_rfl
lemma symSign_add (a b : Bool) : symSgn (a ^^ b) = symSgn a * symSgn b := by cases a <;> cases b <;> decide
lemma symDist (s d m : SymByte) : (s ^^^ d) &&& m = (s &&& m) ^^^ (d &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor]; cases s.getLsbD i <;> cases d.getLsbD i <;> cases m.getLsbD i <;> rfl
private lemma par_dist (s p q : SymByte) : symParity (s &&& (p ^^^ q)) = (symParity (s &&& p) ^^ symParity (s &&& q)) := by rw [BitVec.and_comm,symDist,symParity_add,BitVec.and_comm p,BitVec.and_comm q]
def symPhase (g : Fin 120) : SymByte := 170 ^^^ ph g
def symConst (g : Fin 120) := symParity (BitVec.ofNat 8 (symJump g) &&& 170) ^^ minus g
def symCharacter (g : Fin 120) (s : SymByte) : ℤ := if s &&& symOcc g = symPat g then symSgn (symConst g ^^ symParity (s &&& symPhase g)) else 0
lemma symCharacter_entry (g : Fin 120) (i j : Fin 128) : symEntry g (splitMask i) (splitMask j) = if splitMask i = symRow g (splitMask j) then symCharacter g (BitVec.ofNat 8 (splitMask j)) else 0 := by
  rw [symEntry_rule _ _ _ (symMask_lt j)]; split_ifs with h
  · change bSgn (symRow g (splitMask j)) * obs g (splitMask j) = _
    rw [← h,bOK,h,raw _ _ (symMask_lt j)]
    simp only [active,symCharacter,symRow,BitVec.ofNat_xor,symDist,symParity_add,symPhase,par_dist,symConst]
    split_ifs <;> try simp only [mul_zero]
    rw [← symSign_add]; congr 1; ac_rfl
  · rfl
end E8So16InstantonComplex
