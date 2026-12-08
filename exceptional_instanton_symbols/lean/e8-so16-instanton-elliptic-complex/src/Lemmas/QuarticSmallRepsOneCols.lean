import Lemmas.QuarticSmallRepsSixteen
namespace E8So16InstantonComplex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev srOne : Weight 4 := fun _ => 1
def srEdgeMask (p : Fin 28) : ℕ := let (a,b) := pairs28.getD p.val (0,1); (1 <<< a) ^^^ (1 <<< b)
def srV (p : Fin 28) := unmask (srEdgeMask p)
def srG (p : Fin 28) : Fin 120 := ⟨10+4*p.val,by omega⟩
def srOneCol0 (p : Fin 28) : QuarticColumn := (⟨(0,srV p),(by decide +kernel : ∀ p, 0 < srV p) p⟩,srG p)
def srOneCol (p : Fin 28) : QuarticFiber srOne := ⟨srOneCol0 p,(by decide +kernel : ∀ p, quarticColWeight (srOneCol0 p) = srOne) p⟩
private lemma coverList : smallRepCols false srOne = (List.finRange 28).map (fun p => smallKey (srOneCol0 p)) := by decide +kernel
lemma srOneCover : Function.Surjective srOneCol := by
  intro c; have hc := smallKey_mem c (Or.inl (rfl : false = false)); rw [coverList] at hc; obtain ⟨p,_,hp⟩ := List.mem_map.mp hc
  exact ⟨p,Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (congrArg (fun z : SmallRepKey => z.1) hp) (congrArg (fun z : SmallRepKey => z.2.1) hp))) (congrArg (fun z : SmallRepKey => z.2.2) hp))⟩
def srLast (a b : Fin 128) := unmask (255 ^^^ splitMask a ^^^ splitMask b)
open private decode validMask from Lemmas.XorCoordinates
lemma srLast_bits (a b c : Fin 128) (h : ∀ i, qbit a i + qbit b i + qbit c i = 1) : c = srLast a b ∧ splitMask a &&& splitMask b = 0 := by
  have low : ∀ i : Fin 8, (255 : ℕ).testBit i.val = true := by decide +kernel
  have tb : ∀ (u : Fin 128) (i : Fin 8), (splitMask u).testBit i.val = decide (qbit u i = 1) := by decide +kernel
  have hx (k : ℕ) : (splitMask c).testBit k = ((255 : ℕ).testBit k ^^ (splitMask a).testBit k ^^ (splitMask b).testBit k) ∧ ((splitMask a).testBit k && (splitMask b).testBit k) = false := by
    by_cases hk : k < 8
    · let i : Fin 8 := ⟨k,hk⟩
      change (splitMask c).testBit i.val = ((255 : ℕ).testBit i.val ^^ (splitMask a).testBit i.val ^^ (splitMask b).testBit i.val) ∧ ((splitMask a).testBit i.val && (splitMask b).testBit i.val) = false
      rw [low,tb,tb,tb]; have hh := h i
      by_cases ha : qbit a i = 1 <;> by_cases hb : qbit b i = 1 <;> by_cases hc : qbit c i = 1 <;> simp only [ha,hb,hc,decide_true,decide_false,Bool.xor_true,Bool.xor_false,Bool.and_true,Bool.and_false] <;> first | decide | omega
    · have hpow : 2^8 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
      have cut (u : Fin 128) : (splitMask u).testBit k = false := Nat.testBit_lt_two_pow ((validMask u).1.trans_le hpow)
      rw [cut,cut,cut,Nat.testBit_lt_two_pow (show 255 < 2 ^ k by omega)]; decide
  have he : splitMask c = 255 ^^^ splitMask a ^^^ splitMask b := Nat.eq_of_testBit_eq (fun k => by simpa only [Nat.testBit_xor] using (hx k).1)
  exact ⟨by simpa only [srLast,decode] using congrArg unmask he, Nat.zero_of_testBit_eq_false (fun k => by simpa only [Nat.testBit_and] using (hx k).2)⟩
end E8So16InstantonComplex
