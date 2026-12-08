import Lemmas.CubicOrbitSupport
namespace E8So16InstantonComplex
structure C3Case where
  w : Weight 3
  mult : ℕ
  full : ℕ
  del : ℕ
def c3Cases : Fin 24 → C3Case := ![
  ⟨![1,1,1,1,1,1,0,0],28,1,0⟩, ⟨![1,1,1,1,1,1,1,1],1,35,27⟩,
  ⟨![2,1,1,1,1,1,1,0],56,7,6⟩, ⟨![2,2,1,1,1,1,0,0],420,1,1⟩,
  ⟨![2,2,1,1,1,1,1,1],28,35,34⟩, ⟨![2,2,2,1,1,1,1,0],280,7,7⟩,
  ⟨![2,2,2,2,1,1,0,0],420,1,1⟩, ⟨![2,2,2,2,1,1,1,1],70,35,35⟩,
  ⟨![2,2,2,2,2,1,1,0],168,7,7⟩, ⟨![2,2,2,2,2,2,0,0],28,1,1⟩,
  ⟨![2,2,2,2,2,2,1,1],28,35,35⟩, ⟨![2,2,2,2,2,2,2,0],8,7,7⟩,
  ⟨![2,2,2,2,2,2,2,2],1,35,35⟩, ⟨![3,1,1,1,1,1,1,1],8,7,7⟩,
  ⟨![3,2,1,1,1,1,1,0],336,1,1⟩, ⟨![3,2,2,1,1,1,1,1],168,7,7⟩,
  ⟨![3,2,2,2,1,1,1,0],1120,1,1⟩, ⟨![3,2,2,2,2,1,1,1],280,7,7⟩,
  ⟨![3,2,2,2,2,2,1,0],336,1,1⟩, ⟨![3,2,2,2,2,2,2,1],56,7,7⟩,
  ⟨![3,3,1,1,1,1,1,1],28,1,1⟩, ⟨![3,3,2,2,1,1,1,1],420,1,1⟩,
  ⟨![3,3,2,2,2,2,1,1],420,1,1⟩, ⟨![3,3,2,2,2,2,2,2],28,1,1⟩ ]
def C3Case.value (s : C3Case) (d : Bool) : ℕ := if d then s.del else s.full
lemma c3_descending : ∀ (j : Fin 24) (i k : Fin 8), i ≤ k → (c3Cases j).w k ≤ (c3Cases j).w i := by decide +kernel
lemma c3_nodup : ∀ j k : Fin 24, c3Count (c3Cases j).w = c3Count (c3Cases k).w → j=k := by decide +kernel
lemma c3_cases_adm : ∀ j : Fin 24, c3Admissible (c3Cases j).w := by unfold c3Admissible; decide +kernel
theorem c3_cases_complete (w : Weight 3) (h : c3Admissible w) : ∃ j : Fin 24, c3Count w = c3Count (c3Cases j).w := by
  have tab : ∀ a b c : Fin 9, a.val+b.val+c.val ≤ 8 → let e := 8-(a.val+b.val+c.val); a.val+e ≤ 2 → (b.val+e)%2=0 → ∃ j : Fin 24, c3Count (c3Cases j).w = ![a.val,b.val,c.val,e] := by decide +kernel
  let f := c3Count w
  have le (i) := Nat.lt_succ_of_le (c3_count_le w i)
  have hs : f 0 + f 1 + f 2 + f 3 = 8 := by simpa only [Fin.sum_univ_four] using c3_count_sum w
  obtain ⟨ha,hb⟩ := h
  change f 0 + f 3 ≤ 2 at ha; change (f 1+f 3)%2=0 at hb
  have h3 : 8-(f 0+f 1+f 2) = f 3 := by omega
  obtain ⟨j,hj⟩ := tab ⟨f 0,le 0⟩ ⟨f 1,le 1⟩ ⟨f 2,le 2⟩ (show f 0+f 1+f 2 ≤ 8 by omega) (show f 0+(8-(f 0+f 1+f 2)) ≤ 2 by rwa [h3]) (show (f 1+(8-(f 0+f 1+f 2)))%2=0 by rwa [h3])
  refine ⟨j,?_⟩; rw [hj]; change f = _; funext i; fin_cases i <;> first | rfl | exact h3.symm
end E8So16InstantonComplex
