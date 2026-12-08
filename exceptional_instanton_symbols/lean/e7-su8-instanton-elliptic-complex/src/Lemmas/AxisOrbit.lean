import Lemmas.AxisColumns
namespace E7Su8InstantonComplex
-- Index and root permutations for (0 1 2 3 4 5 6) and (6 7), in frozen ordering.
def AxisMove (q : Bool) (i : Fin 70) : Fin 70 :=
  let t : List (Fin 70) := if q then [0,1,2,4,3,5,6,8,7,9,11,10,13,12,14,15,16,18,17,19,21,20,23,22,24,25,27,26,29,28,30,32,31,33,34,35,36,37,39,38,40,41,43,42,44,46,45,48,47,49,50,51,53,52,54,56,55,58,57,59,60,62,61,64,63,65,67,66,68,69] else [69,68,67,0,66,65,64,1,63,62,2,61,3,60,4,59,58,5,57,56,6,55,7,54,8,53,9,52,10,51,11,12,50,13,14,34,33,32,35,31,30,29,36,28,27,37,26,38,25,39,24,23,40,22,21,41,20,42,19,43,18,44,17,45,16,46,47,15,48,49]
  t.getD i.val 0
def AxisSign (q : Bool) (i : Fin 70) : ℤ := if (sList i).contains 6 && ((sList i).contains 7 == q) then -1 else 1
def AxisGen (q : Bool) (g : Fin 63) : Fin 63 :=
  let t : List (Fin 63) := if q then [0,1,2,3,4,5,6,7,8,9,10,11,13,12,14,15,16,17,19,18,20,21,22,24,23,25,26,28,27,29,31,30,33,32,62,35,36,37,38,39,41,40,42,43,44,45,47,46,48,49,50,52,51,53,54,56,55,57,59,58,61,60,34] else [6,0,1,2,3,4,5,40,46,51,55,58,60,34,7,8,9,10,11,13,14,15,16,17,19,20,21,22,24,25,26,28,29,31,33,12,18,23,27,30,32,62,35,36,37,38,39,41,42,43,44,45,47,48,49,50,52,53,54,56,57,59,61]
  t.getD g.val 0
def AxisA (q : Bool) (g : Fin 63) : ℤ := if q && g != 6 then -1 else 1
def AxisB (q : Bool) (g : Fin 63) : ℤ := if q && g.val < 6 then 1 else 0
theorem AxisMoveInj (q : Bool) : Function.Injective (AxisMove q) := by
  revert q; change ∀ (q : Bool) (i j : Fin 70), AxisMove q i = AxisMove q j → i=j; decide +kernel
private def AxisWord (i : Fin 70) := ([1,1296,17440,64,192,1312,16928,784,272,9232,9248,25632,32,96,136,1344,2576,800,288,2592,8736,25120,8768,25152,144,2624,5136,13328,5152,13344,37440,16,48,4128,72,40,2080,2064,24,8,21056,21024,1056,3104,74784,1040,3088,576,1600,4,80,21536,12864,4672,41536,12832,4640,544,1568,2368,160,42016,17424,528,1552,2336,320,832,2320,2] : List ℕ).getD i.val 1
private def AxisWalk : ℕ → ℕ → Fin 70 → Fin 70
  | 0,_,i => i
  | n+1,w,i => if w≤1 then i else AxisWalk n (w/2) (AxisMove (w%2==1) i)
private theorem AxisReached : ∀ i : Fin 70, AxisWalk 17 (AxisWord i) 0 = i := by decide +kernel
theorem AxisOrbit (P : Fin 70 → Prop) (h0 : P 0) (h : ∀ q i, P i → P (AxisMove q i)) (i : Fin 70) : P i := by
  have hw (n w : ℕ) (j : Fin 70) (hj : P j) : P (AxisWalk n w j) := by
    induction n generalizing w j with
    | zero => exact hj
    | succ n ih => simp only [AxisWalk]; split_ifs; exacts [hj,ih _ _ (h _ _ hj)]
  rw [←AxisReached i]; exact hw _ _ _ h0
end E7Su8InstantonComplex
