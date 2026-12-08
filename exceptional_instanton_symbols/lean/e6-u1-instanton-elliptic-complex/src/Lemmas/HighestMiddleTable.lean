import Lemmas.HighestRowDefects
namespace E6InstantonComplex.HB.Mid
abbrev Pick := Nat × Int × Nat × Int
def X (t : Nat) := Fin.ofNat 27 (t/54)
def Y (t : Nat) := Fin.ofNat 27 (t%54-27)
def K (k:Nat) : TFLabel := if h:k<52 then .inl ⟨k,h⟩ else .inr (Fin.ofNat 27 (k-52))
def test (t : Nat) (p:Pick) := p.2.1 * chartZM (K p.1) (X t) (Y t) + p.2.2.2 * chartZM (K p.2.2.1) (X t) (Y t)
def wtH (t : Nat) := (2:ℤ)+ (highestWeight ((X t).castAdd 27) + highestWeight ((Y t).natAdd 27))
def twoT (i:Fin 16) := if i.val<8 then 100+i.val else 138+i.val
def twoP (i:Fin 16) : Pick := if i.val<8 then (16+i.val,4,0,0) else (i.val,-4,0,0)
def threeT (i:Fin 47) : Nat := #[82,84,85,86,87,88,89,90,91,137,138,139,140,141,142,143,144,145,193,194,195,196,197,198,199,248,249,250,251,252,253,303,304,305,306,307,358,359,360,361,413,414,415,468,469,523,632][i.val]!
def threeP (i:Fin 47) : Pick := let a:=i.val; if a=0 then (53,4,0,0) else if a<9 then (a-1,-2,54+a,2) else if a=9 then (54,4,52,-4) else if a<18 then (a-10,2,45+a,2) else if a<46 then (a+6,-1,0,0) else (52,4,0,0)
set_option maxHeartbeats 60000000
lemma two_ht : ∀ i, X (twoT i) ≠ 0 ∧ wtH (twoT i) = 1 := by decide +kernel
lemma three_ht : ∀ i, X (threeT i) ≠ 0 ∧ wtH (threeT i) = 2 := by decide +kernel
lemma two_diag : ∀ i l, test (twoT i) (twoP l) = if i=l then 8 else 0 := by intro i; fin_cases i <;> decide +kernel
theorem pivot_cert : ∀ i l, test (threeT i) (threeP l) = if i=l then 8 else 0 := by intro i; fin_cases i <;> decide +kernel
end E6InstantonComplex.HB.Mid
