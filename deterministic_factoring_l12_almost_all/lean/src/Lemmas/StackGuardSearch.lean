import Lemmas.StackGuardTrial
import Lemmas.StackSearchOrder
namespace V7.GuardNat
/-- The state consists of an inclusive lower and an exclusive upper square-root bound. -/
def bisect (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,l,_ => l
  | k+1,l,h => let m := (l+h)/2; if m*m≤n then bisect n k m h else bisect n k l m

theorem bisectExact (n k l h : ℕ) (hl : l*l≤n) (hh : n<h*h) (hw : h≤l+2^k) : bisect n k l h = n.sqrt := by
  have hls := Nat.le_sqrt.mpr hl
  have hhs := Nat.sqrt_lt.mpr hh
  induction k generalizing l h with
  | zero => simp only [pow_zero] at hw;dsimp [bisect];omega
  | succ k ih =>
    rw [bisect];simp only [pow_succ] at hw
    split
    next hm => apply ih <;> first | assumption | exact Nat.le_sqrt.mpr hm | omega
    next hm => apply ih <;> first | assumption | exact Nat.sqrt_lt.mpr (Nat.lt_of_not_ge hm) | omega

def isqrt (n : ℕ) := bisect n n.size 0 (n+1)
@[simp] theorem isqrt_eq (n : ℕ) : isqrt n = n.sqrt := by
  apply bisectExact
  · simp
  · nlinarith
  · have := Nat.lt_size_self n;omega

def natCut (D N : ℕ) := 2^(D*isqrt (N.size*N.size.size))
def firstWith (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N U n root : ℕ) :=
  let H := n^6
  let ds := firstIndex 2 (min U root-1) (fun d => if N%d=0 then some d else none)
  let ts := fun _ : Unit => firstIndex 1 n fun L => firstIndex 2 (H-1) fun s => firstIndex 1 H fun a => firstIndex 1 U fun j => firstIndex 1 U fun k => if k%2=1 then let d := f U n s a j ((k*N/2^(L+2))%N); if 1<d ∧ d<N ∧ d∣N then some d else none else none
  let d := match ds with | some v => v | none => if root≤U then 0 else (ts ()).getD 0
  if 1<d ∧ d<N ∧ d∣N then d else 0

def first (D N : ℕ) := firstWith (run N) N (natCut D N) N.size (isqrt N)
theorem searchEq {N : ℕ} (hN:1<N) (D : ℕ) : first D N = V7.search D N := by
  have T : run N = V7.trial N := by funext U n s a j u;exact trialEq hN ..
  have cut : natCut D N = V7.cutoff D N := by simp [natCut,V7.cutoff]
  rw [first,T,cut,isqrt_eq,V7.searchFirstHit]
  let v := firstDivisor D N
  let w := if N.sqrt ≤ cutoff D N then 0 else (firstTrial D N).getD 0
  let verify := fun d : ℕ => if 1<d ∧ d<N ∧ d∣N then d else 0
  change verify (match v with | some i => i | none => w) = verify (v.getD w)
  cases v <;> rfl
end V7.GuardNat
