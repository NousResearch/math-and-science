import Lemmas.SplitRankGen
namespace F4Sp3Sp1InstantonComplex.C3Sparse
open ZRows
def wT : LUT := sparseTable% 0
def dT : LUT := sparseTable% 2
def fT : LUT := sparseTable% 3
def eT : LUT := sparseTable% 4
def gT : LUT := sparseTable% 5
def unpack {α : Type} (ix : ℕ → α) : ℕ → ℕ → Row α
| 0,_ => []
| n+1,x => if x = 0 then [] else let a := x%4294967296; let q : ℤ := a%4096/2; (ix (a/4096),if a%2=0 then q else -q) :: unpack ix n (x/4294967296)
def wrow (i : Fin 644) : Row ℕ := unpack id 40 (wT.atN i.val)
def pindex (p : U × Fin 24) : ℕ := 24*p.1.val+p.2.val
def dcoef (p : U × Fin 24) : ℤ := dT.atN (pindex p)
def fcomb (p : U × Fin 24) := unpack (Fin.ofNat 644) 20 (fT.atN (pindex p))
def ecoef (i : Fin 644) : ℤ := eT.atN i.val
def gcomb (i : Fin 644) := unpack rowPair 20 (gT.atN i.val)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem hpivot : ∀ i, checkPivot (wrow i) (piv i) id = true := by decide +kernel
end F4Sp3Sp1InstantonComplex.C3Sparse
