import Lemmas.QCertBatch
namespace E7Spin12Sp1InstantonComplex.QuarticSumBits
-- Characteristic polynomial support in seven base-five digits, packed as bits.
def coeff : Fin 7 → ℕ := fun u => 5 ^ u.val
def code (w : Weight) (shift : ℤ) := ∑ u, ((w u + shift).toNat / 2) * coeff u
def vc (i : Fin 64) := code (vecWt i) 1
def gc (g : Fin 69) := code (genWt g) 2
def encode (w : Weight) := code w 4
private theorem vchk : ∀ (i : Fin 64) (u : Fin 7), vecWt i u = -1 ∨ vecWt i u = 1 := by decide +kernel
private theorem gchk : ∀ (g : Fin 69) (u : Fin 7), genWt g u = -2 ∨ genWt g u = 0 ∨ genWt g u = 2 := by decide +kernel
private theorem add_code (p : QIx) : encode (srcWt p) = vc (p.1.val 0) + vc (p.1.val 1) + gc p.2 := by
  simp only [encode,vc,gc,code,←Finset.sum_add_distrib,srcWt,Pi.add_apply,←Nat.add_mul]
  apply Finset.sum_congr rfl; intro u _; congr 1
  rcases vchk (p.1.val 0) u with h|h <;> rcases vchk (p.1.val 1) u with j|j <;> rcases gchk p.2 u with g|g|g <;> simp [h,j,g]
def maskOr {α : Type} (l : List α) (f : α → ℕ) := l.foldr (fun a s => f a ||| s) 0
lemma maskOr_spec {α : Type} (l : List α) (f : α → ℕ) (n : ℕ) : (maskOr l f).testBit n = true ↔ ∃ x ∈ l, (f x).testBit n = true := by
  induction l with
  | nil => simp [maskOr]
  | cons a l ih => simp [maskOr,List.foldr_cons,Nat.testBit_or,←ih, maskOr] at *
def pairSet := maskOr (List.finRange 64) fun i => maskOr ((List.finRange 64).filter (i < ·)) fun j => 2^(vc i+vc j)
def support := maskOr (List.finRange 69) fun g => pairSet <<< gc g
private def mkPair (i j : Fin 64) (h : i < j) : IncTuple 2 := ⟨![i,j], Fin.strictMono_iff_lt_succ.mpr (by intro x; fin_cases x; exact h)⟩
theorem support_spec (n : ℕ) : support.testBit n = true ↔ ∃ w ∈ ws, encode w = n := by
  simp only [support,maskOr_spec,List.mem_finRange,true_and,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,pairSet,List.mem_filter,Nat.testBit_two_pow,ws,Finset.mem_image,Finset.mem_univ]
  constructor
  · rintro ⟨g,hl,i,j,hh,he⟩; refine ⟨_,⟨(mkPair i j hh,g),rfl⟩,?_⟩; rw [add_code]; change vc i + vc j + gc g = n; omega
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩; rw [add_code]; refine ⟨p.2,by omega,p.1.val 0,p.1.val 1,p.1.property (by decide : (0:Fin 2)<1),by omega⟩
end E7Spin12Sp1InstantonComplex.QuarticSumBits
