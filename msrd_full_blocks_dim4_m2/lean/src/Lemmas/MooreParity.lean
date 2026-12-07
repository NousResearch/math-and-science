import Mathlib
open Finset

theorem srMooreParity {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K=2) (m:ℕ) (hq : Fintype.card F=4*m+3) (x y:K) (ht : x*y^(Fintype.card F)-y*x^(Fintype.card F) ≠ 0) : (x*y^(Fintype.card F)-y*x^(Fintype.card F))^((Fintype.card F+1)*(2*m+1))=1 := by
  let q := Fintype.card F
  let t := x*y^q-y*x^q
  let σ := FiniteField.frobeniusAlgHom F K
  have Kq : Fintype.card K=q^2 := by rw [Module.card_eq_pow_finrank (K:=F) (V:=K),hd]
  have twice (a:K) : σ (a^q) = a := by
    change (a^q)^q=a; rw [←pow_mul,←sq,←Kq,FiniteField.pow_card]
  have anti : t^q = -t := by
    change σ (x*y^q-y*x^q) = -(x*y^q-y*x^q)
    rw [map_sub,map_mul,map_mul,twice,twice]; change x^q*y-y^q*x = _; ring
  have h : t^(q-1) = -1 := by
    apply mul_right_cancel₀ (show t ≠ 0 from ht)
    rw [←pow_succ, Nat.sub_add_cancel (by dsimp [q]; omega : 1 ≤ q),anti,neg_one_mul]
  have exp : (q+1)*(2*m+1)=(q-1)*(2*(m+1)) := by
    dsimp [q]; rw [hq]
    have hh : 4*m+3-1=4*m+2 := by omega
    rw [hh]; ring
  change t^((q+1)*(2*m+1))=1
  rw [exp,pow_mul,h]; exact (even_two_mul _).neg_one_pow
