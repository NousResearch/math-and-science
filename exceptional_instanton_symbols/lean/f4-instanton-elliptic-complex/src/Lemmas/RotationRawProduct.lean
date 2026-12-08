import Lemmas.RotationRawModel
set_option Elab.async false
namespace F4InstantonComplex.RotCert
open FrameCert
def bit (o n : ℕ) : ℚ := if o ≤ n ∧ n < o+8 then 1 else 0
private theorem rx : ∀ n : Fin 27, (raw n).x = sing (ax n) (bit 3 n) := by decide +kernel
private theorem ry : ∀ n : Fin 27, (raw n).y = sing (ax n) (bit 11 n) := by decide +kernel
private theorem rz : ∀ n : Fin 27, (raw n).z = sing (ax n) (bit 19 n) := by decide +kernel
def bpR (n m : ℕ) : QA :=
  let a := raw n; let b := raw m; let z := ax n; let t := ax m
  let d := fun o => if z=t then bit o n*bit o m else 0
  let o := fun x y k => omb z t k (bit x n) (bit y m) + omb t z k (bit x m) (bit y n)
  ⟨a.a*b.a+d 19+d 11, a.b*b.b+d 19+d 3, a.c*b.c+d 11+d 3,fun k => (o 19 11 k+(a.b+a.c)*sing t (bit 3 m) k+(b.b+b.c)*sing z (bit 3 n) k)/2,fun k => (o 3 19 k+(a.c+a.a)*sing t (bit 11 m) k+(b.c+b.a)*sing z (bit 11 n) k)/2,fun k => (o 11 3 k+(a.a+a.b)*sing t (bit 19 m) k+(b.a+b.b)*sing z (bit 19 n) k)/2⟩
private theorem raw_bp (n m : Fin 27) : qm (raw n) (raw m) = bpR n m := by simp only [qm,bpR,rx,ry,rz,qd_sing,qo_sing]
instance : DecidableEq QA := by intro a b; cases a; cases b; exact decidable_of_iff _ (Iff.of_eq (QA.mk.injEq ..)).symm
set_option maxHeartbeats 10000000
private abbrev C (n : ℕ) := ∀ m : Fin 27, qr (prod n m) = qk 2 (bpR n m)
private theorem t0 : C 0 := by decide +kernel
private theorem t1 : C 1 := by decide +kernel
private theorem t2 : C 2 := by decide +kernel
private theorem t3 : C 3 := by decide +kernel
private theorem t4 : C 4 := by decide +kernel
private theorem t5 : C 5 := by decide +kernel
private theorem t6 : C 6 := by decide +kernel
private theorem t7 : C 7 := by decide +kernel
private theorem t8 : C 8 := by decide +kernel
private theorem t9 : C 9 := by decide +kernel
private theorem t10 : C 10 := by decide +kernel
private theorem t11 : C 11 := by decide +kernel
private theorem t12 : C 12 := by decide +kernel
private theorem t13 : C 13 := by decide +kernel
private theorem t14 : C 14 := by decide +kernel
private theorem t15 : C 15 := by decide +kernel
private theorem t16 : C 16 := by decide +kernel
private theorem t17 : C 17 := by decide +kernel
private theorem t18 : C 18 := by decide +kernel
private theorem t19 : C 19 := by decide +kernel
private theorem t20 : C 20 := by decide +kernel
private theorem t21 : C 21 := by decide +kernel
private theorem t22 : C 22 := by decide +kernel
private theorem t23 : C 23 := by decide +kernel
private theorem t24 : C 24 := by decide +kernel
private theorem t25 : C 25 := by decide +kernel
private theorem t26 : C 26 := by decide +kernel
private theorem raw_check (n : Fin 27) : C n := by fin_cases n <;> first | exact t0 | exact t1 | exact t2 | exact t3 | exact t4 | exact t5 | exact t6 | exact t7 | exact t8 | exact t9 | exact t10 | exact t11 | exact t12 | exact t13 | exact t14 | exact t15 | exact t16 | exact t17 | exact t18 | exact t19 | exact t20 | exact t21 | exact t22 | exact t23 | exact t24 | exact t25 | exact t26
theorem ev_prod (n m : Fin 27) : ev (prod n m) = (2 : ℝ) • coordJordan (ac (raw n)) (ac (raw m)) := by rw [← ac_qr,raw_check n m,← raw_bp,ac_k,ac_mul]; rfl
end F4InstantonComplex.RotCert
