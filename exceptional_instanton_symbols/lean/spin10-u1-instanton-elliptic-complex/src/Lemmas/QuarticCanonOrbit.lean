import Lemmas.QuarticOrbit
import Lemmas.WalshQuarticNumericAllKeys

namespace Spin10InstantonComplex.WQ
open QOrbit
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private structure Low where
 a : Nat
 b : Nat
 c : Nat
 d : Nat
 e : Nat

private def vec (q : Low) (t : Nat) : Grade := ![q.a,q.b,q.c,q.d,q.e,t]
private def exch (i : Fin 4) (q : Low) : Low := match i with
 | 0 => ⟨q.b,q.a,q.c,q.d,q.e⟩
 | 1 => ⟨q.a,q.c,q.b,q.d,q.e⟩
 | 2 => ⟨q.a,q.b,q.d,q.c,q.e⟩
 | _ => ⟨q.a,q.b,q.c,q.e,q.d⟩
private def ordered (i : Fin 4) (q : Low) : Bool := match i with
 | 0 => q.a ≤ q.b | 1 => q.b ≤ q.c | 2 => q.c ≤ q.d | _ => q.d ≤ q.e
private def cmp (q : Low) (i : Fin 4) := if ordered i q then q else exch i q
private def adj (i : Fin 4) : Op := ⟨i.val,by omega⟩
private theorem exch_ok (i : Fin 4) (q : Low) (t : Nat) :
    act (adj i) 4 (vec q t) = vec (exch i q) t := by
 funext p; fin_cases i <;> fin_cases p <;> rfl

private noncomputable def pairAt (w : Nat) :=
 (Module.finrank ℂ (block w), Module.finrank ℂ ((block w).map (delProj 4)))
private theorem stepOrbit (i : Fin 4) (q : Low) (t : Nat) (g : tailIdx 2) (hg : grade 2 g = vec q t) :
    ∃ j : tailIdx 2, pairAt (weightTail 2 g) = pairAt (weightTail 2 j) ∧ grade 2 j = vec (cmp q i) t := by
 by_cases ho : ordered i q = true
 · exact ⟨g,rfl,by simpa only [cmp,ite_eq_left ho] using hg⟩
 · let o := adj i
   have hr := quartic_orbit_blocks o g
   refine ⟨tailOp o 2 g,Prod.ext hr.1.symm (hr.2 i.isLt).symm,?_⟩
   rw [grade_action,hg,cmp,ite_eq_right ho]; exact exch_ok i q t
private theorem runOrbit (xs : List (Fin 4)) (q : Low) (t : Nat) (g : tailIdx 2) (hg : grade 2 g = vec q t) :
    ∃ j : tailIdx 2, pairAt (weightTail 2 g) = pairAt (weightTail 2 j) ∧ grade 2 j = vec (xs.foldl cmp q) t := by
 induction xs generalizing q g with
 | nil => exact ⟨g,rfl,hg⟩
 | cons i xs ih => obtain ⟨k,hr,hk⟩ := stepOrbit i q t g hg; obtain ⟨j,hs,hj⟩ := ih _ _ hk; exact ⟨j,hr.trans hs,hj⟩

private def sched : List (Fin 4) := [0,1,2,3,0,1,2,0,1,0]
private def asList (q : Low) := [q.a,q.b,q.c,q.d,q.e]
private def loCode (q : Low) := (asList q).foldr (fun a n => a+8*n) 0
private theorem packVec (q : Low) (t : Nat) : pack (vec q t) = t*32768 + loCode q := by
 simp [pack,vec,loCode,asList,Fin.sum_univ_succ]; ring
private theorem cert : ∀ a b c d e : Fin 5, let q : Low := ⟨a,b,c,d,e⟩;
    asList (sched.foldl cmp q) = (asList q).insertionSort (· ≤ ·) := by
 intro a; fin_cases a <;> decide +kernel
private theorem extract (q : Low) (t : Nat) (ha : q.a < 5) (hb : q.b < 5) (hc : q.c < 5) (hd : q.d < 5) (he : q.e < 5) :
    digits (t*32768 + loCode q) = asList q ∧ (t*32768 + loCode q)/32768 = t := by
 let w := t*32768 + loCode q
 change [w / 1 % 8,w / 8 % 8,w / 64 % 8,w / 512 % 8,w / 4096 % 8] = [q.a,q.b,q.c,q.d,q.e] ∧ w/32768 = t
 have h : w = t*32768 + (q.a+8*(q.b+8*(q.c+8*(q.d+8*q.e)))) := by simp [w,loCode,asList]
 rw [h]; simp only [List.cons.injEq, and_true,Nat.div_one]; omega
private theorem bound (g : tailIdx 2) (p : Fin 6) : grade 2 g p < 5 := by
 have hb : ∀ (a : Fin 32) (p : Fin 6), occ a p ≤ 1 := by decide +kernel
 rcases g with ⟨a,b,c⟩
 change occ a p + (occ b p + (occ (delWord c (weightRef c)).1 p + occ (weightRef c) p)) < 5
 have := hb a p; have := hb b p; have := hb (delWord c (weightRef c)).1 p; have := hb (weightRef c) p; omega

/-- Sorting the five low occupancy digits preserves both actual quartic block ranks. -/
theorem canon_orbit (g : tailIdx 2) :
    (Module.finrank ℂ (QOrbit.block (weightTail 2 g)), Module.finrank ℂ ((QOrbit.block (weightTail 2 g)).map (delProj 4))) =
    (Module.finrank ℂ (QOrbit.block (canon (weightTail 2 g))), Module.finrank ℂ ((QOrbit.block (canon (weightTail 2 g))).map (delProj 4))) := by
 let u := grade 2 g
 let q : Low := ⟨u 0,u 1,u 2,u 3,u 4⟩
 have huv : grade 2 g = vec q (u 5) := by funext p; fin_cases p <;> rfl
 obtain ⟨j,hr,hj⟩ := runOrbit sched q (u 5) g huv
 have hd := extract q (u 5) (bound g 0) (bound g 1) (bound g 2) (bound g 3) (bound g 4)
 have hs : asList (sched.foldl cmp q) = (asList q).insertionSort (· ≤ ·) :=
   cert ⟨u 0,bound g 0⟩ ⟨u 1,bound g 1⟩ ⟨u 2,bound g 2⟩ ⟨u 3,bound g 3⟩ ⟨u 4,bound g 4⟩
 have hw : weightTail 2 j = canon (weightTail 2 g) := by
   rw [← grade_pack 2 j,← grade_pack 2 g,hj,huv,packVec,packVec,canon,hd.1,hd.2,loCode,hs]
 exact hr.trans (congrArg pairAt hw)

end Spin10InstantonComplex.WQ
