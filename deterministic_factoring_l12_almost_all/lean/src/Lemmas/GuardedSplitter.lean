import Lemmas.GuardedBody
import Lemmas.GuardedInitialData
import Lemmas.GuardedScalarProduct
namespace V7
noncomputable section
open WeierstrassCurve.Affine
def trial (N U n s a j u : ℕ) : ℕ := Id.run do
  let S : ZMod N := s
  let A : ZMod N := a
  let x := S*(j : ZMod N)^2
  let y := S*(j : ZMod N)*(u : ZMod N)
  let b := S*(u : ZMod N)^2-x^2-A*x
  let run : Except ℕ (ZMod N × ZMod N) := do
    for z in [x,2*y,b,A^2-4*b] do
      let _ ← guard z
    let mut P := (x,y)
    for r in List.range' 3 (U-2) do
      if r % 2 = 1 then
        for _ in List.range (n+2) do
          P ← r.bits.reverse.tail.foldlM (curveStep A b P) P
    return P
  return match run with | .error d => d | .ok _ => 0
private def Four (N:ℕ) (x y b A: ZMod N) : Except ℕ PUnit :=
  forIn [x,2*y,b,A^2-4*b] PUnit.unit fun z _ => do
    let _ ← guard z
    pure (ForInStep.yield PUnit.unit)
private theorem FourEq {N : ℕ} (x y b A: ZMod N) : Four N x y b A = (do let _ ← guard x; let _ ← guard (2*y); let _ ← guard b; let _ ← guard (A^2-4*b); pure PUnit.unit) := by unfold Four;simp
private theorem FourSpec {N p q : ℕ} [Fact q.Prime] (hN:0<N) (hp:p∣N) (hq:q∣N) (x y b A : ZMod N) (hx:red hp x≠0) (hy:red hp (2*y)≠0) (hb:red hp b≠0) (hd:red hp (A^2-4*b)≠0) : guardedPost N (Four N x y b A) (fun _ => red hq (2*y)≠0) := by
  rw [FourEq]; apply guardedBind (guardedGuardPost hN hp x hx);intro _ _
  apply guardedBind (guardedGuardPost hN hp _ hy);intro i hi
  apply guardedBind (guardedGuardPost hN hp b hb);intro _ _
  apply guardedBind (guardedGuardPost hN hp _ hd);intro _ _
  have e := congrArg (red hq) hi; rw [map_mul,map_one] at e
  exact left_ne_zero_of_mul_eq_one e
private theorem bodyFails {N U p q : ℕ} [Fact p.Prime] [Fact q.Prime] {hp : p∣N} {hq : q∣N} (hN:0<N) (hU : scale p 2 ≤ (U:ℝ)) {a b x y : ZMod N} (hc : certP p (red hp a) (red hp b) (red hp x) (red hp y)) (hc' : certQ q (red hq a) (red hq b) (red hq x) (red hq y)) : guardedPost N (guardBody a b (N.size+2) (List.range' 3 (U-2)) (x,y)) (fun _ => False) := by
  obtain ⟨H,h,hh,hm,hk⟩ := hc;obtain ⟨K,hqodd⟩ := hc'
  let A := Point.some _ _ H;let B := Point.some _ _ K
  have init : bothRep hp hq a b A B (x,y) := ⟨⟨H,rfl⟩,⟨K,rfl⟩⟩
  have hg := guardedBodySpec hN hm hk hqodd (List.range' 3 (U-2)) (N.size+2) init
  let t := (((List.range' 3 (U-2)).filter (fun r => r%2==1)).map (fun r => r^(N.size+2))).prod
  have ht : h/2 ∣ t := guardedScalarProduct hN hp hh hU
  have hz : t • A = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk).trans ht)
  cases e : guardBody a b (N.size+2) (List.range' 3 (U-2)) (x,y) with
  | error d => change guardedPost _ (guardBody ..) _ at hg;rw [e] at hg;exact hg
  | ok z => change guardedPost _ (guardBody ..) _ at hg;rw [e] at hg;obtain ⟨_,⟨⟨h',e'⟩,_⟩⟩ := hg; exact Point.some_ne_zero h' (e'.trans hz)
private def outcome {α : Type} : Except ℕ α → ℕ | .error d => d | .ok _ => 0
private theorem outcomeProper {α : Type} {N : ℕ} (e : Except ℕ α) (h : guardedPost N e (fun _ => False)) : 1<outcome e ∧ outcome e<N ∧ outcome e∣N := by cases e with | error _ => exact h | ok _ => exact False.elim h
 theorem guardedSplitter (N U p q s a j u : ℕ) [Fact p.Prime] [Fact q.Prime] (hN : 0 < N) (ho : 2 < p) (hpq : p < q) (hp : p ∣ N) (hq : q ∣ N) (hs : 0 < s ∧ s < p) (ha : 0 < a ∧ a < p) (hj : 0 < j ∧ j < p) (hsp : IsSquare (s : ZMod p)) (hsq : ¬ IsSquare (s : ZMod q)) (hu : (u : ZMod p) ∈ targetCell p a s j) (hU : scale p 2 ≤ (U : ℝ)) : 1 < trial N U N.size s a j u ∧ trial N U N.size s a j u < N ∧ trial N U N.size s a j u ∣ N := by
  let A : ZMod N := a; let S : ZMod N := s
  let x := S*(j:ZMod N)^2;let y := S*(j:ZMod N)*(u:ZMod N);let b := S*(u:ZMod N)^2-x^2-A*x
  obtain ⟨hx,hy,hb,hd,hc,hc'⟩ := guardedInitialData hp hq ho hpq s a j u hs hj hsp hsq hu
  let run := Four N x y b A >>= fun _ => guardBody A b (N.size+2) (List.range' 3 (U-2)) (x,y)
  have H : guardedPost N run (fun _ => False) := guardedBind (FourSpec hN hp hq x y b A hx hy hb hd) (fun _ e => bodyFails hN hU hc (hc' e))
  have he : trial N U N.size s a j u = outcome run := by
    dsimp only [run,A,b,x,y,S];unfold trial Four guardBody
    simp only [Id.run,bind_pure,bind_pure_comp]
    split <;> rename_i hh <;> rw [hh] <;> rfl
  rw [he];exact outcomeProper run H
end
end V7
