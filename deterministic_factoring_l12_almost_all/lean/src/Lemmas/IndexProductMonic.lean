import Lemmas.IndexProductLimit
open Polynomial Filter UpperHalfPlane
open scoped Topology
namespace V7
lemma indexRcInj : Function.Injective rc := by
  unfold rc IsLocalization.Away.lift
  apply (IsLocalization.lift_injective_iff _).mpr
  intro x y
  constructor
  · intro h; simpa only [rc, IsLocalization.Away.lift_eq] using congrArg rc h
  · intro h; exact congrArg (algebraMap ℤ R6) (RingHom.injective_int _ h)
lemma indexPolyLimit {α : Type*} (l : Filter α) (q j : α → ℂ) (hq : Tendsto q l (𝓝 0)) (hj : Tendsto (fun z => q z*j z) l (𝓝 1)) (F : Polynomial R6) : Tendsto (fun z => (q z)^F.natDegree*F.eval₂ rc (j z)) l (𝓝 (rc F.leadingCoeff)) := by
  let d := F.natDegree
  have h (i : ℕ) (hi : i ∈ Finset.range (d+1)) : Tendsto (fun z => rc (F.coeff i)*(q z)^(d-i)*(q z*j z)^i) l (𝓝 (if i=d then rc F.leadingCoeff else 0)) := by
    by_cases he : i=d
    · subst i; simpa [d] using (tendsto_const_nhds (x:=rc F.leadingCoeff) (f:=l)).mul (hj.pow d)
    · have hpos : d-i ≠ 0 := by simp only [Finset.mem_range] at hi;omega
      simpa [he,zero_pow hpos] using ((tendsto_const_nhds (x:=rc (F.coeff i)) (f:=l)).mul (hq.pow (d-i))).mul (hj.pow i)
  have H := tendsto_finsetSum (Finset.range (d+1)) h
  have he (z:α) : (∑ i ∈ Finset.range (d+1), rc (F.coeff i)*(q z)^(d-i)*(q z*j z)^i) = (q z)^d*F.eval₂ rc (j z) := by
    rw [eval₂_eq_sum_range,Finset.mul_sum]; apply Finset.sum_congr rfl;intro i hi
    have hid : i ≤ d := by simpa [Nat.lt_succ_iff] using hi
    rw [mul_pow]; calc
      _ = rc (F.coeff i) * ((q z)^(d-i) * (q z)^i) * (j z)^i := by ring
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel hid];ring
  simpa [d] using H.congr he
local notation "Q" => fun z : ℍ => Function.Periodic.qParam 1 z
theorem indexProductMonic (p:ℕ) (hp : 3<p) (F : Polynomial R6) (hF : FProduct p F) : F.natDegree = 2*p ∧ (-F).Monic := by
  have hq := qParam_tendsto_atImInfty (by norm_num : (0:ℝ)<1)
  have h := indexPolyLimit atImInfty Q (fun z => jp z) hq indexJPlead F
  have H := indexProductLimit p hp F hF
  have liftZ {a b:ℕ} (hab:a<b) {c:ℂ} (ha:Tendsto (fun z:ℍ => Q z^a * F.eval₂ rc (jp z)) atImInfty (𝓝 c)) : Tendsto (fun z:ℍ => Q z^b * F.eval₂ rc (jp z)) atImInfty (𝓝 0) := by
    have H' := (hq.pow (b-a)).mul ha
    simpa only [zero_pow (show b-a≠0 by omega),zero_mul] using H'.congr (fun z => by change Q z^(b-a)*(Q z^a*_) = _;rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hab.le])
  have hn : F ≠ 0 := by
    rintro rfl;have hz : Tendsto (fun _ : ℍ => (0:ℂ)) atImInfty (𝓝 (-1)) := by simpa using H
    have := tendsto_nhds_unique hz (tendsto_const_nhds (x:=(0:ℂ)));norm_num at this
  have hd : F.natDegree = 2*p := by
    rcases lt_trichotomy F.natDegree (2*p) with hl|he|hg
    · have e := tendsto_nhds_unique H (liftZ hl h);norm_num at e
    · exact he
    · have e := tendsto_nhds_unique h (liftZ hg H)
      exact (hn (leadingCoeff_eq_zero.mp (indexRcInj (e.trans (map_zero rc).symm)))).elim
  refine ⟨hd, ?_⟩
  rw [hd] at h
  have hlead : F.leadingCoeff = -1 := indexRcInj ((tendsto_nhds_unique h H).trans (by simp))
  simpa [Monic,hlead]
end V7
