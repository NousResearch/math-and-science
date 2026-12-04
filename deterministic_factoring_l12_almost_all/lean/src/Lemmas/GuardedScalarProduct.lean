import Lemmas.ChartHit
namespace V7
/-- The multiplier of the actual inclusive odd schedule kills the odd part of every permitted order. -/
theorem guardedScalarProduct {N p h U : ℕ} (hN : 0 < N) (hp : p ∣ N)
    (hh : h ∈ window p) (hU : scale p 2 ≤ (U : ℝ)) :
    h / 2 ∣ (((List.range' 3 (U-2)).filter (fun r => r % 2 == 1)).map (fun r => r^(N.size+2))).prod := by
  classical
  obtain ⟨hb,hm,_,_,hs⟩ := Finset.mem_filter.mp (show h ∈ (Finset.range (2*p+2)).filter _ from hh)
  have hb' := Finset.mem_range.mp hb
  have hd : 0 < h / 2 := by omega
  have hh2 : 2*(h/2)=h := by omega
  have hsmall : h/2 ≤ N := by have := Nat.le_of_dvd hN hp; omega
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro r k hr hk
  rcases k with _ | k
  · simp
  have hrdiv : r ∣ h/2 := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) hk
  have hride : r ∣ h := hh2 ▸ dvd_mul_of_dvd_right hrdiv _
  have hodd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with e | e
    · subst r
      obtain ⟨w,hw⟩ := hrdiv
      omega
    · exact e
  have hbound : r ≤ U := by exact_mod_cast (hs r hr hride).trans hU
  have hmem : r ∈ (List.range' 3 (U-2)).filter (fun r => r % 2 == 1) := by
    have hr2 := hr.two_le
    simp only [List.mem_filter, beq_iff_eq, hodd, and_true]
    rw [List.mem_range'_1]
    omega
  have hpow : 2 ^ (k+1) ≤ N := (Nat.pow_le_pow_left hr.two_le _).trans ((Nat.le_of_dvd hd hk).trans hsmall)
  have hsize := Nat.lt_size.mpr hpow
  exact (pow_dvd_pow r (show k+1 ≤ N.size+2 by omega)).trans (List.dvd_prod (List.mem_map.mpr ⟨r,hmem,rfl⟩))
end V7
