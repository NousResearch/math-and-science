import Lemmas.SearchWitness
import Lemmas.FloorResidue
namespace V7
/-- A floor-cell hit by a tested odd index forces a verified output for the full program. -/
theorem searchFloorHit {N D p q m L s a j k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hN : 4 ≤ N) (hn : ¬ N.Prime) (hp : N = p*m) (hq : q∣N) (ho : 2<p) (hpq : p<q)
    (hL : 1 ≤ L ∧ L ≤ N.size) (hs : 2 ≤ s ∧ s ≤ N.size^6 ∧ s<p)
    (ha : 1 ≤ a ∧ a ≤ N.size^6 ∧ a<p) (hj : 1 ≤ j ∧ j ≤ cutoff D N ∧ j<p)
    (hk : 1 ≤ k ∧ k ≤ cutoff D N ∧ k%2=1) (hsp : IsSquare (s : ZMod p)) (hsq : ¬ IsSquare (s : ZMod q))
    (hcell : ((p*((k*m)%(2^(L+2)))/(2^(L+2)) : ℕ) : ZMod p) ∈ targetCell p a s j)
    (hU : scale p 2 ≤ (cutoff D N : ℝ)) : search D N ≠ 0 := by
  intro h; have hbad := ((searchFailsIff hN hn).mp h).2
  have hpd : p∣N := ⟨m,hp⟩
  have he : (((k*N/2^(L+2))%N : ℕ) : ZMod p) = ((p*((k*m)%(2^(L+2)))/(2^(L+2)) : ℕ) : ZMod p) := by
    apply (ZMod.natCast_eq_natCast_iff ..).mpr
    change _ %p = _%p
    rw [Nat.mod_mod_of_dvd _ hpd,hp]
    exact floorResidue _ _ _ _ (by positivity)
  exact hbad L (List.mem_range'_1.mpr ⟨hL.1,by omega⟩) s (List.mem_range'_1.mpr ⟨hs.1,by omega⟩) a (List.mem_range'_1.mpr ⟨ha.1,by omega⟩) j (List.mem_range'_1.mpr ⟨hj.1,by omega⟩) k (List.mem_range'_1.mpr ⟨hk.1,by omega⟩) hk.2.2 (guardedSplitter N _ p q s a j _ (by omega) ho hpq hpd hq ⟨by omega,hs.2.2⟩ ⟨ha.1,ha.2.2⟩ ⟨hj.1,hj.2.2⟩ hsp hsq (he ▸ hcell) hU)
end V7
