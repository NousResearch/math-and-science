import Lemmas.DeletedAssemblyReps
namespace E8So16InstantonComplex
private def flipFor (w : Weight 4) : Fin 128 :=
  let bits := ∑ i : Fin 8, (if (w i).val > 2 then 2^i.val else 0)
  let j := ((List.finRange 8).find? fun i => w i == 2).getD 0
  unmask (if pop8 bits % 2 = 0 then bits else bits ^^^ (2^j.val))
private def freq (w : Weight 4) (x : Fin 5) : ℕ := (Finset.univ.filter (fun i => w i = x)).card
private lemma rank_freq (w v : Weight 4) (h : ∀ i, freq w i = freq v i) : qRank false w = qRank false v := by
  let e (x : Fin 5) : {i // w i = x} ≃ {i // v i = x} := Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype,freq] using h x)
  have he : v ∘ (Equiv.ofFiberEquiv e) = w := funext (Equiv.ofFiberEquiv_map e)
  exact he ▸ quartic_perm_rank (Equiv.ofFiberEquiv e) false v
def deletedDecode8 (k : ℕ) : Weight 4 := fun i => Fin.ofNat 5 (k / (8^i.val) % 8)
def deletedCanonicalFull : List (ℕ × ℕ) := [(599186,217),(74898,16),(304274,71),(299666,22),(2396754,90),(37458,1),(299594,6),(2396745,27),(2396747,28)]
private def codeOf (r : ℕ) : ℕ := match r with
  | 217 => 599186 | 16 => 74898 | 71 => 304274 | 4 => 38034 | 22 => 299666 | 90 => 2396754 | 1 => 37458 | 6 => 299594 | 27 => 2396745 | 28 => 2396747 | _ => 0
private def bridge (w : Weight 4) := let r := quarticPredict w; let code := codeOf r; let v := deletedDecode8 code; let u := xorWeight (flipFor w) w; decide ((r=4 ∨ (code,r) ∈ deletedCanonicalFull) ∧ ∀ x, freq u x = freq v x)
set_option maxHeartbeats 2400000 in
private theorem bridge_ok : deletedFullReps.all bridge = true := by decide +kernel
private lemma fourKnown : qRank false (deletedDecode8 (codeOf 4)) = 4 := by
  have he : deletedDecode8 (codeOf 4) = (![2,2,2,2,1,1,0,0] : Weight 4) := by decide +kernel
  rw [he]; exact quartic_rank_four_rep
private lemma full_bridge (full : ∀ p ∈ deletedCanonicalFull, qRank false (deletedDecode8 p.1) = p.2) (w : Weight 4) (h : w ∈ deletedFullReps) : qRank false w = quarticPredict w := by
  let r := quarticPredict w
  obtain ⟨hl,hh⟩ : (r=4 ∨ (codeOf r,r) ∈ deletedCanonicalFull) ∧ (∀ x, freq (xorWeight (flipFor w) w) x = freq (deletedDecode8 (codeOf r)) x) := of_decide_eq_true (List.all_eq_true.mp bridge_ok w h)
  refine (quartic_xor_rank (flipFor w) w).symm.trans ((rank_freq _ _ hh).trans ?_)
  change qRank false (deletedDecode8 (codeOf r)) = r
  rcases hl with hr|hc
  · rw [hr]; exact fourKnown
  · exact full (codeOf r,r) hc
theorem deleted_total_of_canonical (full : ∀ p ∈ deletedCanonicalFull, qRank false (deletedDecode8 p.1) = p.2) (hard : ∀ w ∈ deletedHardReps, qRank true w = deletedPredict w) : blockTotal 4 true = 936844 := deleted_total_of_rep_certificates (full_bridge full) hard
end E8So16InstantonComplex
