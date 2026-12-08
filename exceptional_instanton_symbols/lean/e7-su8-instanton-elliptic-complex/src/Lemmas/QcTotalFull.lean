import Lemmas.QcDelConditional
import Lemmas.QcRank693
import Lemmas.QcRank283
import Lemmas.QcRank113
open private inj cover keyG from Lemmas.QcDelOrbitSum
open private rankZero mass ofrep same exc from Lemmas.QcDelZerosExt
open private fromV from Lemmas.QcKnown
namespace E7Su8InstantonComplex.QcFullSum
open QcDelSum
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
def rows := qcKnown ++ [([1,1,2,2,2,2,3,3],113),([1,2,2,2,2,2,2,3],283),([2,2,2,2,2,2,2,2],693)]
lemma rowsOk (k : List ℤ) (n : ℕ) (h : (k,n) ∈ rows) : qcRepRank false k = n := by
  rcases List.mem_append.mp h with h|h
  · exact qc_known_ranks k n h
  simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h <;> obtain ⟨rfl,rfl⟩ := h
  exacts [fromV _ _ QcPacked.full113 (by decide +kernel),fromV _ _ QcPacked.full283 (by decide +kernel),fromV _ _ QcPacked.full693 (by decide +kernel)]
private def perm (p q : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 8) where
  toFun := qcHalfP p q
  invFun := qcHalfP p.symm q.symm
  left_inv i := by refine Fin.addCases (m:=4) (n:=4) ?_ ?_ i <;> intro j <;> simp only [qcHalfP,Fin.append_left,Fin.append_right,Function.comp_apply,Equiv.symm_apply_apply]
  right_inv i := by refine Fin.addCases (m:=4) (n:=4) ?_ ?_ i <;> intro j <;> simp only [qcHalfP,Fin.append_left,Fin.append_right,Function.comp_apply,Equiv.apply_symm_apply]
attribute [local irreducible] halves hist qcBlock qcWeights
private theorem sameHalf (w : QcWeight) : Module.finrank ℂ (qcBlock false w) = qcRepRank false (qcKey true w) := by
  rw [qcRepRank,qc_half_key]; exact (qc_full_perm (perm _ _) w).symm
private theorem outside (w : QcWeight) (hn : w ∉ qcWeights) : Module.finrank ℂ (qcBlock false w) = 0 := by apply rankZero; rintro p rfl; exact hn (qc_source_mem p)
lemma orbit : qcOrbitTotal false = weighted (qcRepRank false) := by
  rw [←qc_rank_orbits,qc_profile_sum,Finset.sum_subset cover (fun w _ hn => outside w hn),Finset.sum_image inj]
  calc
    _ = ∑ p ∈ pairs, qcRepRank false (sort4 p.1 ++ sort4 p.2) := Finset.sum_congr rfl fun p hp => by rw [←keyG hp]; exact sameHalf _
    _ = _ := by
      rw [pairs,Finset.sum_product]
      apply Eq.trans _ (halfsum (fun a => (hist.map (fun q => q.2*qcRepRank false (a ++ q.1))).sum))
      exact Finset.sum_congr rfl fun a _ => halfsum (fun b => qcRepRank false (sort4 a ++ b))
def fullscore (k : List ℤ) := if k.sum != 16 || double k then 0 else let s := qcSort (qcRep k); if s == qcDec 101113334 then 0 else match rows.find? (fun p => p.1 == s) with | none => 200000 | some p => p.2
attribute [local irreducible] qcDec qcSort qcRep rows hh
private lemma fsOk {k : List ℤ} (hl : k.length = 8) (hs : fullscore k < 200000) : qcRepRank false k = fullscore k := by
  by_cases hm : k.sum = 16
  · by_cases d : double k = true
    · rw [show fullscore k = 0 by simp [fullscore,d]]; apply rankZero; intro p e; obtain ⟨i,j,ne,h⟩ := of_decide_eq_true d; exact ne (same p i j (e ▸ h))
    · have h := qc_full_key_rank (qcRep k); rw [qcSort_eq] at h
      by_cases he : qcSort (qcRep k) = qcDec 101113334
      · rw [show fullscore k = 0 by simp [fullscore,hm,d,he]]; rw [he] at h; exact h.trans exc
      · cases e : rows.find? (fun p => p.1 == qcSort (qcRep k)) with
        | none => simp [fullscore,hm,d,he,e] at hs
        | some p =>
          have hmem := List.mem_of_find?_eq_some e
          have heq : p.1 = qcSort (qcRep k) := eq_of_beq (@List.find?_some _ (fun t : List ℤ × ℕ => t.1 == qcSort (qcRep k)) p rows e)
          rw [show fullscore k = p.2 by simp [fullscore,hm,d,he,e]]
          rw [←heq] at h; exact h.trans (rowsOk p.1 p.2 hmem)
  · rw [show fullscore k = 0 by simp [fullscore,hm]]; apply rankZero; intro p e; apply hm; simpa only [e,ofrep _ hl] using mass p
def frow (p : List ℤ × ℕ) := p.2 * (hh.map (fun q => q.2*fullscore (p.1++q.1))).sum
def goodf (p : List ℤ × ℕ) := hh.all (fun q => let k := p.1++q.1; decide (k.length = 8 ∧ fullscore k < 200000))
def chk (j : ℕ) := ((slice j).all goodf,((slice j).map frow).sum)
macro "full_batch" h:ident j:num n:num : command => `(private theorem $h : chk $j = (true,$n) := by decide +kernel)
full_batch h0 0 63
full_batch h1 1 1664
full_batch h2 2 28763
full_batch h3 3 2208
full_batch h4 4 61108
full_batch h5 5 23442
full_batch h6 6 11531
full_batch h7 7 456
full_batch h8 8 9160
full_batch h9 9 5208
full_batch h10 10 1752
full_batch h11 11 0
full_batch h12 12 0
full_batch h13 13 0
open private js flat from Lemmas.QcDelConditional
private theorem ns : js.map chk = [(true,63),(true,1664),(true,28763),(true,2208),(true,61108),(true,23442),(true,11531),(true,456),(true,9160),(true,5208),(true,1752),(true,0),(true,0),(true,0)] := by simp only [js,List.map_cons,List.map_nil,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13]
private lemma good : hh.all goodf = true := by
  rw [←flat,List.all_flatten,List.all_map]; have he : (js.map chk).all Prod.fst = true := by rw [ns]; decide
  simpa only [List.all_map,Function.comp_def,chk] using he
private lemma tot : (hh.map frow).sum = 145355 := by
  rw [←flat,List.map_flatten,List.sum_flatten,List.map_map,List.map_map]; have he : ((js.map chk).map Prod.snd).sum = 145355 := by rw [ns]; decide
  simpa only [List.map_map,Function.comp_def,chk] using he
end E7Su8InstantonComplex.QcFullSum
namespace E7Su8InstantonComplex
open QcDelSum QcFullSum
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
attribute [local irreducible] hist hh fullscore qcBlock qcRepRank frow
theorem qc_total_full : qcOrbitTotal false = 145355 := by
  rw [orbit,weighted,hh_eq,←QcFullSum.tot]; apply congrArg List.sum; apply List.map_congr_left; intro p hp
  unfold frow; congr 1; apply congrArg List.sum; apply List.map_congr_left; intro q hq
  have Hp := List.all_eq_true.mp QcFullSum.good p hp; unfold goodf at Hp; have H := of_decide_eq_true (List.all_eq_true.mp Hp q hq)
  rw [QcFullSum.fsOk H.1 H.2]
end E7Su8InstantonComplex
