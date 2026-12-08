import Lemmas.DelFourQuick
namespace F4Sp3Sp1InstantonComplex.DelFour
open C3Sparse ZRows
def weightVec : Array ℤ := #[85,53,77,45,83,51,75,43,65,63,68,60,80,48,-85,-53,-77,-45,-83,-51,-75,-43,-65,-63,-68,-60,-80,-48]
lemma weightVec_ok : ∀ i : Fin 28, weightVec[i.val]! = wt i := by decide +kernel
def fastWt (k : ℕ) : ℤ := weightVec[k/32768%32%28]! + weightVec[k/1024%32%28]! + weightVec[k/32%32%28]! + weightVec[k%32%28]!
lemma fastWt_eq (k : ℕ) : fastWt k = wtkey k := by unfold wtkey; simp only [←weightVec_ok,digit,Fin.val_ofNat]; simp [fastWt]
def plain (k : ℕ) : Bool := let a:=k/32768;let b:=k/1024%32;let c:=k/32%32; let l:=k%32;decide (a < b ∧ b < c ∧ c < l ∧ l < 28)
lemma valid_plain (k : ℕ) (h : plain k) : valid k := by
 change decide (_ ∧ _ ∧ _ ∧ _) = true at h
 have hh := of_decide_eq_true h; obtain ⟨ha,hb,hc,hl⟩ := hh
 change digit k 32768 < digit k 1024 ∧ digit k 1024 < digit k 32 ∧ digit k 32 < digit k 1 ∧ pack4 (digit k 32768) (digit k 1024) (digit k 32) (digit k 1) = k
 simp only [digit,Fin.lt_def,Fin.val_ofNat,pack4,Nat.div_one]; omega
abbrev fpart (d : U) (w : ℤ) (p : Ix) := (deleted d p).filter (fun q => fastWt q.1 == w)
abbrev fblock (d : U) (l : Args) := tabulate (l.map (fun q => fpart d q.2 (decodeIx q.1)))
def fastCheck (t : D) (a b n : ℕ) := decide (t.size = n) && t.keys.all (fun k => let w:=(fastWt k+512).toNat; decide (a ≤ w ∧ w < b) && plain k && checkPivot t[k]! k id)
lemma fastCheck_ok (t : D) (a b n : ℕ) (h : fastCheck t a b n) : checkTab t a b n := by
 obtain ⟨hn,hg⟩ := Bool.and_eq_true_iff.mp h
 apply Bool.and_eq_true_iff.mpr ⟨hn, List.all_eq_true.mpr ?_⟩
 intro k hk; obtain ⟨hx,hp⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hg k hk)
 obtain ⟨hw,hv⟩ := Bool.and_eq_true_iff.mp hx
 rw [fastWt_eq] at hw; obtain ⟨ha,hb⟩ := of_decide_eq_true hw
 exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨ha,hb,valid_plain _ hv⟩,hp⟩
theorem fastBlock (d : U) (a b n : ℕ) (l : Args) (h : fastCheck (fblock d l) a b n) : Witness (C4a.map (erase d)) a b n := by
 apply ofBlock d a b n l; apply fastCheck_ok; simpa only [fblock,fpart,fastWt_eq,blockTab,part] using h
end F4Sp3Sp1InstantonComplex.DelFour
