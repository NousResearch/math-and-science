import Lemmas.DelFourBlocks
namespace F4Sp3Sp1InstantonComplex.DelFour
open C3Sparse ZRows
abbrev bucket (k : ℕ) := (wtkey k + 512).toNat
def Witness (S : Submodule ℂ (CF 4)) (a b n : ℕ) : Prop := ∃ K : Finset ℕ, K.card = n ∧ ∀ k ∈ K, a ≤ bucket k ∧ bucket k < b ∧ valid k ∧ ∃ r : Row ℕ, formOf r ∈ S ∧ checkPivot r k id = true
lemma emptyW (S : Submodule ℂ (CF 4)) (a b : ℕ) : Witness S a b 0 := ⟨∅,rfl,by simp⟩
lemma joinW {S a b c n m} (x : Witness S a b n) (y : Witness S b c m) (hab : a ≤ b) (hbc : b ≤ c) : Witness S a c (n+m) := by
 obtain ⟨K,hK,h⟩ := x; obtain ⟨J,hJ,h'⟩ := y
 have dj : Disjoint K J := Finset.disjoint_left.mpr fun k hk hj => (not_lt_of_ge (h' k hj).1) (h k hk).2.1
 refine ⟨K ∪ J,by rw [Finset.card_union_of_disjoint dj,hK,hJ],?_⟩
 intro k hk; rcases Finset.mem_union.mp hk with hk|hk
 · have H := h k hk; exact ⟨H.1,H.2.1.trans_le hbc,H.2.2⟩
 · have H := h' k hk; exact ⟨hab.trans H.1,H.2⟩
theorem lowerW {S a b n} (h : Witness S a b n) : n ≤ Module.finrank ℂ S := by
 classical
 obtain ⟨K,hK,h⟩ := h
 let p := K.orderEmbOfFin hK
 have H (i : Fin n) := h (p i) (K.orderEmbOfFin_mem hK i)
 choose t ht using (fun i => tupleOf _ (H i).2.2.1)
 choose r hr hc using (fun i => (H i).2.2.2)
 have LI := zPivotLI (fun i u => val (r i) (key4 u)) t (fun i => by rw [ht]; exact of_decide_eq_true (Bool.and_eq_true_iff.mp (hc i)).1) (fun i j hij => by rw [ht]; exact lower_zero _ _ _ (Bool.and_eq_true_iff.mp (hc j)).2 (p.strictMono hij))
 let v (i : Fin n) : S := ⟨formOf (r i),hr i⟩
 have : LinearIndependent ℂ v := LinearIndependent.of_comp S.subtype LI
 simpa only [Fintype.card_fin] using this.fintype_card_le_finrank
def checkTab (t : D) (a b n : ℕ) := decide (t.size = n) && t.keys.all (fun k => decide (a ≤ bucket k ∧ bucket k < b ∧ valid k) && checkPivot t[k]! k id)
lemma ofTab {S : Submodule ℂ (CF 4)} (t : D) (a b n : ℕ) (hok : OK S t) (h : checkTab t a b n = true) : Witness S a b n := by
 obtain ⟨hn,hg⟩ := Bool.and_eq_true_iff.mp h
 have hl := (Std.TreeMap.ordered_keys (t:=t)).imp fun h => Nat.compare_eq_lt.mp h
 refine ⟨t.keys.toFinset,(List.toFinset_card_of_nodup (hl.imp Nat.ne_of_lt)).trans (Std.TreeMap.length_keys.trans (of_decide_eq_true hn)),?_⟩
 intro k hk; have hk' := List.mem_toFinset.mp hk
 obtain ⟨hd,hp⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hg k hk')
 obtain ⟨ha,hb,hv⟩ := of_decide_eq_true hd
 exact ⟨ha,hb,hv,t[k]!,hok k t[k]! (Std.TreeMap.getElem?_eq_some_getElem! (Std.TreeMap.mem_keys.mp hk')),hp⟩
def decodeIx (x : ℕ) : Ix := (Fin.ofNat 28 (x/672),Fin.ofNat 28 (x/24),Fin.ofNat 24 x)
def blockTab (d : U) (l : List (ℕ × ℤ)) := tabulate (l.map (fun q => part d q.2 (decodeIx q.1)))
theorem ofBlock (d : U) (a b n : ℕ) (l : List (ℕ × ℤ)) (h : checkTab (blockTab d l) a b n = true) : Witness (C4a.map (erase d)) a b n := by
 apply ofTab _ _ _ _ _ h; apply tabOK; intro r hr; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr; exact part_mem ..
end F4Sp3Sp1InstantonComplex.DelFour
