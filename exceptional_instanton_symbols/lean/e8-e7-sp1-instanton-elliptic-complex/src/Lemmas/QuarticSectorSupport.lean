import Lemmas.QuarticFast
namespace E8E7Sp1InstantonComplex.Replay
set_option maxRecDepth 8192
def keyWt4 (n : ℕ) := wt (n%112) + wt (n/112%112) + wt (n/(112*112)%112) + wt (n/(112*112*112))
private lemma wt_add4 (i j k l : ℕ) (hi : i<112) (hj : j<112) (hk : k<112) : keyWt4 (add4 i j k l) = wt i + wt j + wt k + wt l := by
  unfold keyWt4 add4
  rw [show (i+112*(j+112*(k+112*l)))%112=i by omega, show (i+112*(j+112*(k+112*l)))/112%112=j by omega,show (i+112*(j+112*(k+112*l)))/(112*112)%112=k by omega,show (i+112*(j+112*(k+112*l)))/(112*112*112)=l by omega]
private lemma insert4_support (a : ℕ) (ha : a<112) (p q : ℕ × ℤ) (h : insert4 a p = some q) : keyWt4 q.1 = keyWt p.1 + wt a := by
  let i := p.1 % 112; let j := p.1 / 112 % 112; let k := p.1 / (112*112)
  have hi : i<112 := Nat.mod_lt _ (by decide); have hj : j<112 := Nat.mod_lt _ (by decide)
  change (if a < i then some (add4 a i j k,p.2) else if i < a ∧ a < j then some (add4 i a j k,-p.2) else if j < a ∧ a < k then some (add4 i j a k,p.2) else if k < a then some (add4 i j k a,-p.2) else none) = some q at h
  change keyWt4 q.1 = wt i + wt j + wt k + wt a
  split_ifs at h
  · cases h; rw [wt_add4 _ _ _ _ ha hi hj]; omega
  · cases h; rw [wt_add4 _ _ _ _ hi ha hj]; omega
  · cases h; rw [wt_add4 _ _ _ _ hi hj ha]; omega
  · cases h; rw [wt_add4 _ _ _ _ hi hj (by omega)]
theorem row4_support (d : Bool) (g : G) (a b : ℕ) (ha : a<112) (hb : b<112) (q : ℕ × ℤ) (hq : q ∈ row4 d g a b) : keyWt4 q.1 = gw g + wt a + wt b := by
  unfold row4 at hq; split at hq <;> try contradiction
  obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp hq
  rw [insert4_support _ ha _ _ he,row3_support d g b hb p hp]; omega
end E8E7Sp1InstantonComplex.Replay
