import Lemmas.SLSearchPriceLeaf
namespace V7.SL.Ctrl.Price
lemma widen {A W t p B F} (h : Budget A W t p B) (hf : B≤F) : Budget A W t p F := by intro v l f; obtain ⟨a,b,c⟩ := h v l f;exact ⟨a,b,c.trans hf⟩
lemma scanScale {A W T d Q M start} {p : Prog} (c r : Reg) (lc : 73 ≤ c.val) (uc : c.val < 78) (lr : 64 ≤ r.val) (ur : r.val < c.val) (mw : (start+M).size ≤ W) (w1 : 1 ≤ W) (bound : ∀ v, Live A c.val v → v r ≤ M) (rangeOK : ∀ j < M, A c (start+j)) (hq : 0<Q) (body : Budget A W (c.val+1) p (Q*(T+d*C W))) : Budget A W c.val (scan c r start p) (((M+1)*Q)*(T+(d+5)*C W)) := by
  apply widen (scanBound c r lc uc lr ur mw w1 bound rangeOK body)
  calc _ ≤ (M+1)*(Q*(T+d*C W)+Q*(5*C W)) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right (5*C W) (show 1≤Q by omega)) _)
       _ = _ := by ring
lemma plusWidth (x : ℕ) : (2+x).size ≤ x.size+3 := by have := Init.size_sum 2 x;change (2+x).size ≤ max 2 x.size + 1 at this;omega
theorem trialsBound {N U n W T} (p : V7.SL.Stmt 64) (hN : 0<N) (w1 : n+3≤W) (w2 : U.size+N.size≤W) (wu : U.size+3≤W) (wh : (n^6).size+3≤W) (tr : Contract N U n W T p) : Budget (policy N U n) W 73 (trials (liftTrial (Shared.read p))) ((n+1)*(n^6+1)^2*(U+1)^2*(T+65*C W)) := by
  have leaf0 := leafBound p hN w1 w2 tr
  have leaf1 := widen leaf0 (show T+40*C W ≤ 1*(T+40*C W) by simp)
  have su : (1+U).size ≤ W := (Nat.size_le_size (by omega : 1+U≤2+U)).trans ((plusWidth U).trans wu)
  have sh : (1+n^6).size ≤ W := (Nat.size_le_size (by omega : 1+n^6≤2+n^6)).trans ((plusWidth _).trans wh)
  have ss : (2+(n^6-1)).size ≤ W := (Nat.size_le_size (by omega : 2+(n^6-1)≤2+n^6)).trans ((plusWidth _).trans wh)
  have sn : (1+n).size ≤ W := (Init.size_self_le _).trans (by omega)
  have one : 1≤W := by omega
  have K := scanScale 77 67 (by decide) (by decide) (by decide) (by decide) su one (fun v h => (show v 67=U from h 67 (by decide) (by decide)).le) (by intro j hj;change 1≤1+j ∧ 1+j≤U;omega) (by decide) leaf1
  have J := scanScale 76 67 (by decide) (by decide) (by decide) (by decide) su one (fun v h => (show v 67=U from h 67 (by decide) (by decide)).le) (by intro j hj;change 1≤1+j ∧ 1+j≤U;omega) (by positivity) K
  have A := scanScale 75 65 (by decide) (by decide) (by decide) (by decide) sh one (fun v h => (show v 65=n^6 from h 65 (by decide) (by decide)).le) (by intro j hj;change 1≤1+j ∧ 1+j≤n^6;omega) (by positivity) J
  have S := scanScale 74 70 (by decide) (by decide) (by decide) (by decide) ss one (fun v h => (show v 70=n^6-1 from h 70 (by decide) (by decide)).le) (by intro j hj;change 2≤2+j ∧ 2+j≤n^6;omega) (by positivity) A
  have L := scanScale 73 68 (by decide) (by decide) (by decide) (by decide) sn one (fun v h => (show v 68=n from h 68 (by decide) (by decide)).le) (by intro j hj;change 1≤1+j ∧ 1+j≤n;omega) (by positivity) S
  apply widen L;grw [show n^6-1+1 ≤ n^6+1 by omega];ring_nf; rfl
end V7.SL.Ctrl.Price
