import Lemmas.SLSearchPriceCore
namespace V7.SL.Ctrl.Price
def Live (A : Reg → ℕ → Prop) (t : ℕ) (v : Mem) := ∀ i : Reg, 64 ≤ i.val → i.val<t → A i (v i)
def Budget (A : Reg → ℕ → Prop) (W t : ℕ) (p : Prog) (B : ℕ) := ∀ v : Mem, Live A t v → Fit W v → Fit W (p.eval v) ∧ Agree t (p.eval v) v ∧ cost p v ≤ B
lemma liveEq {A t v e} (h : Agree t v e) (l : Live A t e) : Live A t v := fun i a b => (h i a b) ▸ l i a b
lemma sumLE {m B} (f : ℕ → ℕ) (h : ∀ i < m, f i≤B) : ∑ i ∈ Finset.range m, f i ≤ m*B := by simpa using Finset.sum_le_sum (s:=Finset.range m) (g:=fun _ => B) (fun i hi => h i (Finset.mem_range.mp hi))
theorem scanBound {A W B M start} {p : Prog} (c r : Reg) (lc : 73 ≤ c.val) (uc : c.val < 78) (lr : 64 ≤ r.val) (ur : r.val < c.val) (mw : (start+M).size ≤ W) (w1 : 1 ≤ W) (bound : ∀ v, Live A c.val v → v r ≤ M) (rangeOK : ∀ j < M, A c (start+j)) (body : Budget A W (c.val+1) p B) : Budget A W c.val (scan c r start p) ((M+1)*(B+5*C W)) := by
  intro v lv fv
  let w := Function.update v c start
  let s := Ctrl.Stmt.seq p (bump c)
  let u := fun j : ℕ => s.eval^[j] w
  have rc : r ≠ c := by intro h;subst r;omega
  have cn : c ≠ 80 := by intro h;subst c;contradiction
  have hM := bound v lv
  have sz (j) (hj : j≤M) := (Nat.size_le_size (Nat.add_le_add_left hj start)).trans mw
  have l0 : Agree c.val w v := agreeWrite (fun _ _ _ => rfl) (Or.inr le_rfl) _
  have f0 := litBound fv c start (by simpa using sz 0 (by omega))
  have next (j) (hj : j<v r) (fu : Fit W (u j)) (au : Agree c.val (u j) v) (cu : u j c = start+j) : Fit W (u (j+1)) ∧ Agree c.val (u (j+1)) v ∧ u (j+1) c=start+(j+1) ∧ cost s (u j) ≤ B+2*C W := by
    have ext : Live A (c.val+1) (u j) := by
      intro i a b; by_cases h : i=c
      · subst i;rw [cu];exact rangeOK j (by omega)
      · exact liveEq au lv i a (by have : i.val ≠ c.val := fun e => h (Fin.ext e); omega)
    obtain ⟨fp,ap,bp⟩ := body _ ext fu
    have cp := (ap c (by omega) (by omega)).trans cu
    let z := p.eval (u j)
    have f1 := litBound fp (80:Reg) 1 (by simpa using w1)
    have zz : (Function.update z 80 1) c=z c := Function.update_of_ne cn ..
    have zc : z c=start+j := cp
    have f2 := setBound f1.1 .add c c 80 (by change ((Function.update z 80 1 c)+(Function.update z 80 1 80)).size ≤ W;rw [zz,Function.update_self,zc];simpa [Nat.add_assoc] using sz (j+1) (by omega))
    have us : u (j+1) = (bump c).eval z := by change (s.eval^[j+1]) w = _;rw [Function.iterate_succ_apply'];rfl
    have aa : Agree c.val z v := fun i a b => (ap i a (by omega)).trans (au i a b)
    refine ⟨us ▸ f2.1,?_,?_,?_⟩
    · rw [us,evalBump c uc];exact agreeWrite (agreeWrite aa (Or.inr (by change c.val ≤ 80;omega)) _) (Or.inr le_rfl) _
    · rw [us,evalBump c uc,Function.update_self,zc];omega
    · change cost (.seq p (bump c)) _ ≤ _;rw [cj,bump,cj];have := f1.2;have := f2.2;omega
  have inv (j) (hj : j≤v r) : Fit W (u j) ∧ Agree c.val (u j) v ∧ u j c=start+j := by
    induction j with
    | zero => exact ⟨f0.1,l0,by simp [u,w]⟩
    | succ j ih => obtain ⟨a,b,c'⟩ := ih (by omega);obtain ⟨a,b,c',_⟩ := next j (by omega) a b c'; exact ⟨a,b,c'⟩
  have wr : w r=v r := Function.update_of_ne rc ..
  have res := inv (v r) le_rfl
  have ev : (scan c r start p).eval v = u (v r) := by change u (w r)=_;rw [wr]
  refine ⟨ev ▸ res.1,ev ▸ res.2.1,?_⟩
  rw [scan,cj,cr];change cost (.lit c start) v + Block.Count.repeatBound (w r) (fun i => cost s (u i)) ≤ _;rw [wr]
  have sum := sumLE (fun i => cost s (u i)) (m:=v r) (B:=B+2*C W) (by intro i hi;obtain ⟨a,b,c'⟩ := inv i hi.le;exact (next i hi a b c').2.2.2)
  have hw := fv r;have ho := overhead W;have h0 := f0.2
  unfold Block.Count.repeatBound
  have per : 8*(v r).size+13 ≤ C W := by omega
  have hm := Nat.mul_le_mul_left (v r) per
  apply le_trans _ (Nat.mul_le_mul_right (B+5*C W) (Nat.add_le_add_right hM 1));rw [Nat.add_mul,one_mul];ring_nf at sum hm ⊢;omega
end V7.SL.Ctrl.Price
