import Lemmas.SWCombBudgetCert
open SWComb SpectralWegner3Sqrt2 SimpleGraph
open scoped Classical
private theorem subrow {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (hp : ∀ i, 0 ≤ x i) (i : Fin n) (S : Finset (Fin n)) (he : ∀ v∈S, G.Adj i v) : ∑ v∈S, x v ≤ ∑ j, if G.Adj i j then x j else 0 := by
  calc
    _ = ∑ v∈S, if G.Adj i v then x v else 0 := Finset.sum_congr rfl fun v hv => (ite_eq_left (he v hv)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => by split <;> simp [hp])

theorem swCombOriginalBudget {n L : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) {r : ℝ} (hs : SpectralRadiusLe G r) (ht : 2 ≤ swTier h) : swZ (swTier h) < r := by
  classical
  let B := swTier h
  let z := swZ B
  have hL := M.three
  obtain ⟨o,_,ho⟩ := Finset.univ.exists_mem_eq_sup (show (Finset.univ : Finset (Fin L)).Nonempty from ⟨⟨0,by omega⟩,Finset.mem_univ _⟩) h
  have hB : B ≤ h o := by dsimp [B,swTier]; rw [ho]; apply min_le_right
  have h4 : B ≤ 4 := min_le_left _ _
  change 2 ≤ B at ht
  obtain ⟨q,w,qp,q1,qrel,w0,wp,strict,rec,tail⟩ := swCombBudgetCert B (by omega)
  change z*q ≤ 1+q*q at qrel
  let d (i : Fin L) := swCirc L i.val o.val
  let b (i : Fin L) := ns M i 0 (Nat.zero_le _)
  let x (v : Fin n) : ℝ := if (M.coord v).2.val = 0 then q^d (M.coord v).1 else if (M.coord v).1=o then w (M.coord v).2.val else 0
  let row (v : Fin n) : ℝ := ∑ j : Fin n, if G.Adj v j then x j else 0
  have xp (v : Fin n) : 0 ≤ x v := by dsimp [x]; split_ifs <;> first | positivity | exact wp _
  have xb (i : Fin L) : x (b i) = q^d i := by simp only [x,b,depNs,siteNs,ite_true]
  have do0 : d o = 0 := by simp [d,swCirc]
  have xt (t : ℕ) (H : t ≤ h o) : x (ns M o t H) = w t := by
    simp only [x,depNs,siteNs,ite_true,do0,pow_zero]; split <;> simp_all
  have neqSite {i j : Fin L} (ne : i ≠ j) : b i ≠ b j := by
    intro H; apply ne; simpa only [b,siteNs] using congrArg (fun v => (M.coord v).1) H
  have neqDep {i j : Fin L} {t s : ℕ} {hi : t≤h i} {hj : s≤h j} (ne : t ≠ s) : ns M i t hi ≠ ns M j s hj := by
    intro H; apply ne; simpa only [depNs] using congrArg (fun v => (M.coord v).2.val) H
  have rootRow : z*x (b o) < row (b o) := by
    obtain ⟨ne,dn,dp,_,_,_⟩ := steps hL o o
    have H1 : 1 ≤ h o := by omega
    let v := ns M o 1 H1
    have en := baseEdge M dn
    have ep := baseEdge M dp
    have ev : G.Adj (b o) v := pathEdge M (Or.inl rfl)
    have sr := subrow G x xp (b o) {v,b (nextSite o),b (prevSite o)} (by simpa only [Finset.mem_insert,Finset.mem_singleton] using (show ∀ u, u=v ∨ u=b (nextSite o) ∨ u=b (prevSite o) → G.Adj (b o) u from fun u hu => by rcases hu with rfl|rfl|rfl <;> assumption))
    have dn' : d (nextSite o)=1 := by simpa [d,swCirc,add_comm] using dn
    have dp' : d (prevSite o)=1 := by simpa [d,swCirc,add_comm] using dp
    have z1 : v ≠ b (nextSite o) := neqDep (by decide : 1 ≠ 0)
    have z2 : v ≠ b (prevSite o) := neqDep (by decide : 1 ≠ 0)
    simp [z1,z2,neqSite ne,xb,dn',dp',v,xt] at sr
    rw [xb,do0,pow_zero,mul_one]; change z < ∑ j, _; dsimp [z] at *; linarith
  have bodyRow (i : Fin L) (hi : i ≠ o) : z*x (b i) ≤ row (b i) := by
    obtain ⟨ne,dn,dp,hn,hp,hd⟩ := steps hL i o
    let s := nextSite i; let t := prevSite i
    have sr := subrow G x xp (b i) {b s,b t} (by intro u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at hu; rcases hu with rfl|rfl; exact baseEdge M dn; exact baseEdge M dp)
    rw [Finset.sum_pair (neqSite ne),xb,xb] at sr
    apply le_trans _ sr; rw [xb]
    have pair {j l : Fin L} (hj : d i=d j+1) (hl : d l≤d i+1) : z*q^(d i) ≤ q^(d j)+q^(d l) := by
      have a := mul_le_mul_of_nonneg_right qrel (pow_nonneg qp.le (d j))
      have c := pow_le_pow_of_le_one qp.le q1 hl
      rw [hj,pow_succ,pow_succ] at c; rw [hj,pow_succ]; nlinarith only [a,c]
    rcases hd hi with H|H
    · exact pair H hp
    · rw [add_comm]; exact pair H hn
  have ray : ¬ SpectralRadiusLe G z := by
    apply swRayleighStrict G z x xp _ ⟨b o,by rw [xb,do0,pow_zero]; norm_num, rootRow⟩
    intro u
    obtain ⟨⟨i,⟨t,th⟩⟩,rfl⟩ := M.coord.symm.surjective u
    change z*x (ns M i t (by omega)) ≤ row (ns M i t (by omega))
    by_cases hz : t=0
    · subst t; by_cases eq : i=o; · subst i; exact rootRow.le
      · exact bodyRow i eq
    have trivialRow : 0 ≤ row (ns M i t (by omega)) := Finset.sum_nonneg fun j _ => by split <;> simp [xp]
    by_cases eq : i=o
    · subst i; rw [xt]
      by_cases tb : t≤B
      · have drec := rec t (by omega) tb
        have prevAdj : G.Adj (ns M o t (by omega)) (ns M o (t-1) (by omega)) := pathEdge M (Or.inr (by omega))
        by_cases last : t=B
        · have sr := subrow G x xp (ns M o t (by omega)) {ns M o (t-1) (by omega)} (by simpa using prevAdj)
          simp only [Finset.sum_singleton,xt] at sr
          rw [tail (t+1) (by omega), add_zero] at drec; exact drec.trans sr
        · have nextAdj : G.Adj (ns M o t (by omega)) (ns M o (t+1) (by omega)) := pathEdge M (Or.inl rfl)
          have sr := subrow G x xp (ns M o t (by omega)) {ns M o (t-1) (by omega),ns M o (t+1) (by omega)} (by intro u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at hu; rcases hu with rfl|rfl <;> assumption)
          rw [Finset.sum_pair (neqDep (by omega)),xt,xt] at sr; exact drec.trans sr
      · rw [tail _ (by omega),mul_zero]; exact trivialRow
    · simpa only [x,siteNs,depNs,ite_eq_right hz,ite_eq_right eq,mul_zero] using trivialRow
  by_contra! hz
  exact ray fun y => (hs y).trans (mul_le_mul_of_nonneg_right hz (Finset.sum_nonneg fun j _ => sq_nonneg _))
