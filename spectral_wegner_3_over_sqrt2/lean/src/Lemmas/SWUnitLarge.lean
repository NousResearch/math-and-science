import Lemmas.SWHalfFits
import Lemmas.SWSlots
open SpectralWegner3Sqrt2
private theorem cdub {x y c : ℕ} (hy : 0 < y) (h : x ≤ c*y) : swCd x y ≤ c := by
  unfold swCd; apply Nat.le_of_lt_succ; apply (Nat.div_lt_iff_lt_mul hy).2; rw [Nat.succ_mul]; omega
private theorem unitFit (k n d b q c : ℕ) (hk : 5 ≤ k) (hd : 0<d) (hq : 0<q) (hn : 0<n) (hb : 0<b) (hbody : q*(k+1) ≤ n ∧ n ≤ c*q) (hcost : c+b ≤ 2*k+1) (hden : n ≤ 3*(d*b)) (hp : d*b ≤ n) (hcap : d*b*(k-2) ≤ (b-1)*n) : swFits n k 1 (d*b) := by
  have hw : swW k 1 = 2*k+1 := by simp [swW,swPairs]
  have ht : swT k 1 = 1 := by simp [swT]; omega
  have ha : swA n k 1 (d*b) = swCd (d*b*(k-2)) n + 1 := by simp [swA]
  have h₁ := cdub hn hcap
  have ha' : 0 < swA n k 1 (d*b) ∧ swA n k 1 (d*b) ≤ b := by omega
  have hq' := (Nat.le_div_iff_mul_le (by omega : 0<k+1)).2 hbody.1
  have hd' := (Nat.le_div_iff_mul_le ha'.1).2 (Nat.mul_le_mul_left d ha'.2)
  have fc : swF n (k+1) ≤ c := cdub (by omega) (hbody.2.trans (Nat.mul_le_mul_left c hq'))
  have fb : swF (d*b) (swA n k 1 (d*b)) ≤ b := cdub (by omega) ((Nat.mul_comm d b).le.trans (Nat.mul_le_mul_left b hd'))
  unfold swFits; rw [ht,hw]
  refine ⟨by omega,hp,ha'.1,ha'.2.trans (by simpa using Nat.mul_le_mul_right b hd),by omega⟩
private theorem regularFit (k n q b c : ℕ) (hk : 5 ≤ k) (hq : 0<q) (hb : 0<b) (hn : q*(k+1) ≤ n ∧ n ≤ c*q) (hcost : c+b ≤ 2*k+1) (hden : n ≤ 3*(q*b)) (hp : q*b ≤ n) : swFits n k 1 (q*b) := by
  have e : k-2+3=k+1 := by omega
  have step : q*(k-2) + 3*q ≤ n := by rw [Nat.mul_comm 3 q, ← Nat.mul_add,e]; exact hn.1
  have m := Nat.mul_le_mul_right b step
  have hb' : (b-1)*n + n = b*n := by rw [← Nat.succ_mul, show (b-1).succ = b by omega]
  apply unitFit k n q b q c hk hq hq (by nlinarith only [hn.1,hq,hk]) hb hn hcost hden hp
  nlinarith only [m,hden,hb']
private theorem arithmetic (k n : ℕ) (hk : 500 ≤ k) (hn : 2*k+2 ≤ n) : ∃ p, swFits n k 1 p := by
  by_cases hv : 6*(k+1) ≤ n
  · exact ⟨_,swHalfFits k n 1 (by omega) hn (by decide) (Or.inl hv)⟩
  by_cases h : n ≤ 3*k
  · exact ⟨_,regularFit k n 2 ((n+5)/6) ((n+1)/2) (by omega) (by decide) (by omega) ⟨by omega,by omega⟩ (by omega) (by omega) (by omega)⟩
  by_cases h' : n < 3*(k+1)
  · let b := k/2
    have hb : (b-1)*n + n = b*n := by dsimp [b]; rw [← Nat.succ_mul, show (k/2-1).succ = k/2 by omega]
    refine ⟨_,unitFit k n 3 b 2 ((n+1)/2) (by omega) (by decide) (by decide) (by omega) (by dsimp [b];omega) ⟨by omega,by omega⟩ (by dsimp [b];omega) (by dsimp [b];omega) (by dsimp [b];omega) ?_⟩
    have e : 3*(k-2)+7 ≤ n := by omega
    have := Nat.mul_le_mul_right b e
    have big : n ≤ 7*b := by dsimp [b]; omega
    nlinarith only [this,hb,big]
  by_cases h4 : n < 4*(k+1)
  · exact ⟨_,regularFit k n 3 ((n+8)/9) ((n+2)/3) (by omega) (by decide) (by omega) ⟨by omega,by omega⟩ (by omega) (by omega) (by omega)⟩
  by_cases h5 : n < 5*(k+1)
  · exact ⟨_,regularFit k n 4 ((n+11)/12) ((n+3)/4) (by omega) (by decide) (by omega) ⟨by omega,by omega⟩ (by omega) (by omega) (by omega)⟩
  exact ⟨_,regularFit k n 5 ((n+14)/15) ((n+4)/5) (by omega) (by decide) (by omega) ⟨by omega,by omega⟩ (by omega) (by omega) (by omega)⟩
theorem swUnitLarge {n L k : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (r : ℝ) (_hr : r ≤ 3/Real.sqrt 2) (_hs : SpectralRadiusLe G r) (hp : swPacked L h) (hk : 500 ≤ k) (hl : 2*k+2 ≤ L) (hb : swTier h = 1) : swOn (graphPower G k) (swKeep M k) (2*k+1) := by
  obtain ⟨p,hp'⟩ := arithmetic k L hk hl
  have ht : swT k 1 = 1 := by simp [swT]; omega
  obtain ⟨hd,hpl,ha,hap,hcost⟩ := hp'
  rw [ht] at hd ha hap hcost
  have hh (i : Fin L) : min (h i) ((k-1)/2) ≤ 1 := by have := Finset.le_sup (f:=h) (Finset.mem_univ i); unfold swTier at hb; omega
  obtain ⟨f,hf⟩ := swSlots M hp hl (T:=1) ⟨by decide,by omega⟩ hh hd hpl ⟨ha,hap⟩
  have hc : swF L (k+1) + swF p (swA L k 1 p) ≤ 2*k+1 := by simpa [swW,swPairs] using hcost
  exact ⟨fun v => (f v).castLE hc, fun u v huv e => hf u v huv (Fin.ext (congrArg (fun z : Fin (2*k+1) => z.val) e))⟩
