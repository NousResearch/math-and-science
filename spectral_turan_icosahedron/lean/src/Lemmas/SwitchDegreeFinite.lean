import Lemmas.CutEnergyBounds
import Lemmas.RewireRayleigh
open scoped Classical
noncomputable section

private theorem weightError {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin n)) : |(∑ w ∈ S, x w) - S.card| ≤ ∑ w, |x w-1| := by
  have t : (∑ w ∈ S, x w) - S.card = ∑ w ∈ S, (x w-1) := by simp [Finset.sum_sub_distrib]
  rw [t]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)

/-- Coarse edit error in one parameter, with the switch threshold fixed at n/100. -/
theorem icoSwitchDegreeFinite {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (x : Fin n → ℝ) (h : icoBest G) (hn : 200 ≤ n) (η : ℝ) (hη : 0 < η) (hb : ∀ i, |((icoPart c i).card : ℝ) - n/3| ≤ η*n) (hbal : η ≤ 1/12) (hc : icoInt G c Finset.univ + icoHole G c ≤ η^2/12*(n:ℝ)^2) (hp : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = n) (he : ∀ i, (∑ j, if G.Adj i j then x j else 0) = icoRad G*x i) (hr : 2*(n:ℝ)/3 ≤ icoRad G) : ∀ v, (2/3 - 20*η)*n ≤ icoDeg G v ∧ (2/3 - 20*η)*n ≤ icoRad G*x v := by
  let r := icoRad G
  let V := ∑ i, (x i-1)^2
  let L := ∑ i, |x i-1|
  let d := n/100
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have rp : 0 < icoRad G := by linarith
  have ei : 0 ≤ icoInt G c Finset.univ := by unfold icoInt; positivity
  have zh : 0 ≤ icoHole G c := by unfold icoHole; positivity
  have en := icoCutEnergyBounds G c x 0 r (by norm_num) (fun v => ⟨hp v,icoPerronTwo (by omega) G x hp hs he hr v⟩) hs he
  have vv : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have var : (2*(n:ℝ)/3)*V ≤ 8*icoInt G c Finset.univ := by change _ + r*V + _ ≤ _ at en; dsimp [r] at en; nlinarith [mul_nonneg (sub_nonneg.mpr hr) np.le, mul_nonneg (sub_nonneg.mpr hr) vv]
  have cs : L^2 ≤ n*V := by simpa [L,V] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) (fun i => |x i-1|)
  have err : L ≤ η*n := by
    by_contra! hbad
    have pos : 0 < L + η*n := by linarith [mul_pos hη np]
    nlinarith only [cs,var,hc,zh,mul_pos (sub_pos.mpr hbad) pos]
  intro v
  let A := icoPart c (c v)
  let miss (w : Fin n) := (Finset.univ.filter (fun u => c u ≠ c w ∧ ¬ G.Adj w u)).card
  let B := Finset.univ.filter (fun w => d < miss w)
  let S := (Finset.univ \ A) \ B
  have av : v ∈ A := by simp [A,icoPart]
  have hv : v ∉ S := by simp [S,av]
  have a1 := abs_le.mp (hb (c v)); change -(η*n) ≤ (A.card:ℝ)-n/3 ∧ (A.card:ℝ)-n/3 ≤ η*n at a1
  have an : (n:ℝ)/4 ≤ A.card := by nlinarith [mul_nonneg (sub_nonneg.mpr hbal) np.le,a1.1]
  have ac : 12*d+12 < A.card := by
    have a4 : n ≤ 4*A.card := by exact_mod_cast (show (n:ℝ) ≤ 4*A.card by linarith)
    dsimp [d]; omega
  have good (w : Fin n) (hw : w∈S) : (A.filter fun u => ¬G.Adj w u).card ≤ d := by
    have hb' := (Finset.mem_sdiff.mp hw).2; have ha' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2
    have neq : c w ≠ c v := by simpa [A,icoPart] using ha'
    have sm : miss w ≤ d := by simpa [B] using hb'
    apply le_trans _ sm; apply Finset.card_le_card; intro u hu; obtain ⟨hu,na⟩ := Finset.mem_filter.mp hu; have ue : c u = c v := (Finset.mem_filter.mp hu).2; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eq => neq (eq.symm.trans ue),na⟩
  have sw := icoRewireRayleigh G v S hv h (icoGoodNeighborSwitch G v A S hv h.1 ac good) rp x hp he
  have bs : (B.card : ℝ)*(d+1) ≤ 2*icoHole G c := by
    calc _ = ∑ _w ∈ B, ((d:ℝ)+1) := by simp [mul_add]
         _ ≤ ∑ w ∈ B, (miss w : ℝ) := Finset.sum_le_sum fun w hw => by exact_mod_cast (show d+1 ≤ miss w from (Finset.mem_filter.mp hw).2)
         _ ≤ ∑ w, (miss w : ℝ) := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
         _ = _ := by unfold icoHole; dsimp [miss]; ring
  have dlow : (n:ℝ) ≤ 100*((d:ℝ)+1) := by exact_mod_cast (show n ≤ 100*(d+1) by dsimp [d]; omega)
  have bn : (B.card:ℝ)*n ≤ 200*icoHole G c := by nlinarith only [bs,mul_le_mul_of_nonneg_left dlow (Nat.cast_nonneg B.card)]
  have bb : (B.card:ℝ) ≤ 17*η*n := by
    apply le_of_mul_le_mul_right _ np; nlinarith only [bn,hc,ei,mul_nonneg (sub_nonneg.mpr (show η ≤ 1 by linarith)) (mul_nonneg hη.le (sq_nonneg (n:ℝ))),mul_nonneg hη.le (sq_nonneg (n:ℝ))]
  have sc : n ≤ A.card+B.card+S.card := by
    have ca := Finset.le_card_sdiff A (Finset.univ : Finset (Fin n)); have cb := Finset.le_card_sdiff B (Finset.univ \ A); simp only [Finset.card_univ,Fintype.card_fin] at ca; dsimp [S]; omega
  have sr : (n:ℝ) ≤ A.card+B.card+S.card := by exact_mod_cast sc
  have wa := (abs_le.mp (weightError x S)).1
  let N := Finset.univ.filter (fun j => G.Adj v j)
  have we := (abs_le.mp (weightError x N)).2
  have eq : (∑ w ∈ N, x w) = icoRad G*x v := by simpa [N,Finset.sum_filter] using he v
  rw [eq] at we; dsimp [L] at err
  constructor
  · change _ ≤ (N.card:ℝ); linarith only [a1.2,bb,sr,wa,we,sw,err]
  · linarith only [a1.2,bb,sr,wa,sw,err,mul_nonneg hη.le np.le]
