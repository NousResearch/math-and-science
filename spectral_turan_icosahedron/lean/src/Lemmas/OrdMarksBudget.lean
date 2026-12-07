import Lemmas.OrdMatchAverage
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
private theorem ordPartsCount {n} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R U : Finset (Fin n)) : let P := fun i => icoPart c i\R; (∑ v ∈ U, icoDeg G v) ≤ U.card*R.card + ∑ i, (∑ x ∈ P i, ((icoMask G U x).card:ℝ)) := by
  intro P
  let N (v : Fin n) := Finset.univ.filter (G.Adj v)
  have cap (v : Fin n) : (N v).card ≤ R.card+∑ i, ((P i).filter (G.Adj v)).card := by
    have H := Finset.card_eq_sum_card_fiberwise (s:=N v\R) (t:=Finset.univ) (f:=c) (fun w _ => Finset.mem_univ _)
    have eq (i) : (N v\R).filter (fun w => c w=i) = (P i).filter (G.Adj v) := by ext w; simp [P,N,icoPart]; tauto
    simp_rw [eq] at H; rw [←H,add_comm]; exact Finset.card_le_card_sdiff_add_card
  have st := Finset.sum_le_sum (s:=U) (fun v _ => cap v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at st
  rw [Finset.sum_comm (s:=U)] at st
  have swap (i : Fin 3) : (∑ v ∈ U, ((P i).filter (G.Adj v)).card) = ∑ x ∈ P i, (icoMask G U x).card := by simp only [icoMask,Finset.card_filter]; rw [Finset.sum_comm]
  simp_rw [swap] at st
  change (∑ v ∈ U, ((N v).card:ℝ)) ≤ _
  exact_mod_cast st

theorem icoOrdMarksBudget {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R U : Finset (Fin n)) (hu : U ⊆ R) (D : ℝ) (hD : 0 ≤ D) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (hs : ∀ i, |((icoPart c i).card : ℝ) - (n:ℝ)/3| ≤ D) (hr : (R.card:ℝ) ≤ D) (hbig : 48*(D+1) ≤ n) (A : Fin 3 → Finset (Fin n)) (small : Fin 3) (hnone : A small = ∅) (hmarks : ∀ i, ∀ v ∈ A i, ∃ w ∈ icoPart c i\R, G.Adj v w) (hA : ∀ i, A i ⊆ icoPart c i\R) : (∑ i, ((A i).card:ℝ))/2 + (∑ v ∈ U, icoSigned G c v) ≤ 2*(n:ℝ)/3 + (4*U.card+2)*D + 144*U.card*(2:ℝ)^U.card*(D+1) := by
  let P (i : Fin 3) := icoPart c i\R
  let m := (n:ℝ)/3
  let k := (U.card:ℝ)
  let sz (i : Fin 3) := ((P i).card:ℝ)
  let L (i : Fin 3) := ∑ x ∈ P i, ((icoMask G U x).card:ℝ)
  let Q (i : Fin 3) := 2*L i + (A i).card
  let B := 2*k*((2:ℝ)^U.card*(12*((⌊D⌋₊:ℝ)+1)))
  have bound (i : Fin 3) : (n:ℝ)/4 ≤ sz i ∧ sz i ≤ m+D := by
    have H := abs_le.mp (hs i)
    have lo_n : (icoPart c i).card ≤ (P i).card + R.card := Finset.card_le_card_sdiff_add_card
    have lo_r : ((icoPart c i).card:ℝ) ≤ sz i + R.card := by dsimp only [sz]; exact_mod_cast lo_n
    have up_r : sz i ≤ (icoPart c i).card := by dsimp only [sz]; exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : P i ⊆ icoPart c i)
    dsimp [m]; constructor <;> linarith
  have pos (i : Fin 3) : 0 < sz i := by linarith [(bound i).1]
  have hn (i : Fin 3) : (P i).Nonempty := Finset.card_pos.mp (by have H := pos i; dsimp only [sz] at H; exact_mod_cast H)
  have am := icoOrdMatchAverage G c R U hu D hf hed A small hnone hmarks hA hn
  change (∑ i, (Q i-B)/sz i) ≤ 4*k+4 at am
  have pB : 0 ≤ B := by dsimp [B,k]; positivity
  have pt (i : Fin 3) : Q i ≤ (m+D)*((Q i-B)/sz i) + 4*B := by
    have nz : 0 ≤ Q i := by dsimp only [Q,L]; positivity
    have up : m+D ≤ 4*sz i := by dsimp [m]; linarith [(bound i).1]
    apply le_of_mul_le_mul_right _ (pos i)
    have eq : ((m+D)*((Q i-B)/sz i)+4*B)*sz i = (m+D)*(Q i-B)+4*B*sz i := by field_simp [ne_of_gt (pos i)]
    rw [eq]; nlinarith only [mul_le_mul_of_nonneg_right (bound i).2 nz,mul_le_mul_of_nonneg_right up pB]
  have st := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 3))) (fun i _ => pt i)
  simp only [Q,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at st
  have Lsum := ordPartsCount G c R U
  change (∑ v ∈ U,icoDeg G v) ≤ k*R.card+∑ i,L i at Lsum
  have ss (v : Fin n) : icoSigned G c v ≤ icoDeg G v - (2*m-D) := by have H := (abs_le.mp (hs (c v))).2; dsimp [icoSigned,m]; linarith
  have SS := Finset.sum_le_sum (s:=U) (fun v _ => ss v)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at SS
  have MB := mul_le_mul_of_nonneg_left am (show 0 ≤ m+D by dsimp [m]; positivity)
  have f := Nat.floor_le hD
  have bb : B ≤ 24*k*(2:ℝ)^U.card*(D+1) := by dsimp [B]; nlinarith only [mul_le_mul_of_nonneg_left f (show 0 ≤ k*(2:ℝ)^U.card by positivity)]
  rw [mul_div_assoc]; change _ ≤ 2*m+(4*k+2)*D+144*k*(2:ℝ)^U.card*(D+1)
  change (∑ v ∈ U,icoSigned G c v) ≤ (∑ v ∈ U,icoDeg G v) - (k*(2*m)-k*D) at SS
  change (2*(∑ i,L i)+(∑ i, ((A i).card:ℝ))) ≤ (m+D)*(∑ i, (Q i-B)/sz i)+4*((3:ℝ)*B) at st
  nlinarith only [st,Lsum,SS,MB,bb,mul_le_mul_of_nonneg_left hr (show 0 ≤ k by positivity)]
