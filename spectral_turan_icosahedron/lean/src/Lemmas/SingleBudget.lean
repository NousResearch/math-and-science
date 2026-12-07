import Lemmas.OneOrdinaryClass
import Lemmas.SignedDensity
open scoped Classical
noncomputable section
private theorem threeProd (x : Fin 3 → ℝ) (a b e : Fin 3) (hab : b ≠ a) (hae : e ≠ a) (hbe : e ≠ b) : x 0*x 1*x 2 = x a*x b*x e := by fin_cases a <;> fin_cases b <;> fin_cases e <;> first | contradiction | ac_rfl

theorem icoSingleBudget {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R U : Finset (Fin n)) (hu : U ⊆ R) (a b e : Fin 3) (hab : b ≠ a) (hae : e ≠ a) (hbe : e ≠ b) (D : ℝ) (hD : 0 ≤ D) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (hs : ∀ i, |((icoPart c i).card : ℝ) - (n:ℝ)/3| ≤ D) (hr : (R.card:ℝ) ≤ D) (hbig : 48*(D+1) ≤ n) : icoInt G c (icoPart c a \ R) + (∑ v ∈ U, icoSigned G c v) ≤ (2:ℝ)*n/3 + 2*D + (U.card:ℝ)*(2+7*D+4*(2:ℝ)^U.card*(15*D+4)) := by
  let P (i : Fin 3) := icoPart c i \ R
  let m := (n:ℝ)/3
  let sz (i : Fin 3) := ((P i).card:ℝ)
  let N (v : Fin n) (i : Fin 3) := (((P i).filter (G.Adj v)).card:ℝ)
  let p := icoMaskDensity G c R
  let prod (v : Fin n) := p v 0 * p v 1 * p v 2
  have sub (i : Fin 3) : (P i).card ≤ (icoPart c i).card := Finset.card_le_card Finset.sdiff_subset
  have bound (i : Fin 3) : m-2*D ≤ sz i ∧ sz i ≤ m+D := by
    have H := abs_le.mp (hs i)
    have lo_n : (icoPart c i).card ≤ (P i).card + R.card := Finset.card_le_card_sdiff_add_card
    have lo_r : ((icoPart c i).card:ℝ) ≤ sz i + R.card := by dsimp only [sz]; exact_mod_cast lo_n
    have up_r : sz i ≤ (icoPart c i).card := by dsimp only [sz]; exact_mod_cast sub i
    dsimp [m]; constructor <;> linarith
  have lower (i : Fin 3) : (n:ℝ)/4 ≤ sz i := by have H := (bound i).1; dsimp [m] at H; linarith
  have pos (i : Fin 3) : 0 < sz i := by linarith [lower i]
  have cap (i : Fin 3) : sz i ≤ n := by linarith [(bound i).2,show m=(n:ℝ)/3 from rfl]
  have pp (v i) : 0 ≤ p v i ∧ p v i ≤ 1 := by
    change 0 ≤ N v i / sz i ∧ N v i / sz i ≤ 1
    have le : N v i ≤ sz i := by dsimp only [N,sz]; exact_mod_cast Finset.card_filter_le (P i) (G.Adj v)
    exact ⟨div_nonneg (by dsimp [N]; positivity) (pos i).le,(div_le_iff₀ (pos i)).mpr (by simpa using le)⟩
  have pp3 (v : Fin n) : prod v ≤ 1 := by
    have h := mul_le_mul (pp v 0).2 (pp v 1).2 (pp v 1).1 (by norm_num)
    simpa [prod] using mul_le_mul h (pp v 2).2 (pp v 2).1 (by norm_num)
  have sgn (v : Fin n) : icoSigned G c v ≤ sz a*prod v + 7*D := by
    have q := icoSignedDensityPoint G c R v D hD (fun i => by have H := (abs_le.mp (hs i)).2; linarith)
    change icoSigned G c v ≤ m*prod v + R.card + 4*D at q
    have nz : 0 ≤ prod v := mul_nonneg (mul_nonneg (pp v 0).1 (pp v 1).1) (pp v 2).1
    nlinarith only [q,hr,mul_nonneg (sub_nonneg.mpr (bound a).1) nz,mul_nonneg hD (sub_nonneg.mpr (pp3 v))]
  have hfloor := Nat.floor_le hD
  have hfill (i : Fin 3) : 9*⌊D⌋₊+3 ≤ (P i).card := by
    have H : 9*(⌊D⌋₊:ℝ)+3 ≤ sz i := by linarith [lower i]
    dsimp only [sz] at H; exact_mod_cast H
  have HH := icoOneOrdinaryClass G c R U hu a b e hab hae hbe D hf hed (by change 6*⌊D⌋₊+3 ≤ (P b).card; have H := hfill b; omega) (hfill e)
  let E := icoInt G c (P a)
  have ei : 2*E = ∑ v ∈ P a, (((P a).filter (G.Adj v)).card:ℝ) := by
    dsimp [E,icoInt]; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply Finset.sum_congr rfl; intro v hv
    have hcv : c v=a := by simpa [icoPart] using (Finset.mem_sdiff.mp hv).1
    have hcw (w) (hw : w ∈ P a) : c w=a := by simpa [icoPart] using (Finset.mem_sdiff.mp hw).1
    have eq : (P a).filter (fun w => c w=c v ∧ G.Adj v w) = (P a).filter (G.Adj v) := by
      ext w; simp only [Finset.mem_filter]; constructor
      · tauto
      · rintro ⟨hw,he⟩; exact ⟨hw,(hcw w hw).trans hcv.symm,he⟩
    rw [eq]
  have mulp (v i) : p v i * sz i = N v i := div_mul_cancel₀ _ (pos i).ne'
  have eq (v : Fin n) : N v a*N v b*N v e = sz a*prod v*(sz b*sz e) := by
    rw [←mulp v a,←mulp v b,←mulp v e]; dsimp [prod]; rw [threeProd _ a b e hab hae hbe]; ring
  let K := (U.card:ℝ)
  let B0 := (2:ℝ)^U.card * (6*(⌊D⌋₊:ℝ)+2)
  let C0 := (2:ℝ)^U.card * (9*(⌊D⌋₊:ℝ)+2)
  have Hreal : (∑ v ∈ P a, (((P a).filter (G.Adj v)).card:ℝ))*sz b*sz e + 2*(∑ v ∈ U, N v a*N v b*N v e) ≤ 4*(sz a+K)*sz b*sz e + 2*K*sz a*(B0*sz e+sz b*C0) := by dsimp only [N,sz,K,B0,C0,P]; exact_mod_cast HH
  rw [← ei] at Hreal
  simp_rw [eq,← Finset.sum_mul,← Finset.mul_sum] at Hreal
  have ab : sz a ≤ 4*sz b := by linarith [cap a,lower b]
  have ac : sz a ≤ 4*sz e := by linarith [cap a,lower e]
  have pro : 0 < sz b*sz e := mul_pos (pos _) (pos _)
  have kb : 0 ≤ 2*K*B0*sz e := by dsimp [K,B0,sz]; positivity
  have kc : 0 ≤ 2*K*C0*sz b := by dsimp [K,C0,sz]; positivity
  have HE : E+sz a*(∑ v ∈ U, prod v) ≤ 2*(sz a+K) + 4*K*(B0+C0) := by
    apply (mul_le_mul_iff_left₀ pro).mp
    nlinarith only [Hreal,mul_le_mul_of_nonneg_right ab kb,mul_le_mul_of_nonneg_right ac kc]
  have st := Finset.sum_le_sum (s:=U) (fun v _ => sgn v)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at st
  change E + _ ≤ _
  have Cb : B0 + C0 ≤ (2:ℝ)^U.card*(15*D+4) := by dsimp [B0,C0]; nlinarith only [mul_le_mul_of_nonneg_left hfloor (show 0 ≤ (2:ℝ)^U.card by positivity)]
  change _ ≤ 2*(n:ℝ)/3 + 2*D + K*(2+7*D+4*(2:ℝ)^U.card*(15*D+4))
  have ss : (∑ v ∈ U, icoSigned G c v) ≤ sz a*(∑ v ∈ U, prod v)+K*(7*D) := by dsimp [K]; linarith only [st]
  have top := (bound a).2
  dsimp only [m] at top
  nlinarith only [ss,HE,top,mul_le_mul_of_nonneg_left Cb (show 0 ≤ K by positivity)]
