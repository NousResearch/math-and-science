import Lemmas.OrdMarksBudget
open scoped Classical
noncomputable section
private theorem ordCount {n} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R : Finset (Fin n)) : let P := fun i => icoPart c i\R; icoInt G c (Finset.univ\R) = (∑ i, (icoOrdDS G (P i) (P i):ℝ))/2 ∧ ∀ i, icoInt G c (P i) = (icoOrdDS G (P i) (P i):ℝ)/2 := by
  intro P
  let S := Finset.univ\R
  have eq (i : Fin 3) : S.filter (fun v => c v=i) = P i := by ext v; simp [S,P,icoPart]; tauto
  have cv {i} {v} (h : v ∈ P i) : c v = i := by simpa [icoPart] using (Finset.mem_sdiff.mp h).1
  constructor
  · unfold icoInt; apply congrArg (fun z : ℝ => z/2)
    let d (v : Fin n) := ((S.filter (fun w => c w=c v ∧ G.Adj v w)).card:ℝ)
    change (∑ v ∈ S, d v) = _
    rw [← Finset.sum_fiberwise S c d]; apply Finset.sum_congr rfl; intro i _; rw [eq]; unfold icoOrdDS; push_cast
    apply Finset.sum_congr rfl; intro v hv; dsimp only [d]; rw [cv hv,←eq,Finset.filter_filter]
  · intro i; unfold icoInt; apply congrArg (fun z : ℝ => z/2); unfold icoOrdDS; push_cast; apply Finset.sum_congr rfl; intro v hv
    have H : (P i).filter (fun w => c w = c v ∧ G.Adj v w) = (P i).filter (G.Adj v) := by ext w; simp only [Finset.mem_filter]; constructor; tauto; rintro ⟨hw,h⟩; exact ⟨hw,(cv hw).trans (cv hv).symm,h⟩
    rw [H]

theorem icoOrdClassCases {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R U : Finset (Fin n)) (hu : U ⊆ R) (D η : ℝ) (hD : 0 ≤ D) (hη : 0 < η) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (hs : ∀ i, |((icoPart c i).card : ℝ) - (n:ℝ)/3| ≤ D) (hr : (R.card:ℝ) ≤ D) (hbig : 96*(D+1) ≤ n) : let k := (U.card:ℝ); icoInt G c (Finset.univ\R)+(∑ v ∈ U,icoSigned G c v) ≤ 2*(n:ℝ)/3+η*n+(4*k+2)*D+144*k*(2:ℝ)^U.card*(D+1)+3*(18+32/η)*D + k*(2+7*D+4*(2:ℝ)^U.card*(15*D+4)) := by
  intro k
  let P (i : Fin 3) := icoPart c i\R
  let q (i : Fin 3) := (icoOrdDS G (P i) (P i):ℝ)
  let C := 10+32/η
  have nz : 0 ≤ (n:ℝ) := by positivity
  have f := Nat.floor_le hD
  have big (i : Fin 3) : 12*(⌊D⌋₊+1)< (P i).card := by
    have HH := abs_le.mp (hs i)
    have hl := Finset.card_le_card_sdiff_add_card (s:=icoPart c i) (t:=R)
    have hr' : ((icoPart c i).card:ℝ) ≤ (P i).card+R.card := by exact_mod_cast hl
    have H : (12:ℝ)*((⌊D⌋₊:ℝ)+1) < (P i).card := by linarith
    exact_mod_cast H
  have bg : 48*(D+1) ≤ n := by linarith
  obtain ⟨tot,part⟩ := ordCount G c R
  change icoInt G c (Finset.univ\R) = (∑ i,q i)/2 at tot
  have k0 : 0 ≤ k := by positivity
  have D1 : 0 ≤ D+1 := by linarith
  have p0 : 0 ≤ (2:ℝ)^U.card := by positivity
  have e0 : 0 ≤ η*n := mul_nonneg hη.le nz
  have c0 : 0 ≤ C := by dsimp [C]; positivity
  by_cases active : ∀ i : Fin 3, ∃ j : Fin 3, i ≠ j ∧ η*n ≤ q j
  · choose j hj using active
    have ext (i : Fin 3) := icoOrdMatchingLoss G c R D η hD hη hf hed big i (j i) (hj i).1 (hj i).2
    choose T hT hm hl using ext
    obtain ⟨s,hsmall⟩ := icoOrdThreeMatch G c R D hf hed big T hT hm
    let A (i : Fin 3) := if i=s then ∅ else (T i).filter (fun v => ((T i).filter (G.Adj v)).Nonempty)
    have As : A s = ∅ := by simp [A]
    have sub (i : Fin 3) : A i ⊆ P i := by by_cases H : i=s; simp [A,H]; dsimp [A]; rw [ite_eq_right H]; exact (Finset.filter_subset _ _).trans (hT i)
    have mark (i) (v) (hv : v ∈ A i) : ∃ w ∈ P i, G.Adj v w := by
      by_cases H : i=s
      · simp [A,H] at hv
      · simp only [A,ite_eq_right H,Finset.mem_filter] at hv
        obtain ⟨w,hw⟩ := hv.2
        exact ⟨w,hT i (Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2⟩
    have count (i : Fin 3) (hi : i≠s) : ((A i).card:ℝ) = icoOrdDS G (T i) (T i) := by
      apply Nat.cast_inj.mpr
      simp only [A,ite_eq_right hi,icoOrdDS]; rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro x hx
      have H := hm i x hx
      split_ifs with ne
      · have := Finset.card_pos.mpr ne; omega
      · have := Finset.not_nonempty_iff_eq_empty.mp ne; simp [this]
    have hh (i : Fin 3) : q i ≤ (A i).card+(C+8)*D := by
      have H := hl i
      change q i ≤ (icoOrdDS G (T i) (T i):ℝ)+C*D at H
      by_cases h : i=s
      · subst i; rw [As]; have H' : (icoOrdDS G (T s) (T s):ℝ) ≤ 8*(⌊D⌋₊:ℝ) := by exact_mod_cast hsmall
        simp; linarith only [H,H',f]
      · rw [count i h]; nlinarith only [H,hD]
    have b := icoOrdMarksBudget G c R U hu D hD hf hed hs hr bg A s As mark sub
    have H := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 3))) (fun i _ => hh i)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    rw [tot]; dsimp only [C] at H
    have non : 0 ≤ k*(2+7*D+4*(2:ℝ)^U.card*(15*D+4)) := by positivity
    have non' : 0 ≤ (18+32/η)*D := by positivity
    change _ ≤ 2*(n:ℝ)/3+(4*k+2)*D+144*k*(2:ℝ)^U.card*(D+1) at b
    nlinarith only [b,H,non,non',e0]
  · push Not at active; obtain ⟨a,ha⟩ := active
    have order : ∀ a : Fin 3, ∃ b e : Fin 3, b≠a ∧ e≠a ∧ e≠b := by decide
    obtain ⟨b,e,hb,he,hbe⟩ := order a
    have perm : (∑ i,q i) = q a+q b+q e := by rw [Fin.sum_univ_three]; fin_cases a <;> fin_cases b <;> fin_cases e <;> first | contradiction | ac_rfl
    have H := icoSingleBudget G c R U hu a b e hb he hbe D hD hf hed hs hr bg
    rw [part a] at H; change q a/2+_ ≤ 2*(n:ℝ)/3+2*D+k*(2+7*D+4*(2:ℝ)^U.card*(15*D+4)) at H
    rw [tot,perm]
    have B0 : 0 ≤ 144*k*(2:ℝ)^U.card*(D+1) := by positivity
    have B1 : 0 ≤ 3*(18+32/η)*D := by positivity
    nlinarith only [H,ha b hb.symm,ha e he.symm,B0,B1,mul_nonneg k0 hD]
