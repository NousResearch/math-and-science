import Lemmas.OffDiagSquare

theorem srParityContradiction {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K=2) (m : ℕ) (hq : Fintype.card F=4*m+3) (d : Fin (Fintype.card F) → Fin (Fintype.card F) → K) (ds : ∀ i j, d i j=d j i) (dd : ∀ i, d i i=1) (rows : ∀ i, (∏ j, d i j)^((Fintype.card F+1)*(2*m+1))=(-1:K)) : False := by
  classical
  let e := (Fintype.card F+1)*(2*m+1)
  have oddq : Odd (Fintype.card F) := ⟨2*m+1,by omega⟩
  have hK : Fintype.card K=(Fintype.card F)^2 := by rw [Module.card_eq_pow_finrank (K:=F) (V:=K),hd]
  have exp : 2*e=Fintype.card K-1 := by
    rw [hK]; dsimp [e]; rw [hq]
    have H : (4*m+3)^2 = 2*((4*m+3+1)*(2*m+1))+1 := by ring
    omega
  obtain ⟨t,ht⟩ := srOffDiagSquare d ds dd
  have H := congrArg (fun a : K => a^e) ht
  change (∏ i, ∏ j, d i j)^e=(t*t)^e at H
  rw [←Finset.prod_pow] at H
  simp only [show ∀ i, (∏ j, d i j)^e = -1 from rows,Finset.prod_const,Finset.card_univ,Fintype.card_fin,oddq.neg_one_pow] at H
  have ne : t≠0 := by rintro rfl; simp [e] at H
  have P := FiniteField.pow_card_sub_one_eq_one t ne
  rw [←sq,←pow_mul,exp,P] at H
  have h2 : (2:F)≠0 := by
    intro eq
    have H2 : Fintype.card F % 2 = 0 := FiniteField.even_card_iff_char_two.mp (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by simpa using eq))
    omega
  apply h2; apply (algebraMap F K).injective; rw [map_ofNat,map_zero]; linear_combination -H
