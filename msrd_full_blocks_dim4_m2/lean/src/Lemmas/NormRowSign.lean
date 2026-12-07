import Lemmas.MooreParity

theorem srNormRowSign {F K I : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] [Fintype I] (hd : Module.finrank F K=2) (m:ℕ) (hq : Fintype.card F=4*m+3) (e : I ≃ Fˣ) (z : K) (nz : z≠0) (b c x y : I → K) (nb : ∀ i, b i≠0) (hN : ∀ i, algebraMap F K (e i:F)=(c i)^(Fintype.card F+1)) (h : ∀ i, z*b i=c i*(x i*y i^(Fintype.card F)-y i*x i^(Fintype.card F))) : (∏ i, b i)^((Fintype.card F+1)*(2*m+1))=-1 := by
  classical
  let q := Fintype.card F
  let r := 2*m+1
  let N := (q+1)*r
  have B (i:I) : (z*b i)^N = (algebraMap F K (e i:F))^r := by
    have H := h i
    let t := x i*y i^q-y i*x i^q
    have nt : t≠0 := by intro et; exact mul_ne_zero nz (nb i) (by change z*b i=c i*t at H; simpa [et] using H)
    rw [H,mul_pow,show (x i*y i^q-y i*x i^q)^N=1 from srMooreParity hd m hq _ _ nt,mul_one,hN,←pow_mul]
  have P := Finset.prod_congr (s₁:=Finset.univ) rfl (fun i _ => B i)
  simp_rw [mul_pow,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_pow] at P
  have cp : Fintype.card I = q-1 := (Fintype.card_congr e).trans (Fintype.card_units (α:=F))
  have kn : Fintype.card K=q^2 := by rw [Module.card_eq_pow_finrank (K:=F) (V:=K),hd]
  have eq : N*Fintype.card I = (Fintype.card K-1)*r := by
    rw [cp,kn]; dsimp [N]; have hh : q=4*m+3 := hq
    have h1 : q-1=4*m+2 := by omega
    have H : q^2=(q+1)*(q-1)+1 := by rw [h1,hh]; ring
    have h2 : q^2-1=(q+1)*(q-1) := by omega
    rw [h2]; ring
  have scalar : (z^N)^Fintype.card I=1 := by rw [←pow_mul,eq,pow_mul,FiniteField.pow_card_sub_one_eq_one z nz,one_pow]
  have perm : (∏ i, algebraMap F K (e i:F))= -1 := by
    rw [Fintype.prod_equiv e _ (fun j => algebraMap F K (j:F)) (fun _ => rfl),←map_prod]
    have base := congrArg (fun u : Fˣ => (u:F)) (FiniteField.prod_univ_units_id_eq_neg_one (K:=F))
    simpa using congrArg (algebraMap F K) base
  change (∏ i, b i)^N= -1
  rw [scalar,one_mul,perm] at P
  exact P.trans (show (-1:K)^r= -1 from (show Odd r from ⟨m,rfl⟩).neg_one_pow)
