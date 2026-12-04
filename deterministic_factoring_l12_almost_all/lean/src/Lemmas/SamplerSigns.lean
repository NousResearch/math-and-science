import Lemmas.SpectralPrimeSampler
namespace V7
noncomputable section
private def qSign (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ →* ℤˣ := Units.map (quadraticChar (ZMod p)).toMonoidHom
private theorem qSign_onto (p : ℕ) [Fact p.Prime] (hp : 2<p) : Function.Surjective (qSign p) := by
  intro e;rcases Int.units_eq_one_or e with rfl|rfl
  · exact ⟨1,map_one _⟩
  · obtain ⟨t,ht⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];omega)
    have ht0 : t≠0 := by rintro rfl;exact ht IsSquare.zero
    exact ⟨Units.mk0 t ht0, Units.ext (quadraticChar_neg_one_iff_not_isSquare.mpr ht)⟩
private theorem qFiberCard {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq H] (f : G →* H) (hf : Function.Surjective f) (h : H) : Fintype.card G = Fintype.card H * (Finset.univ.filter (fun g : G => f g=h)).card := by
  classical
  have card (b : H) : Fintype.card {g // f g=b} = Fintype.card f.ker := Fintype.card_congr (MonoidHom.fiberEquivKerOfSurjective hf b)
  calc Fintype.card G = ∑ b : H, Fintype.card {g // f g=b} := by rw [←Fintype.card_sigma];exact (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm
       _ = Fintype.card H * Fintype.card f.ker := by simp [card]
       _ = _ := by rw [←card h,Fintype.card_subtype]
private theorem signHit {M : ℕ} [NeZero M] {K Y : ℝ} (hK : 0<K) (hE : samplerErr K Y M ≤ 1/8)
    (H : ∀ (B T : Finset (ZMod M)ˣ), B.Nonempty → (∀ r ∈ samplerPrimes Y, r.Coprime M) → (∀ z∈T, ∀ r∈samplerPrimes Y, ∀ u :(ZMod M)ˣ, (u:ZMod M)=r → u*z∉B) → (T.card:ℝ)*((B.card:ℝ)/Fintype.card (ZMod M)ˣ) ≤ (Fintype.card (ZMod M)ˣ:ℝ)*(2*samplerErr K Y M)^2*(1-(B.card:ℝ)/Fintype.card (ZMod M)ˣ))
    (hc : ∀ r∈samplerPrimes Y, r.Coprime M) (f : (ZMod M)ˣ →* ℤˣ × ℤˣ) (hf : Function.Surjective f) (b : ℤˣ × ℤˣ) : ∃ r∈samplerPrimes Y, ∃ u : (ZMod M)ˣ, (u:ZMod M)=r ∧ f u=b := by
  classical
  let B := Finset.univ.filter (fun u => f u=b)
  let T := Finset.univ.filter (fun u => f u=1)
  obtain ⟨w,hw⟩ := hf b
  have hn : B.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩
  have hB : Fintype.card (ZMod M)ˣ = 4*B.card := by simpa [B,Fintype.card_prod,Fintype.card_units_int] using qFiberCard f hf b
  have hT : Fintype.card (ZMod M)ˣ = 4*T.card := by simpa [T,Fintype.card_prod,Fintype.card_units_int] using qFiberCard f hf 1
  by_contra! hno
  have bad := H B T hn hc (by
    intro z hz r hr u hu hhit;apply hno r hr u hu
    have hz' := (Finset.mem_filter.mp hz).2;have hit := (Finset.mem_filter.mp hhit).2
    simpa only [map_mul,hz',mul_one] using hit)
  let G : ℝ := Fintype.card (ZMod M)ˣ
  have hG : 0<G := by dsimp [G];positivity
  have bR : G = 4*(B.card:ℝ) := by dsimp [G];exact_mod_cast hB
  have tR : G = 4*(T.card:ℝ) := by dsimp [G];exact_mod_cast hT
  have bd : (B.card:ℝ)/G=1/4 := (div_eq_iff hG.ne').mpr (by linarith)
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hlog : 0 ≤ Real.log ((M:ℝ)*3) := Real.log_nonneg (by linarith)
  have he : 0 ≤ samplerErr K Y M := by unfold samplerErr; positivity
  change (T.card:ℝ)*((B.card:ℝ)/G) ≤ G*(2*samplerErr K Y M)^2*(1-(B.card:ℝ)/G) at bad
  rw [bd] at bad
  have hsq := pow_le_pow_left₀ (by linarith : 0≤2*samplerErr K Y M) (by linarith : 2*samplerErr K Y M ≤ 1/4) 2
  nlinarith only [bad,mul_le_mul_of_nonneg_left hsq hG.le,tR,hG]
/-- The sampler contains a separating prime and a small nonsquare for choosing the marked chart. -/
theorem samplerSigns (hs : Spectral) : ∃ K : ℝ, 0<K ∧ ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (Y : ℝ), 2<p → p<q → ⌈Real.exp 1*Y⌉₊ < p → Real.exp 4 ≤ Y → samplerErr K Y 1 ≤ 1/2 → samplerErr K Y (p*q) ≤ 1/8 → (∃ s ∈ samplerPrimes Y, IsSquare (s : ZMod p) ∧ ¬ IsSquare (s : ZMod q)) ∧ (∃ v ∈ samplerPrimes Y, ¬ IsSquare (v : ZMod p)) := by
  classical
  obtain ⟨K,hK,H⟩ := spectralPrimeSampler hs
  refine ⟨K,hK,?_⟩; intro p q _ _ Y hp hpq hceil hY hsmall he
  let E := ZMod.chineseRemainder ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr hpq.ne)
  let U := (Units.mapEquiv E.toMulEquiv).trans MulEquiv.prodUnits
  let f := ((qSign p).prodMap (qSign q)).comp U.toMonoidHom
  have hf : Function.Surjective f := by
    intro ⟨a,b⟩;obtain ⟨x,hx⟩ := qSign_onto p hp a;obtain ⟨y,hy⟩ := qSign_onto q (by omega) b
    refine ⟨U.symm (x,y),?_⟩;simp [f,U.apply_symm_apply,hx,hy]
  have get (b : ℤˣ × ℤˣ) : ∃ r∈samplerPrimes Y, quadraticChar (ZMod p) (r:ZMod p)=(b.1:ℤ) ∧ quadraticChar (ZMod q) (r:ZMod q)=(b.2:ℤ) := by
    have cop (r : ℕ) (hr : r∈samplerPrimes Y) : r.Coprime (p*q) := by
      obtain ⟨hi,hrp,_⟩ := Finset.mem_filter.mp hr
      have hl := Finset.mem_range.mp hi
      exact ((Nat.coprime_primes hrp Fact.out).mpr (by omega)).mul_right ((Nat.coprime_primes hrp Fact.out).mpr (by omega))
    obtain ⟨r,hr,u,hu,hb⟩ := signHit hK he (H Y (p*q) (by nlinarith) hY hsmall) cop f hf b
    have ep := congrArg (fun z : ℤˣ × ℤˣ => (z.1:ℤ)) hb
    have eq := congrArg (fun z : ℤˣ × ℤˣ => (z.2:ℤ)) hb
    change quadraticChar (ZMod p) (E (u:ZMod (p*q))).1 = _ at ep
    change quadraticChar (ZMod q) (E (u:ZMod (p*q))).2 = _ at eq
    rw [hu,map_natCast] at ep eq
    exact ⟨r,hr,ep,eq⟩
  obtain ⟨s,hs',hsp,hsq⟩ := get (1,-1)
  obtain ⟨v,hv,hvp,_⟩ := get (-1,1)
  have hz : (s:ZMod p)≠0 := by intro h;have hz' := quadraticChar_eq_zero_iff.mpr h;rw [hz'] at hsp;norm_num at hsp
  exact ⟨⟨s,hs',(quadraticChar_one_iff_isSquare hz).mp hsp,quadraticChar_neg_one_iff_not_isSquare.mp hsq⟩,v,hv,quadraticChar_neg_one_iff_not_isSquare.mp hvp⟩
end
end V7
