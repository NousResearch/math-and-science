import Lemmas.HolePairBudget

def SRsmallPattern {K : Type} [Field K] (q : ℕ) (r s c d : K) : Prop :=
  r ≠ 0 ∧ s ≠ 0 ∧ r ≠ 1 ∧ s ≠ 1 ∧ r ≠ s ∧ r^q=r ∧ s^q=s ∧
  (∀ x, x^(q+1)=r → c*x+d ≠ 0) ∧
  (∀ y, y^(q+1)=s → c*y+d ≠ y-1) ∧
  (∀ z, z^(q+1)=1 → c*z+d ≠ 0 ∧ c*z+d ≠ z-1) ∧
  (∀ x y z, x^(q+1)=r → y^(q+1)=s → z^(q+1)=1 → (c*z+d)*(y-x) ≠ (z-x)*(y-1))

theorem srSmallNormalize (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (hq : 4 ≤ Fintype.card F) (A B : Fin (Fintype.card F+1) → Fˣ → K) (hg : ∀ p, SRgood F K (A p) (B p)) (hc : ∀ i j, i ≠ j → (∑ p, SRhit (A p) (B p) i j) ≤ 2) : ∃ r s c d : K, SRsmallPattern (Fintype.card F) r s c d := by
  classical
  let q := Fintype.card F
  let i : Fˣ := 1
  obtain ⟨j,hji⟩ := Fintype.exists_ne_of_one_lt_card (α:=Fˣ) (by rw [Fintype.card_units]; omega) i
  obtain ⟨p,hp,hp'⟩ : ∃ p, A p i ≠ A p j ∧ B p i ≠ B p j := by
    by_contra! h
    have H (p) : SRhit (A p) (B p) i j = 1 := if_pos ⟨hji.symm, or_iff_not_imp_left.mpr (h p)⟩
    have := hc i j hji.symm
    simp only [H, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  let a := A p
  let b := B p
  let h := (b i-b j)/(a j-a i)
  have ha : a j-a i ≠ 0 := sub_ne_zero.mpr hp.symm
  have hb : b i-b j ≠ 0 := sub_ne_zero.mpr hp'
  have hh : h ≠ 0 := div_ne_zero hb ha
  have cross : (a j-a i)*h=b i-b j := by dsimp [h]; field_simp
  have meet : a i*h+b i=a j*h+b j := by linear_combination -cross
  let k : Fˣ := Units.mk0 (Algebra.norm F h) (by simpa using hh)
  have hk : h^(q+1)=algebraMap F K (k:F) := by
    change _ = algebraMap F K (Algebra.norm F h)
    rw [FiniteField.algebraMap_norm_eq_pow, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K:=F) (V:=K), hd]
    congr 1
    have he : (q^2-1)/(q-1)=q+1 := by
      obtain ⟨t,ht⟩ : ∃ t, q=t+1 := ⟨q-1,by dsimp [q]; omega⟩
      rw [ht]; apply Nat.div_eq_of_eq_mul_left (by omega)
      have eq : (t+1)^2=t*(t+2)+1 := by ring
      rw [eq,Nat.add_sub_cancel,Nat.add_sub_cancel]; ring
    exact he.symm
  obtain ⟨g₁,g₃⟩ := hg p
  have hki : k ≠ i := by intro e; exact g₁ _ _ hji.symm h (e ▸ hk) meet
  have hkj : k ≠ j := by intro e; exact g₁ _ _ hji h (e ▸ hk) meet.symm
  let t (u : Fˣ) : K := algebraMap F K ((u:F)/(k:F))
  have tinj : Function.Injective t := by
    intro u v huv
    apply Units.ext
    exact (div_left_inj' k.ne_zero).mp ((algebraMap F K).injective huv)
  have tzero (u) : t u ≠ 0 := by simp [t]
  have tk : t k=1 := by simp [t]
  have tp (u) : (t u)^q=t u := by simp only [t, ←map_pow]; rw [FiniteField.pow_card]
  have liftZ (u z) (hz : z^(q+1)=t u) : (h*z)^(q+1) = algebraMap F K (u:F) := by
    rw [mul_pow, hk, hz]; change algebraMap F K _ * algebraMap F K _ = _; rw [←map_mul]; congr 1; field_simp
  let D := b i-b j
  let c := (a k-a i)*h/D
  let d := (b k-b i)/D
  let L (u : Fˣ) (z : K) := a u*(h*z)+b u
  have lj (z) : L j z = L i z + D*(z-1) := by dsimp [L,D]; linear_combination z*cross
  have lk (z) : L k z = L i z + D*(c*z+d) := by dsimp [L,D,c,d]; field_simp [hb]; ring
  have avoid (u v : Fˣ) (huv : u≠v) (z : K) (hz : z^(q+1)=t u) : L u z ≠ L v z := g₁ u v huv (h*z) (liftZ u z hz)
  refine ⟨t i,t j,c,d,tzero _,tzero _,?_,?_,tinj.ne hji.symm,tp _,tp _,?_,?_,?_,?_⟩
  · rw [←tk]; exact tinj.ne hki.symm
  · rw [←tk]; exact tinj.ne hkj.symm
  · intro x hx E; exact avoid i k hki.symm x hx (by rw [lk,E]; ring)
  · intro y hy E; exact avoid j k hkj.symm y hy (by rw [lk,lj,E])
  · intro z hz; rw [←tk] at hz
    constructor
    · intro E; exact avoid k i hki z hz (by rw [lk,E]; ring)
    · intro E; exact avoid k j hkj z hz (by rw [lk,lj,E])
  · intro x y z hx hy hz E
    have hxy : y-x ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact tinj.ne hji (hy.symm.trans hx))
    let v := y-x
    let m := v*a i + D*(y-1)/h
    let n := v*b i-D*x*(y-1)
    apply g₃ i j k hji.symm hkj.symm hki.symm m n v (Or.inr (Or.inr hxy))
    refine ⟨⟨h*x,liftZ _ _ hx,?_⟩,⟨h*y,liftZ _ _ hy,?_⟩,⟨h*z,liftZ _ _ (hz.trans tk.symm),?_⟩⟩
    · change v*L i x=m*(h*x)+n; dsimp [v,L,m,n]; field_simp [hh]; ring
    · change v*L j y=m*(h*y)+n; rw [lj]; dsimp [v,L,m,n]; field_simp [hh]; ring
    · change v*L k z=m*(h*z)+n; rw [lk]; dsimp [v,L,m,n]; field_simp [hh]; linear_combination D*E
