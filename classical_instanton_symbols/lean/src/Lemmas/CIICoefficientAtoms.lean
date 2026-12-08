import Lemmas.CIICoefficientEquiv
import Lemmas.BicolorSignedInsertion
namespace CartanClassicalInstantonSymbols
open Bicolor
variable {q k m : ℕ}
noncomputable def ciiEarlier (j : Fin q) (s : Fin 2) (x : CiiWord q) := ((ciiSupport x).filter (· < toLex (j,s))).card
lemma cii_earlier (j : Fin q) (s : Fin 2) (x : CiiWord q) : ciiEarlier j s x = (∑ i ∈ Finset.Iio j, ciiWeight (x i)) + (if s=1 ∧ ciiOccupied (x j) 0 then 1 else 0) := by
  classical
  have hI : Finset.Iio j = Finset.univ.filter (· < j) := by ext; simp
  rw [hI,Finset.sum_filter]
  unfold ciiEarlier ciiSupport
  simp only [Finset.filter_filter,Finset.card_filter]
  change (∑ p : Fin q × Fin 2, if ciiOccupied (x p.1) p.2 = true ∧ toLex p < toLex (j,s) then 1 else 0) = _
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,Prod.Lex.toLex_lt_toLex]
  have he := Finset.sum_ite_eq' Finset.univ j (fun i => if s=1 ∧ ciiOccupied (x i) 0 then 1 else 0)
  simp only [Finset.mem_univ,ite_true] at he
  rw [← he,← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
  rcases lt_trichotomy i j with hij|rfl|hji
  · simp [hij,ne_of_lt hij]; generalize x i = v; fin_cases v <;> decide
  · generalize x i = v; fin_cases s <;> fin_cases v <;> norm_num [ciiOccupied]
  · simp [not_lt_of_gt hji,ne_of_gt hji]
lemma ciiCoeff_read (f : CiiKey q m k →₀ ℂ) (a : Fin (m+1)) (t : Fin k ↪o CiiPos q) : (ciiCoefficientEquiv q m k f).val a.val (ciiTupleWord q k t).val = f (a,t) := by
  change (LinearEquiv.ofBijective _ (cii_read_bijective q m k)) ((LinearEquiv.ofBijective _ (cii_read_bijective q m k)).symm _) (a,t) = _
  rw [LinearEquiv.apply_symm_apply]; rfl
lemma ciiCoeff_single (a : Fin (m+1)) (t : Fin k ↪o CiiPos q) (c : ℂ) (n : ℤ) (x : CiiWord q) : (ciiCoefficientEquiv q m k (Finsupp.single (a,t) c)).val n x = if (a.val : ℤ) = n ∧ embSet t = ciiSupport x then c else 0 := by
  classical
  have hs (u : Fin k ↪o CiiPos q) : ciiSupport (ciiTupleWord q k u).val = embSet u := cii_support_state _
  by_cases hx : ciiDegree x = k
  · by_cases hn : 0 ≤ n ∧ n ≤ m
    · let b : Fin (m+1) := ⟨n.toNat,by omega⟩
      let u := (ciiTupleWord q k).symm ⟨x,hx⟩
      have hb : (b.val : ℤ) = n := Int.toNat_of_nonneg hn.1
      have hu : (ciiTupleWord q k u).val = x := congrArg Subtype.val ((ciiTupleWord q k).apply_symm_apply ⟨x,hx⟩)
      rw [←hb,←hu,ciiCoeff_read,Finsupp.single_apply,hs]
      congr 1; apply propext; simp only [Prod.mk.injEq,Int.natCast_inj,Fin.val_inj]; constructor
      · rintro ⟨h₁,rfl⟩; exact ⟨h₁,rfl⟩
      · rintro ⟨h₁,h₂⟩; exact ⟨h₁,Set.powersetCard.ofFinEmbEquiv.injective (Subtype.ext h₂)⟩
    · rw [(ciiCoefficientEquiv q m k _).property n x (by omega),ite_eq_right (by rintro ⟨h,_⟩; omega)]
  · have hh : embSet t ≠ ciiSupport x := by intro h; have ha := congrArg Finset.card h; rw [cii_card_support] at ha; exact hx (ha.symm.trans (Set.powersetCard.ofFinEmbEquiv t).property)
    rw [(ciiCoefficientEquiv q m k _).property n x (by omega),ite_eq_right (by rintro ⟨_,h⟩; exact hh h)]
end CartanClassicalInstantonSymbols
