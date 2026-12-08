import Lemmas.CIICoefficientEquiv

namespace CartanClassicalInstantonSymbols
open Bicolor

private theorem cii_word_ideal_iff {q k : ℕ} (w : ExteriorWords (k+2) (CiiBare q)) :
    w ∈ ciiFormalIdeal q k ↔
    ∃ b : Shifted k (CiiPos q), lefschetz (E := CiiPos q) ciiU ciiV b = exteriorMap (k+2) (CiiPos q) w := by
  have hker : (primitiveMap (E := CiiPos q) (k := k) ciiU ciiV).ker = ciiFormalIdeal q k := primitive_kernel _ _
  have HQ := Submodule.Quotient.mk_eq_zero (lefschetz (E := CiiPos q) (k := k) ciiU ciiV).range (x := exteriorMap (k+2) (CiiPos q) w)
  exact ⟨fun hw => HQ.mp (LinearMap.mem_ker.mp (hker.ge hw)), fun h => hker.le (LinearMap.mem_ker.mpr (HQ.mpr h))⟩

/-- The coefficient Koszul exactness theorem lifted to representatives of the colored-word quotient. -/
theorem cii_word_exact_of_coeff {q k : ℕ} (j : Fin q)
    (hD : ∀ {l : ℕ} (v : ExteriorWords l (CiiBare q)),
      (ciiCoefficientEquiv q (l+1) (l+1) (exteriorMap (l+1) (CiiPos q) (ciiWordD j v))).val =
        ciiKCD j (ciiCoefficientEquiv q l l (exteriorMap l (CiiPos q) v)).val)
    (hL : ∀ {l : ℕ} (v : Shifted l (CiiPos q)),
      (ciiCoefficientEquiv q (l+2) (l+2) (lefschetz (E := CiiPos q) ciiU ciiV v)).val =
        ciiKCL (ciiCoefficientEquiv q (l+2) l v).val)
    (h : k+2 < q) (w : ExteriorWords (k+2) (CiiBare q)) (hw : ciiWordD j w ∈ ciiFormalIdeal q (k+1)) :
    ∃ t : ExteriorWords (k+1) (CiiBare q), w - ciiWordD j t ∈ ciiFormalIdeal q k := by
  obtain ⟨b, hb⟩ := (cii_word_ideal_iff (k := k+1) _).mp hw
  let a := ciiCoefficientEquiv q (k+2) (k+2) (exteriorMap (k+2) (CiiPos q) w)
  let b' := ciiCoefficientEquiv q ((k+1)+2) (k+1) b
  have hclosed : ciiKCD j a.val = ciiKCL b'.val := by
    change ciiKCD j (ciiCoefficientEquiv q (k+2) (k+2) _).val = ciiKCL (ciiCoefficientEquiv q ((k+1)+2) (k+1) b).val
    rw [← hD w, ← hL b, hb]
  have h₁ : (((k+2 : ℕ) : ℤ)-1) = ((k+1 : ℕ) : ℤ) := by omega
  have hbh : ciiKCHom (((k+2 : ℕ) : ℤ)+1) (((k+2 : ℕ) : ℤ)-1) b'.val := by
    rw [h₁, show (((k+2 : ℕ) : ℤ)+1) = ((k+1+2 : ℕ) : ℤ) by omega]
    exact b'.property
  obtain ⟨δ, hδ, γ, hγ, he⟩ := (ciiKC_exact_iff j h (by omega) a.property).mp ⟨b'.val,hbh,hclosed⟩
  rw [h₁] at hδ
  rw [show (((k+2 : ℕ) : ℤ)-2) = (k : ℤ) by omega] at hγ
  obtain ⟨d,hd'⟩ := (ciiCoefficientEquiv q (k+1) (k+1)).surjective ⟨δ,hδ⟩
  obtain ⟨g,hg'⟩ := (ciiCoefficientEquiv q (k+2) k).surjective ⟨γ,hγ⟩
  obtain ⟨t,ht⟩ := (bicolor_exterior_kernel (k+1) (CiiPos q)).2 d
  refine ⟨t, (cii_word_ideal_iff _).mpr ⟨g, ?_⟩⟩
  apply (ciiCoefficientEquiv q (k+2) (k+2)).injective
  apply Subtype.ext
  have hext := (exteriorMap (k+2) (CiiPos q)).map_sub w (ciiWordD j t)
  erw [hL g,hg',hext,map_sub,Submodule.coe_sub,hD t,ht,hd']
  exact eq_sub_iff_add_eq.mpr he.symm

end CartanClassicalInstantonSymbols
