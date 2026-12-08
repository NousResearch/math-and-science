import Lemmas.Sp3Peel
namespace F4Sp3Sp1InstantonComplex
noncomputable section
def sp3WedgeRow (p : Fin 28 × Fin 21) := cwedge (Pi.single p.1 (1:ℂ)) (splitForm ⟨p.2.val,by omega⟩)
private abbrev Z (c : Fin 28 × Fin 21 → ℂ) (a b d : Fin 28) := ∑ g : Fin 21, c (a,g) * (splitEntry (spG g) b d : ℂ)
private theorem relation (c : Fin 28 × Fin 21 → ℂ) (hc : ∑ p, c p • sp3WedgeRow p = 0) (a b d : Fin 28) (hab : a<b) (hbd : b<d) : Z c a b d - Z c b a d + Z c d a b = 0 := by
  let t : IncTuple 3 := ⟨![a,b,d],Fin.strictMono_iff_lt_succ.mpr (by intro j; fin_cases j <;> first | exact hab | exact hbd)⟩
  have hv := congrFun hc t
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at hv
  have entry (p : Fin 28 × Fin 21) : sp3WedgeRow p t = (if a=p.1 then (splitEntry (spG p.2) b d : ℂ) else 0) - (if b=p.1 then (splitEntry (spG p.2) a d : ℂ) else 0) + (if d=p.1 then (splitEntry (spG p.2) a b : ℂ) else 0) := by
    let f (x : Fin 3) : ℂ := (-1:ℂ) ^ x.val * (if t.1 x = p.1 then 1 else 0) * splitForm (spG p.2) ⟨t.1 ∘ x.succAbove,t.2.comp (Fin.strictMono_succAbove x)⟩
    simp only [sp3WedgeRow,cwedge,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply]
    change (∑ x : Fin 3, f x) = _
    rw [Fin.sum_univ_three]
    change ((-1:ℂ)^0 * (if a=p.1 then 1 else 0) * (splitEntry (spG p.2) b d : ℂ) + (-1:ℂ)^1 * (if b=p.1 then 1 else 0) * (splitEntry (spG p.2) a d : ℂ) + (-1:ℂ)^2 * (if d=p.1 then 1 else 0) * (splitEntry (spG p.2) a b : ℂ)) = _
    split_ifs <;> simp [sub_eq_add_neg]
  simp_rw [entry] at hv
  simp only [Fintype.sum_prod_type, mul_add,mul_sub,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hv
  have collapse (x : Fin 28) (f : Fin 28 → Fin 21 → ℂ) : (∑ y, ∑ g, if x=y then f y g else 0) = ∑ g, f x g := by rw [Finset.sum_comm]; simp
  simpa only [collapse] using hv
private theorem mixed (i j : Fin 14) : spLo i < spHi j := by change i.val < j.val+14; omega
private theorem zlo (c : Fin 28 × Fin 21 → ℂ) (a : Fin 28) (i j : Fin 14) : Z c a (spLo i) (spLo j) = 0 := by
  have E (g : Fin 21) : splitEntry (spG g) (spLo i) (spLo j) = 0 := by simp [splitEntry,spG,spLo,g.isLt,j.isLt,not_le.mpr j.isLt]
  simp [Z,E]
private theorem zhi (c : Fin 28 × Fin 21 → ℂ) (a : Fin 28) (i j : Fin 14) : Z c a (spHi i) (spHi j) = 0 := by
  have E (g : Fin 21) : splitEntry (spG g) (spHi i) (spHi j) = 0 := by simp [splitEntry,spG,spHi,g.isLt]
  simp [Z,E]
theorem sp3_wedge_independent : LinearIndependent ℂ sp3WedgeRow := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have L (i j k : Fin 14) (hij : i<j) : Z c (spLo i) (spLo j) (spHi k) = Z c (spLo j) (spLo i) (spHi k) := by
    have H := relation c hc (spLo i) (spLo j) (spHi k) hij (mixed _ _)
    rw [zlo,add_zero,sub_eq_zero] at H; exact H
  have R (i j k : Fin 14) (hij : i<j) : Z c (spHi i) (spLo k) (spHi j) = Z c (spHi j) (spLo k) (spHi i) := by
    have H := relation c hc (spLo k) (spHi i) (spHi j) (mixed _ _) (by change i.val+14 < j.val+14; omega)
    rw [zhi,zero_sub,neg_add_eq_zero] at H; exact H
  have left := sp3_peel false (fun i g => c (spLo i,g)) (by intro i j k; rcases lt_trichotomy i j with hij|rfl|hji; exact L i j k hij; rfl; exact (L j i k hji).symm)
  have right := sp3_peel true (fun i g => c (spHi i,g)) (by intro i j k; rcases lt_trichotomy i j with hij|rfl|hji; exact R i j k hij; rfl; exact (R j i k hji).symm)
  rintro ⟨i,g⟩
  by_cases hi : i.val < 14
  · exact left ⟨i.val,hi⟩ g
  · let j : Fin 14 := ⟨i.val-14,by omega⟩
    have he : spHi j = i := Fin.ext (by change i.val-14+14=i.val; omega)
    rw [← he]; exact right j g
end
end F4Sp3Sp1InstantonComplex
