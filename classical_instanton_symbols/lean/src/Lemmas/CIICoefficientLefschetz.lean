import Lemmas.CIICoefficientEquiv
import Mathlib.GroupTheory.Perm.Fin
namespace CartanClassicalInstantonSymbols
open Bicolor
variable {q k : ℕ}
private abbrev pairT (j : Fin q) (t : Fin k ↪o CiiPos q) : Fin (k+2) → CiiPos q := Fin.cons (toLex (j,0)) (Fin.cons (toLex (j,1)) (t : Fin k → CiiPos q))
private lemma pair_sign (j : Fin q) (t : Fin k ↪o CiiPos q) (hi : Function.Injective (pairT j t)) : sgn (Tuple.sort (pairT j t)) = 1 := by
  classical
  let x := pairT j t
  let p := Tuple.sort x
  have hs : StrictMono (x ∘ p) := (Tuple.monotone_sort x).strictMono_of_injective (hi.comp p.injective)
  have he (i l : Fin (k+2)) : p.symm i < p.symm l ↔ x i < x l := by simpa [Function.comp_def] using (hs.lt_iff_lt (a := p.symm i) (b := p.symm l)).symm
  have hp : Equiv.Perm.sign p = 1 := by
    rw [← Equiv.Perm.sign_inv, Equiv.Perm.sign_eq_prod_prod_Iio]
    apply Finset.prod_eq_one; intro l _
    rw [← Finset.univ_inter (Finset.Iio l), ← Finset.prod_ite_mem]
    simp only [Finset.mem_Iio,Equiv.Perm.coe_inv, he]
    refine Fin.cases ?_ (fun h => ?_) l
    · simp
    · refine Fin.cases ?_ (fun z => ?_) h
      · rw [Fin.prod_univ_succ]; simp [x,pairT,Prod.Lex.lt_iff]
      · rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.succ_pos,Fin.succ_lt_succ_iff,ite_true, x,pairT,Fin.cons_zero,Fin.cons_succ]
        have Hz : (toLex (j,(0 : Fin 2)) < t z) ↔ (toLex (j,(1 : Fin 2)) < t z) := by
          obtain ⟨⟨b,d⟩,hd⟩ := (@toLex (Fin q × Fin 2)).surjective (t z)
          have hu : t z ≠ toLex (j,0) := fun h => Fin.succ_ne_zero _ (@hi z.succ.succ 0 (by simpa [pairT] using h))
          have hv : t z ≠ toLex (j,1) := fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ (@hi z.succ.succ (0 : Fin (k+1)).succ (by simpa [pairT] using h)))
          have hb : b ≠ j := by rintro rfl; fin_cases d <;> first | exact hu hd.symm | exact hv hd.symm
          simp [←hd,Prod.Lex.lt_iff,Ne.symm hb]
        have ht (i : Fin k) : (if i < z then (if t i < t z then (1:ℤˣ) else -1) else 1) = 1 := by by_cases h : i < z <;> simp [h,t.strictMono.lt_iff_lt]
        simp_rw [ht]
        by_cases H : toLex (j,(0 : Fin 2)) < t z
        · simp [H,Hz.mp H]
        · simp [H,mt Hz.mpr H]
  simpa [sgn,x,p] using congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) hp
private noncomputable abbrev tw {r : ℕ} (t : Fin r ↪o CiiPos q) : CiiWord q := (ciiTupleWord q r t).val
private lemma tw_occ {r : ℕ} (t : Fin r ↪o CiiPos q) (j : Fin q) (s : Fin 2) : ciiOccupied (tw t j) s ↔ toLex (j,s) ∈ Set.range t := by
  rw [← cii_mem_support]
  change toLex (j,s) ∈ ciiSupport (ciiStateOf (Finset.univ.map t.toEmbedding)) ↔ _
  simp [Set.mem_range]
private lemma pair_inj (j : Fin q) (t : Fin k ↪o CiiPos q) : Function.Injective (pairT j t) ↔ tw t j = 0 := by
  simp only [pairT, Fin.cons_injective_iff, Fin.range_cons, Set.mem_insert_iff, ← tw_occ, t.injective, and_true]
  generalize tw t j = d; fin_cases d <;> norm_num [ciiOccupied]
private lemma occ_ext (d e : Fin 4) (h : ∀ s, ciiOccupied d s ↔ ciiOccupied e s) : d=e := by
  have h0 := h 0; have h1 := h 1
  fin_cases d <;> fin_cases e <;> norm_num [ciiOccupied] at *
private lemma pair_word (j : Fin q) (t : Fin k ↪o CiiPos q) (hi : Function.Injective (pairT j t)) : tw (sortedEmb _ hi) = Function.update (tw t) j 3 := by
  have hr : Set.range ⇑(sortedEmb _ hi) = Set.range (pairT j t) := (Tuple.sort (pairT j t)).surjective.range_comp (pairT j t)
  funext b; apply occ_ext; intro s
  rw [tw_occ,hr, pairT, Fin.range_cons, Fin.range_cons]
  by_cases hb : b = j
  · subst b; fin_cases s <;> simp [ciiOccupied]
  · simp [tw_occ,Set.mem_insert_iff,hb]
private lemma tw_single {m r : ℕ} (a : Fin (m+1)) (t : Fin r ↪o CiiPos q) (c : ℂ) (n : ℤ) (x : CiiWord q) : (ciiCoefficientEquiv q m r (Finsupp.single (a,t) c)).val n x = if n = a.val ∧ x = tw t then c else 0 := by
  classical
  let f (z : ℤ) (y : CiiWord q) : ℂ := if z = a.val ∧ y = tw t then c else 0
  have hf : ciiKCHom m r f := by
    intro z y h
    apply ite_eq_right; rintro ⟨rfl,rfl⟩
    have he := (ciiTupleWord q r t).property
    change ciiDegree (tw t) = r at he; omega
  suffices hh : ciiCoefficientEquiv q m r (Finsupp.single (a,t) c) = ⟨f,hf⟩ from congrArg (fun y : ciiHomSpace q m r => y.val n x) hh
  apply (cii_read_bijective q m r).1
  let e := LinearEquiv.ofBijective _ (cii_read_bijective q m r)
  change e (e.symm _) = _
  rw [e.apply_symm_apply]
  funext ⟨b,v⟩
  change Finsupp.single (a,t) c (b,v) = if (b.val : ℤ) = a.val ∧ tw v = tw t then c else 0
  have ht : tw v = tw t ↔ v = t := ⟨fun h => (ciiTupleWord q r).injective (Subtype.ext h), fun h => h ▸ rfl⟩
  simp only [Finsupp.single_apply,Prod.mk.injEq,Int.ofNat_inj,ht,← Fin.ext_iff]
  by_cases ha : a = b <;> by_cases hv : t = v <;> simp_all [eq_comm]
private lemma update_test (j : Fin q) (x y : CiiWord q) : x j = 3 ∧ Function.update x j 0 = y ↔ y j = 0 ∧ x = Function.update y j 3 := by
  constructor
  · rintro ⟨h,rfl⟩; simp [Function.update_idem,← h]
  · rintro ⟨h,rfl⟩; simp [Function.update_idem,← h]
private lemma column_coeff (j : Fin q) (a : Fin (k+3)) (t : Fin k ↪o CiiPos q) (c : ℂ) (n : ℤ) (x : CiiWord q) : (ciiCoefficientEquiv q (k+2) (k+2) (c • normal a (pairT j t))).val n x = if x j = 3 then (ciiCoefficientEquiv q (k+2) k (Finsupp.single (a,t) c)).val n (Function.update x j 0) else 0 := by
  classical
  rw [tw_single]
  by_cases hi : Function.Injective (pairT j t)
  · simp only [normal,dite_eq_left hi,pair_sign j t hi,one_smul,Finsupp.smul_single,smul_eq_mul,mul_one,tw_single,pair_word]
    have h := (pair_inj j t).mp hi
    have H := update_test j x (tw t)
    split_ifs <;> first | rfl | exfalso; tauto
  · have H := update_test j x (tw t)
    have h := mt (pair_inj j t).mpr hi
    simp only [normal,dite_eq_right hi,smul_zero,map_zero,ZeroMemClass.coe_zero,Pi.zero_apply]
    split_ifs <;> first | rfl | exfalso; tauto

theorem cii_coeff_l {q k : ℕ} (w : Bicolor.Shifted k (CiiPos q)) : (ciiCoefficientEquiv q (k+2) (k+2) (Bicolor.lefschetz (E := CiiPos q) ciiU ciiV w)).val = ciiKCL (ciiCoefficientEquiv q (k+2) k w).val := by
  classical
  induction w using Finsupp.induction_linear with
  | zero => funext n x; simp [ciiKCL]
  | add w v hw hv =>
    simp only [map_add,Submodule.coe_add,hw,hv]; funext n x
    simp only [ciiKCL,Pi.add_apply,← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; split <;> simp
  | single z c =>
    obtain ⟨a,t⟩ := z; funext n x
    simp only [lefschetz,Finsupp.linearCombination_single,omegaColumn,Finset.smul_sum,map_sum,Submodule.coe_sum,Finset.sum_apply,ciiKCL]
    apply Finset.sum_congr rfl; intro j _; exact column_coeff j a t c n x
end CartanClassicalInstantonSymbols
