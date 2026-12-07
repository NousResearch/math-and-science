import Lemmas.RepairGain
open SpectralTuranIcosahedron
open scoped Classical

theorem icoRepairFinite {n d : ℕ} (G : SimpleGraph (Fin n)) (hg : icoBest G) (c : Fin n → Fin 3) (P : Fin 3 → Finset (Fin n)) (p q : Fin n) (hpq : p ≠ q) (hc : ∀ a w, w ∈ P a → c w = a) (hbig : ∀ a, 12*(d+1) < (P a).card) (hmiss : ∀ a z, (z = p ∨ z = q ∨ c z ≠ a) → ((P a).filter (fun w => ¬G.Adj z w)).card ≤ d) (x : Fin n → ℝ) (he : ∀ i, (∑ j, if G.Adj i j then x j else 0) = icoRad G*x i) (hp : 73/50 ≤ x p) (hq : 73/50 ≤ x q) (hw : ∀ i, i ≠ p → i ≠ q → 24/25 ≤ x i ∧ x i ≤ 26/25) : icoJoin G := by
  let k := icoRepairColor c p q
  have t0 (i) : k i = 0 ↔ i = p := by
    have hn : (Fin.natAdd 2 (c i) : Fin 5) ≠ 0 := by intro e; have h := congrArg Fin.val e; change 2 + (c i).val = 0 at h; omega
    by_cases a : i = p
    · simp [k,icoRepairColor,a]
    · by_cases b : i = q <;> simp [k,icoRepairColor,a,b,hn]
  have t1 (i) : k i = 1 ↔ i = q := by
    change (if i = p then 0 else if i = q then 1 else Fin.natAdd 2 (c i)) = 1 ↔ _
    split_ifs with h h' <;> simp [h, Fin.natAdd, Fin.ext_iff] <;> omega
  have small (i : Fin 5) (hi : i.val < 2) : (icoPart k i).card = 1 := by
    have g : i = 0 ∨ i = 1 := by omega
    rcases g with rfl | rfl
    · have eq : icoPart k 0 = {p} := by ext j; simp [icoPart,t0]
      simp [eq]
    · have eq : icoPart k 1 = {q} := by ext j; simp [icoPart,t1]
      simp [eq]
  let J : SimpleGraph (Fin n) := {Adj := fun i j => k i ≠ k j, symm := ⟨fun _ _ h => h.symm⟩, loopless := ⟨fun _ h => h rfl⟩}
  let L := icoRepairLoss G c p q
  let Z := icoRepairZ G p q
  let A (i j : Fin n) := if k i ≠ k j ∧ ¬G.Adj i j then x i*x j else 0
  have hx (i) : 0 < x i := by
    by_cases h : i = p
    · rw [h]; linarith
    by_cases h' : i = q
    · rw [h']; linarith
    · have := (hw i h h').1; linarith
  have bal : quadForm J x + quadForm L x = quadForm G x + ∑ i, ∑ j, A i j := by
    unfold quadForm
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    have heJ : J.Adj i j ↔ k i ≠ k j := Iff.rfl
    have heL : L.Adj i j ↔ G.Adj i j ∧ k i = k j := Iff.rfl
    by_cases h : k i = k j <;> by_cases e : G.Adj i j <;> simp [heJ,heL,h,e,A]
  have heq : quadForm G x = icoRad G*normSq x := by
    calc quadForm G x = ∑ i, x i*(∑ j, if G.Adj i j then x j else 0) := by simp [quadForm,Finset.mul_sum,mul_ite]
         _ = _ := by simp only [he,normSq,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hf := icoJoinFree J k (fun _ _ h => h) (fun i hi => (small i hi).le)
  have B := ((icoFiniteRayleigh (Nat.zero_lt_of_lt p.isLt) J).2 x).trans (mul_le_mul_of_nonneg_right (hg.2 J hf) (icoNormSqNonneg x))
  rw [← heq] at B
  obtain ⟨support,degree⟩ := icoRepairLossBound G hg.1 c P p q hpq hc hbig hmiss
  have hroot : G.Adj p q := by
    by_contra hn
    have gain := icoRepairAddedWeight G k p q hpq t0 t1 x hx (fun i hip hiq => (hw i hip hiq).1) hp hq hn
    change 2*(x p*x q+2*(73/50)*(24/25)*Z.card) ≤ ∑ i, ∑ j, A i j at gain
    have loss := icoRepairLossWeight L Z x (fun i => (hx i).le) (fun i j h => (support i j h).2) (fun i hi => (hw i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2.1).2) degree
    have margin : 2*(x p*x q + (16/25)*Z.card) ≤ quadForm J x - quadForm G x := by linarith
    have hpos := mul_pos (hx p) (hx q)
    have hz : (0:ℝ) ≤ Z.card := Nat.cast_nonneg _
    linarith
  have noLoss (i j) : ¬ L.Adj i j := fun h => (support _ _ h).1 hroot
  have zl : quadForm L x = 0 := by simp [quadForm,noLoss]
  have nonneg (i j) : 0 ≤ A i j := by dsimp [A]; split <;> first | exact (mul_pos (hx _) (hx _)).le | rfl
  have noA (i j) : A i j ≤ 0 := by
    have t := Finset.single_le_sum (s := Finset.univ) (fun b _ => nonneg i b) (Finset.mem_univ j)
    have t' := Finset.single_le_sum (s := Finset.univ) (fun a _ => Finset.sum_nonneg (s := Finset.univ) (fun b _ => nonneg a b)) (Finset.mem_univ i)
    linarith
  refine ⟨k,fun i j => ⟨fun e h => noLoss i j ⟨e,h⟩,fun h => ?_⟩,small⟩
  by_contra e
  have t := noA i j
  simp [A,h,e] at t
  exact (mul_pos (hx i) (hx j)).not_ge t
