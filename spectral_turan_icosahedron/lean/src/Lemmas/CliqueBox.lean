import Lemmas.IcoBase
import Lemmas.CliqueBoxCollision
import Lemmas.CliqueBoxJensen
open scoped Classical BigOperators
open SpectralTuranIcosahedron
private noncomputable def icoBoxProb {A : Type*} [Fintype A] (P : A → Prop) : ℝ := 𝔼 x, @ite ℝ (P x) (Classical.propDecidable _) 1 0
private theorem icoBoxProb_count {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] : icoBoxProb P = ((Finset.univ.filter P).card : ℝ)/(Fintype.card A : ℝ) := by
  rw [icoBoxProb, Finset.expect_eq_sum_div_card, Finset.card_univ, ← Finset.sum_boole P]
  congr 1; apply Finset.sum_congr rfl; intro a _; by_cases h : P a <;> simp [h]
private theorem icoBoxProb_grid {V : Type*} [Fintype V] [Nonempty V] (s d : ℕ) (P : (Fin d → V) → Prop) : (icoBoxProb P)^(s^d) ≤ icoBoxProb (fun x : Fin d → Fin s → V => ∀ p : Fin d → Fin s, P (fun i => x i (p i))) := by
  unfold icoBoxProb; convert! icoBoxJensen s d P using 1; congr!
private theorem icoBoxProb_coll {A V : Type*} [Fintype A] [Fintype V] [DecidableEq A] (h : Fintype.card A = 12) : icoBoxProb (fun f : A → V => ¬ Function.Injective f) ≤ 66/(Fintype.card V : ℝ) := by
  unfold icoBoxProb; convert! icoBoxCollision (V := V) h using 1; congr!
private theorem icoBoxProb_map {A T : Type*} [Fintype A] [Fintype T] (e : A ≃ T) (P : T → Prop) (Q : A → Prop) (h : ∀ a, P (e a) → Q a) : icoBoxProb P ≤ icoBoxProb Q := by
  unfold icoBoxProb
  calc
    _ = 𝔼 a : A, @ite ℝ (P (e a)) (Classical.propDecidable _) 1 0 := (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm
    _ ≤ _ := by
      apply Finset.expect_le_expect; intro a _
      by_cases hp : P (e a)
      · simp [hp, h a hp]
      · simp [hp]; positivity
private def icoBoxLab : Fin 12 → Fin 4 × Fin 3 := ![(0,0), (1,0), (2,0), (1,0+1), (2,1), (3,0), (0,1), (3,1), (0,2), (3,2), (1,2), (2,2)]
set_option maxHeartbeats 2000000 in
private theorem icoBoxLab_ok : (∀ a b, icoBoxLab a = icoBoxLab b → a = b) ∧ (∀ a b, icosaAdj a b = true → (icoBoxLab a).1 ≠ (icoBoxLab b).1) := by decide +kernel
private theorem icoBoxNoInj {n : ℕ} (G : SimpleGraph (Fin n)) (hg : icoFree G) (f : Fin 4 × Fin 3 → Fin n) (hf : ∀ (p : Fin 4 → Fin 3) i j, i ≠ j → G.Adj (f (i,p i)) (f (j,p j))) : ¬ Function.Injective f := by
  intro hinj
  apply hg
  refine ⟨fun a => f (icoBoxLab a), hinj.comp icoBoxLab_ok.1, ?_⟩
  intro a b hab
  have hn := icoBoxLab_ok.2 a b hab.2
  let p : Fin 4 → Fin 3 := fun i => if i = (icoBoxLab a).1 then (icoBoxLab a).2 else (icoBoxLab b).2
  simpa [p, hn.symm] using hf p (icoBoxLab a).1 (icoBoxLab b).1 hn
theorem icoBoxBound {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (hg : icoFree G) : let k := (Finset.univ.filter (fun f : Fin 4 → Fin n => ∀ i j, i ≠ j → G.Adj (f i) (f j))).card; ((k : ℝ) / (n : ℝ)^4)^81 ≤ 66/(n : ℝ) := by
  classical
  let inst : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let P (f : Fin 4 → Fin n) := ∀ i j, i ≠ j → G.Adj (f i) (f j)
  let B (x : Fin 4 → Fin 3 → Fin n) := ∀ p : Fin 4 → Fin 3, P (fun i => x i (p i))
  have hbox := icoBoxProb_grid (V := Fin n) 3 4 P
  have hb : icoBoxProb B ≤ icoBoxProb (fun f : Fin 4 × Fin 3 → Fin n => ¬ Function.Injective f) := icoBoxProb_map (Equiv.curry _ _ _) B _ (icoBoxNoInj G hg)
  have hc := icoBoxProb_coll (A := Fin 4 × Fin 3) (V := Fin n) (by decide)
  have htotal := hbox.trans (hb.trans hc)
  simpa only [icoBoxProb_count, P, Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow, show (3:ℕ)^4 = 81 by decide] using htotal
