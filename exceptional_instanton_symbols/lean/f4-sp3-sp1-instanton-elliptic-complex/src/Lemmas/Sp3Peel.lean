import Lemmas.Sp3PeelCert
namespace F4Sp3Sp1InstantonComplex
private def ds (i : Fin 14) : Fin 21 → ℕ := match i.val with
| 0 => ![92718,91668,288276,285486,92178,288786,281646,92448,289056,87096,283704,290844,94236,90166,286774,290344,93736,89680,286288,289858,93250]
| 1 => ![88863,87813,284421,289311,88323,284931,277791,89133,285741,83241,279849,286989,90381,90166,286774,290344,93736,89680,286288,289858,93250]
| 2 => ![85008,83973,280581,277776,85548,282156,289296,84738,281346,87096,283704,290844,94236,82713,279321,282891,86283,89680,286288,289858,93250]
| 3 => ![81153,80133,276741,281601,81693,278301,285441,81423,278031,83241,279849,286989,90381,82713,279321,282891,86283,89680,286288,289858,93250]
| 4 => ![270096,84018,280626,77328,76803,273411,289296,77058,273666,87096,283704,290844,94236,90166,286774,290344,93736,75031,271639,275209,78601]
| 5 => ![273921,80163,276771,73473,72963,269571,285441,73743,270351,83241,279849,286989,90381,90166,286774,290344,93736,75031,271639,275209,78601]
| 6 => ![273921,80148,276756,281601,72978,269586,69633,69378,265986,87096,283704,290844,94236,82713,279321,282891,86283,75031,271639,275209,78601]
| 7 => ![81153,80133,276741,73473,72963,269571,69633,69378,265986,83241,279849,286989,90381,82713,279321,282891,86283,75031,271639,275209,78601]
| _ => ![273921,80133,276741,73473,72963,269571,69633,69378,265986,83241,279849,286989,90381,82713,279321,282891,86283,75031,271639,275209,78601]
private def coord (n : ℕ) : Fin 14 × Fin 14 := (Fin.ofNat 14 (n/14), Fin.ofNat 14 n)
private def pa (n : ℕ) := coord ((n % 256)-1)
private def pb (n : ℕ) := coord ((n/256 % 256)-1)
private def ma (n : ℕ) : ℤ := (1+n/65536%2 : ℕ)
private def mb (n : ℕ) : ℤ := match n/131072 with | 0 => -2 | 1 => -1 | 2 => 1 | _ => 2
private abbrev E (b : Bool) (g : Fin 21) (p : Fin 14 × Fin 14) := spTab g (if b then p.2 else p.1) (if b then p.1 else p.2)
private abbrev dot (b : Bool) (n : ℕ) (g : Fin 21) := ma n * E b g (pa n) + mb n * E b g (pb n)
private abbrev clean (b : Bool) (i : Fin 14) (p : Fin 14 × Fin 14) := (8 ≤ i.val ∧ p.1.val < 8) ∨ ∀ g : Fin 21, E b g (i,p.2) = 0
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem checked : ∀ (b : Bool) (i : Fin 14) (g : Fin 21), let n := ds i g; clean b i (pa n) ∧ clean b i (pb n) ∧ dot b n g ≠ 0 ∧ ∀ l, dot b n l = if l = g then dot b n g else 0 := by decide +kernel

theorem sp3_peel (b : Bool) (c : Fin 14 → Fin 21 → ℂ) (h : ∀ i j k, (∑ g, c i g * (spEnt b g j k : ℂ)) = ∑ g, c j g * (spEnt b g i k : ℂ)) : ∀ i g, c i g = 0 := by
  simp only [sp3_pair_table] at h
  have step (i : Fin 14) (g : Fin 21) (prev : 8 ≤ i.val → ∀ j : Fin 14, j.val < 8 → ∀ l, c j l = 0) : c i g = 0 := by
    let n := ds i g
    obtain ⟨ha,hb,hn,he⟩ := checked b i g
    have van (p : Fin 14 × Fin 14) (hp : clean b i p) : ∑ l, c i l * (E b l p : ℂ) = 0 := by
      rw [h i p.1 p.2]
      rcases hp with ⟨hi,hj⟩ | hz
      · simp [prev hi p.1 hj]
      · exact Finset.sum_eq_zero (fun l _ => show c p.1 l * (E b l (i,p.2) : ℂ) = 0 by rw [hz,Int.cast_zero,mul_zero])
    have e : (∑ l, c i l * (dot b n l : ℂ)) = 0 := by
      calc _ = (ma n : ℂ) * (∑ l, c i l * (E b l (pa n) : ℂ)) + (mb n : ℂ) * (∑ l, c i l * (E b l (pb n) : ℂ)) := by
              simp only [dot, Int.cast_add,Int.cast_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro l _; ring
           _ = 0 := by rw [van _ ha, van _ hb]; ring
    have e' := Finset.sum_eq_single (s := Finset.univ) (f := fun l => c i l * (dot b n l : ℂ)) g (fun l _ hlg => by change c i l * (dot b (ds i g) l : ℂ) = 0; rw [he l,if_neg hlg,Int.cast_zero,mul_zero]) (by simp)
    rw [e'] at e
    exact (mul_eq_zero.mp e).resolve_right (by exact_mod_cast hn)
  have first (j : Fin 14) (hj : j.val < 8) (l : Fin 21) : c j l = 0 := step j l (by omega)
  exact fun i g => step i g (fun _ => first)
end F4Sp3Sp1InstantonComplex
