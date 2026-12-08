import Lemmas.TrCertDefs
namespace E7Spin12Sp1InstantonComplex
noncomputable section
abbrev trP (g : Fin 69) := cpull splitE 2 (scalarCast (trForm g))
abbrev trSc (g : Fin 69) : ℂ := ((trPhase g).1 : ℂ) + ((trPhase g).2 : ℂ)*Complex.I
private theorem nz (g : Fin 69) : trSc g ≠ 0 := by
  have h : ∀ g, (trPhase g).1 ≠ 0 ∨ (trPhase g).2 ≠ 0 := by decide
  intro e; have hr := congrArg Complex.re e; have hi := congrArg Complex.im e
  simp [trSc,Complex.mul_re,Complex.mul_im] at hr hi
  exact (h g).elim (fun n => n hr) (fun n => n hi)
theorem trPull_mix (hc : ∀ g i j, trCheck g i j = true) (g : Fin 69) : trP (trOld g) = trSc g • trMix splitForm g := by
  funext t; unfold trP; rw [trPull_of_check hc g t]; change _ = _ * (trMix splitForm g t); congr 1
  unfold trMix; split_ifs <;> first | rfl | (generalize trSlot g = s; fin_cases s <;> simp [trHad,splitForm]) | simp [splitForm]
private theorem tr_roots (b : Fin 15) (s : Fin 4) : trBlock (trRoot b s) = b ∧ trSlot (trRoot b s) = s ∧ ¬((trRoot b s).val < 6 ∨ trRoot b s = 66) ∧ (trRoot b s).val < 66 := by
  revert b s; decide
private theorem tr_rc (g : Fin 69) (h : 6 ≤ g.val) (h' : g.val < 66) : trRoot (trBlock g) (trSlot g) = g := by apply Fin.ext; simp [trRoot,trBlock,trSlot]; omega
private theorem root_mix (b : Fin 15) (s : Fin 4) : trMix splitForm (trRoot b s) = trHad s (splitForm (trRoot b 0)) (splitForm (trRoot b 1)) (splitForm (trRoot b 2)) (splitForm (trRoot b 3)) := by
  obtain ⟨hb,hs,hh,ht⟩ := tr_roots b s; simp [trMix,hh,ht,hb,hs]
private theorem had_mem (T : Submodule ℂ (CF 2)) (v : Fin 4 → CF 2) (h : ∀ i, v i ∈ T) (s : Fin 4) : trHad s (v 0) (v 1) (v 2) (v 3) ∈ T := by
  fin_cases s <;> dsimp [trHad] <;> repeat first | apply T.add_mem | apply T.sub_mem | exact h _
private theorem inv_mem (T : Submodule ℂ (CF 2)) (v : Fin 4 → CF 2) (h : ∀ i, trHad i (v 0) (v 1) (v 2) (v 3) ∈ T) (s : Fin 4) : v s ∈ T := by
  let w := fun i => trHad i (v 0) (v 1) (v 2) (v 3)
  have he (i : Fin 4) : (1/4:ℂ) • trHad i (w 0) (w 1) (w 2) (w 3) = v i := by fin_cases i <;> dsimp [w,trHad] <;> module
  rw [←he s]; exact T.smul_mem _ (had_mem T w h s)
private theorem mem_mix_iff (T : Submodule ℂ (CF 2)) (n : ℕ) (hn : n=66 ∨ n=69) : (∀ g : Fin 69, g.val < n → trMix splitForm g ∈ T) ↔ ∀ g : Fin 69, g.val < n → splitForm g ∈ T := by
  constructor <;> intro H g hg
  · by_cases h : g.val < 6 ∨ g = 66
    · simpa [trMix,h] using H g hg
    by_cases hr : g.val < 66
    · let b := trBlock g
      have hm (s : Fin 4) := H (trRoot b s) (show (trRoot b s).val < n by have t := (tr_roots b s).2.2.2; omega)
      simp_rw [root_mix] at hm
      have hh := inv_mem T (fun s => splitForm (trRoot b s)) hm (trSlot g)
      rwa [tr_rc g (by omega) hr] at hh
    · have h66 : g ≠ 66 := fun h' => h (Or.inr h')
      have hn' : n=69 := by omega
      have a : splitForm 67 - splitForm 68 ∈ T := H 67 (by omega)
      have b : splitForm 67 + splitForm 68 ∈ T := H 68 (by omega)
      have hx : g=67 ∨ g=68 := by omega
      rcases hx with rfl|rfl
      · have he (u v : CF 2) : (1/2:ℂ) • ((u-v)+(u+v)) = u := by module
        simpa only [he] using T.smul_mem (1/2:ℂ) (T.add_mem a b)
      · have he (u v : CF 2) : (1/2:ℂ) • ((u+v)-(u-v)) = v := by module
        simpa only [he] using T.smul_mem (1/2:ℂ) (T.sub_mem b a)
  · by_cases h : g.val < 6 ∨ g = 66
    · simpa [trMix,h] using H g hg
    by_cases hr : g.val < 66
    · rw [←tr_rc g (by omega) hr,root_mix]; exact had_mem T (fun s => splitForm (trRoot (trBlock g) s)) (fun s => H _ (by have t := (tr_roots (trBlock g) s).2.2.2; omega)) _
    · have h66 : g ≠ 66 := fun h' => h (Or.inr h')
      have hn' : n=69 := by omega
      have a := H 67 (by omega); have b := H 68 (by omega)
      have hx : g=67 ∨ g=68 := by omega
      rcases hx with rfl|rfl
      · exact T.sub_mem a b
      · exact T.add_mem a b
set_option maxRecDepth 10000 in
private theorem old_eq (n : ℕ) (hn : n=66 ∨ n=69) (T : Submodule ℂ (CF 2)) : (∀ g : Fin 69, g.val < n → trP g ∈ T) ↔ ∀ g : Fin 69, g.val < n → trP (trOld g) ∈ T := by
  have p : ∀ g : Fin 69, (trOld g).val < 66 ↔ g.val < 66 := by decide
  have s : ∀ h : Fin 69, ∃ g, trOld g = h := by decide +kernel
  have hp (g : Fin 69) : (trOld g).val < n ↔ g.val < n := by rcases hn with rfl|rfl; exact p g; exact iff_of_true (trOld g).isLt g.isLt
  constructor
  · intro H g hg; exact H _ ((hp g).mpr hg)
  · intro H g hg; obtain ⟨j,rfl⟩ := s g; exact H j ((hp j).mp hg)
theorem trMem_iff (hc : ∀ g i j, trCheck g i j = true) (T : Submodule ℂ (CF 2)) (n : ℕ) (hn : n=66 ∨ n=69) : (∀ g : Fin 69, g.val < n → trP g ∈ T) ↔ ∀ g : Fin 69, g.val < n → splitForm g ∈ T := by
  rw [old_eq n hn T,←mem_mix_iff T n hn]; simp only [trPull_mix hc,Submodule.smul_mem_iff _ (nz _)]
end
end E7Spin12Sp1InstantonComplex
