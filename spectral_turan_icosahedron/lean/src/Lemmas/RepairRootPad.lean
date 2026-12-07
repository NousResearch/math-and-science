import Lemmas.ExtendPartial
open SpectralTuranIcosahedron
namespace IcoRepairPad
private def root (b : Bool) : Fin 12 := if b then 1 else 6
private def part (b : Bool) : Fin 12 → Fin 3 := if b then ![0,0,0,1,2,0,2,1,2,0,1,0] else ![0,1,0,2,1,0,0,2,1,0,2,0]
private def seed (b : Bool) : Finset (Fin 12) := {0,root b,9,11}
private def pair (i j k l : Fin 12) := (i = k ∧ j = l) ∨ (i = l ∧ j = k)
set_option synthInstance.maxSize 4000 in
private theorem cert : ∀ b : Bool, ∀ i j : Fin 12, icosaAdj i j = true → (i ∈ seed b → j ∈ seed b → pair i j 9 11 ∨ (if b then pair i j 0 (root b) else pair i j (root b) 11)) ∧ (i ∉ seed b → j ≠ 0 → j ≠ root b → part b i ≠ part b j) := by intro b; cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,pair] <;> decide
end IcoRepairPad
open IcoRepairPad
open scoped Classical

theorem icoRepairRootPad {n d : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (P : Fin 3 → Finset (Fin n)) (p q u v : Fin n) (hpq : p ≠ q) (hup : u ≠ p) (huq : u ≠ q) (hvp : v ≠ p) (hvq : v ≠ q) (hcol : c u = c v) (huv : G.Adj u v) (hcase : G.Adj p q ∨ G.Adj q v) (hc : ∀ a w, w ∈ P a → c w = a) (hbig : ∀ a, 12*(d+1) < (P a).card) (hmiss : ∀ a z, (z = p ∨ z = q ∨ c z ≠ a) → ((P a).filter (fun w => ¬G.Adj z w)).card ≤ d) : ContainsIcosahedron G := by
  obtain ⟨b,hb⟩ : ∃ b : Bool, (if b then G.Adj p q else G.Adj q v) := by
    rcases hcase with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  let r := root b
  have hr0 : r ≠ 0 := by cases b <;> decide
  have hr9 : r ≠ 9 := by cases b <;> decide
  have hr11 : r ≠ 11 := by cases b <;> decide
  let f (i : Fin 12) : Fin n := if i = 0 then p else if i = r then q else if i = 9 then u else v
  have fp : f 0 = p := by simp [f]
  have fq : f r = q := by simp [f,hr0]
  have fu : f 9 = u := by simp [f,Ne.symm hr9]
  have fv : f 11 = v := by simp [f,Ne.symm hr11]
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 (c u)
  have hσ : σ 0 = c u := Equiv.swap_apply_left ..
  let a (i : Fin 12) := σ (part b i)
  have a9 : a 9 = c u := by cases b <;> exact hσ
  have a11 : a 11 = c v := by cases b <;> exact hσ.trans hcol
  let ok (i : Fin 12) (z : Fin n) : Prop := if i = 0 then z = p else if i = r then z = q else c z = a i
  have hs {i : Fin 12} (hi : i ∈ seed b) : i = 0 ∨ i = r ∨ i = 9 ∨ i = 11 := by simpa [seed,r] using hi
  have ho {i : Fin 12} (hi : i ∉ seed b) : i ≠ 0 ∧ i ≠ r := ⟨fun h => hi (h ▸ Finset.mem_insert_self ..),fun h => hi (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))⟩
  have hseed : ∀ i ∈ seed b, ok i (f i) := by
    intro i hi; rcases hs hi with rfl | rfl | rfl | rfl <;> simp [ok,fp,fq,fu,fv,hr0,Ne.symm hr9,Ne.symm hr11,a9,a11]
  have hinj : Set.InjOn f (seed b) := by
    intro i hi j hj he
    rcases hs hi with rfl | rfl | rfl | rfl <;> rcases hs hj with rfl | rfl | rfl | rfl <;> simp_all only [fp,fq,fu,fv,huv.ne,ne_comm,not_false_eq_true] <;> grind
  have hedge (i) (hi : i ∈ seed b) (j) (hj : j ∈ seed b) (h : icosahedronGraph.Adj i j) : G.Adj (f i) (f j) := by
    rcases (cert b i j h.2).1 hi hj with h | h
    · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [fu,fv] <;> first | exact huv | exact huv.symm
    · cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h hb
      all_goals rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> first | rw [fp,fq]; exact hb | rw [fq,fp]; exact hb.symm | rw [fq,fv]; exact hb | rw [fv,fq]; exact hb.symm
  obtain ⟨F,_,_,hG⟩ := icoExtendPartial G (seed b) f ok (fun i => P (a i)) hseed hinj hedge (fun i hi w hw => by simpa [ok,(ho hi).1,(ho hi).2] using hc (a i) w hw) (fun i _ => hbig (a i)) (by
    intro i hi j hji z hz
    apply hmiss
    by_cases hj : j = 0
    · exact Or.inl (by simpa [ok,hj] using hz)
    by_cases hjr : j = r
    · exact Or.inr (Or.inl (by simpa [ok,hj,hjr,hr0] using hz))
    · have hcz : c z = a j := by simpa [ok,hj,hjr] using hz
      exact Or.inr (Or.inr (hcz ▸ fun he => (cert b i j hji.symm.2).2 hi hj hjr (σ.injective he.symm))))
  exact ⟨F,F.injective,hG⟩
