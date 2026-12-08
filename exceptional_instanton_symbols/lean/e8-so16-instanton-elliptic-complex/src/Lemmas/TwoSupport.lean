import Lemmas.SplitModel
namespace E8So16InstantonComplex
private def qTarget (c₁ : Bool) (k₁ : ℕ) (c₂ : Bool) (k₂ s : ℕ) : Option ℕ := do
  let (m,_) ← actFerm c₂ k₂ s
  let (r,_) ← actFerm c₁ k₁ m
  pure r
private def target (g : Fin 120) (s : ℕ) : Option ℕ :=
  if g.val < 8 then some s else
  let idx := g.val-8
  let (a,b) := pairs28.getD (idx / 4) (0,1)
  match idx % 4 with
  | 0 => qTarget true a false b s
  | 1 => qTarget true b false a s
  | 2 => qTarget true a true b s
  | _ => qTarget false a false b s
private theorem target_quad {c₁ c₂ k₁ k₂ t s} (h : quadElem c₁ k₁ c₂ k₂ t s ≠ 0) : qTarget c₁ k₁ c₂ k₂ s = some t := by
  unfold quadElem at h; unfold qTarget
  cases h₁ : actFerm c₂ k₂ s with
  | none => simp [h₁] at h
  | some p => obtain ⟨m,e⟩ := p; cases h₂ : actFerm c₁ k₁ m with
              | none => simp [h₁,h₂] at h
              | some q => obtain ⟨r,z⟩ := q; by_cases he : r=t <;> simp_all
private theorem target_of_ne {g t s} (h : splitOp g t s ≠ 0) : target g s = some t := by
  unfold splitOp at h; unfold target
  by_cases hg : g.val < 8
  · by_cases he : t=s <;> simp_all
  · simp only [hg, ite_false] at h ⊢
    split at h <;> rename_i hh <;> simp only [hh] <;> exact target_quad h
private def wt (g : Fin 120) (i : Fin 8) : Fin 3 :=
  if g.val < 8 then 1 else
  let idx := g.val - 8
  let (a,b) := pairs28.getD (idx/4) (0,1)
  if i.val = a then (if idx%4 = 1 ∨ idx%4 = 3 then 2 else 0)
  else if i.val = b then (if idx%4 = 0 ∨ idx%4 = 3 then 2 else 0) else 1
private theorem mask_bounded : ∀ a : Fin 128, splitMask a < 256 := by decide +kernel
private def hits (g : Fin 120) (s : Fin 256) : Prop := match target g s.val with
  | none => True
  | some r => ∀ i : Fin 8, (((r ^^^ 255) >>> i.val) % 2 + (s.val >>> i.val) % 2) = (wt g i).val
private instance (g : Fin 120) (s : Fin 256) : Decidable (hits g s) := by unfold hits; split <;> infer_instance
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
private theorem hits_all : ∀ g : Fin 120, ∀ s : Fin 256, hits g s := by decide +kernel

theorem quadratic_homogeneous : ∃ f : Fin 120 → Weight 2, ∀ g t, splitForm g t ≠ 0 → ∀ i, mass t i = (f g i).val := by
  refine ⟨wt, ?_⟩
  intro g t hg
  have hn : splitOp g (splitMask (t.1 0) ^^^ 255) (splitMask (t.1 1)) ≠ 0 := by
    intro h; exact hg (by simp [splitForm,h])
  have h := hits_all g ⟨_, mask_bounded (t.1 1)⟩
  simpa only [hits, target_of_ne hn, Nat.xor_xor_cancel_right, mass, Fin.sum_univ_two] using h
end E8So16InstantonComplex
