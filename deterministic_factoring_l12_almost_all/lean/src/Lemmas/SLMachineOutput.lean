import Lemmas.SLCompiler
import Lemmas.SLSearchPriceExact
namespace V7.SL.Machine
open Block
private theorem inputImage (d N : ℕ) (j : Fin (lanes 96 d)) : image (Ctrl.Price.input N) d j = if j=slot (0:Fin 96) d then N.bits else [] := by
  induction d with
  | zero =>
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · change store 12 _ _ = if t.castAdd 12=Fin.castAdd 12 (0:Fin 96) then _ else _;rw [store_left];simp only [(Fin.castAdd_injective 96 12).eq_iff];by_cases h:t=0 <;> simp [Ctrl.Price.input,h]
    · have h : Fin.natAdd 96 t ≠ Fin.castAdd 12 (0:Fin 96) := by intro e;have := congrArg Fin.val e;change 96+t.val=0 at this;omega
      change store 12 _ _ = if Fin.natAdd 96 t=Fin.castAdd 12 (0:Fin 96) then _ else _;rw [store_right,ite_eq_right h]
  | succ d ih =>
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · have h : Fin.castAdd (lanes 96 d) t ≠ Fin.natAdd 4 (slot (0:Fin 96) d) := by intro e;have := congrArg Fin.val e;change t.val=4+_ at this;omega
      change Count.frame 0 _ _ = if Fin.castAdd _ t=Fin.natAdd 4 (slot (0:Fin 96) d) then _ else _;rw [ite_eq_right h,Count.frame,Fin.append_left];fin_cases t <;> rfl
    · change Count.frame 0 _ _ = if Fin.natAdd 4 t=Fin.natAdd 4 (slot (0:Fin 96) d) then _ else _;rw [Count.frame,Fin.append_right,ih];simp

theorem outputs (p : Stmt 96) : ∃ P : StackProg, ∀ N : ℕ, ∃ s ≤ price p (Ctrl.Price.input N), stackOutputs P N s (p.eval (Ctrl.Price.input N) 0) := by
  let d := depth p
  let j := slot (0:Fin 96) d
  have hk : 0<lanes 96 d := Nat.zero_lt_of_lt j.isLt
  let z : Fin (lanes 96 d) := ⟨0,hk⟩
  let σ := Equiv.swap j z
  obtain ⟨c,hc⟩ := build p d le_rfl
  refine ⟨program hk (c.rename σ),fun N => ?_⟩
  obtain ⟨s,hs,E⟩ := hc (Ctrl.Price.input N)
  let perm := fun (m:Mem (lanes 96 d)) i => m (σ i)
  have get : ∀ (m:Mem (lanes 96 d)) i, perm m (σ i) = m i := fun m i => congrArg m (Equiv.swap_apply_self ..)
  have upd : ∀ (m : Mem (lanes 96 d)) i w, wr (perm m) (σ i) w = perm (wr m i w) := by
    intro m i w;funext t;by_cases e : t=σ i
    · subst t;simp only [wr,Function.update_self,perm];rw [show σ (σ i)=i from Equiv.swap_apply_self ..,Function.update_self]
    · have ne : σ t≠i := by intro a;apply e;simpa only [σ,Equiv.swap_apply_self] using congrArg σ a
      simp only [perm,wr,Function.update_of_ne e,Function.update_of_ne ne]
  have F := E.rename σ perm get upd
  have I : perm (image (Ctrl.Price.input N) d) = fun i => if i.val=0 then N.bits else [] := by
    funext t;rw [show perm (image _ _) t = _ from inputImage d N (σ t)]
    have iff : σ t = j ↔ t.val=0 := by
      constructor
      · intro h;have hz : t=z := by apply σ.injective;rw [h];exact (Equiv.swap_apply_right ..).symm
        exact congrArg Fin.val hz
      · intro h;have hz : t=z := Fin.ext h;rw [hz];exact Equiv.swap_apply_right ..
    simp only [←iff];rfl
  rw [I] at F
  refine ⟨s,hs,compiledOutputs hk _ _ _ _ _ F ?_⟩
  change image _ d (σ z) = _;rw [show σ z=j from Equiv.swap_apply_right ..];exact image_get ..
theorem exactOutputs (D : ℕ) : ∃ P : StackProg, ∀ N : ℕ, 1<N → ∃ s ≤ price (Ctrl.Shared.exactProgram D) (Ctrl.Price.input N), stackOutputs P N s (search D N) := by
  obtain ⟨P,hP⟩ := outputs (Ctrl.Shared.exactProgram D)
  refine ⟨P,fun N hn => ?_⟩
  have e := Ctrl.Shared.exactProgramCorrect D (Ctrl.Price.input N) (by simpa [Ctrl.Price.input] using hn)
  change (Ctrl.Shared.exactProgram D).eval (Ctrl.Price.input N) 0 = search D N at e
  simpa only [e] using hP N
end V7.SL.Machine
