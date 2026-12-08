import Lemmas.FrozenForms
namespace Spin10InstantonComplex
private abbrev Gen := {p : Fin 10 × Fin 10 // p.1 < p.2}
private noncomputable def col (k : Option Gen) : Form 2 := k.elim kahlerForm (fun p => spin10Form p.1.1 p.1.2)
private def hspin (i j : Fin 10) (r c : Fin 32) : ℤ :=
  let c0 : Fin 16 := ⟨c.val % 16, Nat.mod_lt _ (by decide)⟩
  let r0 : Fin 16 := ⟨r.val % 16, Nat.mod_lt _ (by decide)⟩
  let g := applyGamma j (evenBit5 c0)
  let h := applyGamma i g.1
  let p := mulPhase g.2.1 g.2.2 h.2.1 h.2.2
  if evenIdx16 h.1 = r0 then
    if !p.1 then
      if (r.val < 16) = (c.val < 16) then p.2 else 0
    else
      if !(r.val < 16) && (c.val < 16) then p.2
      else if (r.val < 16) && !(c.val < 16) then -p.2 else 0
  else 0
private theorem hspin_cast (i j : Fin 10) (r c : Fin 32) : (hspin i j r c : ℝ) = spin10Entry i j r c := by unfold hspin spin10Entry; push_cast; rfl
private def hJ (r c : Fin 32) : ℤ :=
  if r.val % 16 = c.val % 16 then
    if !(r.val < 16) && (c.val < 16) then 1
    else if (r.val < 16) && !(c.val < 16) then -1 else 0
  else 0
private theorem hJ_cast (r c : Fin 32) : (hJ r c : ℝ) = kahlerEntry r c := by unfold hJ kahlerEntry; push_cast; rfl
private def ent (k : Option Gen) (r c : Fin 32) : ℤ := k.elim (hJ r c) (fun p => hspin p.1.1 p.1.2 r c)
private structure Row where
  w : ℤ
  r : Fin 32
  c : Fin 32
  lt : r < c
private def t (w : ℤ) (r c : Fin 32) (h : r < c := by decide) : Row := ⟨w,r,c,h⟩
private def tuple (p : Row) : IncTuple 2 := ⟨![p.r,p.c], Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; exact p.lt)⟩
private noncomputable def coord (p : Row) : Form 2 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (tuple p)).toLinearMap
private theorem coord_col (p : Row) (k : Option Gen) : coord p (col k) = (ent k p.r p.c : ℝ) := by
  cases k with
  | none => exact (hJ_cast p.r p.c).symm
  | some ij => exact (hspin_cast ij.1.1 ij.1.2 p.r p.c).symm
private def valZ (k : Option Gen) : List Row → ℤ
  | [] => 0
  | p :: ps => p.w * ent k p.r p.c + valZ k ps
private noncomputable def testL : List Row → Form 2 →ₗ[ℝ] ℝ
  | [] => 0
  | p :: ps => (p.w : ℝ) • coord p + testL ps
private theorem testL_col (l : List Row) (k : Option Gen) : testL l (col k) = (valZ k l : ℝ) := by
  induction l with
  | nil => simp [testL,valZ]
  | cons p l ih => simp [testL,valZ,coord_col,ih]
private theorem cert_li (cert : Option Gen → List Row) (h : ∀ a b, valZ b (cert a) = if a = b then 4 else 0) : LinearIndependent ℝ col := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have hz := congrArg (testL (cert a)) hg
  simp only [map_sum,map_smul,map_zero,testL_col,h] at hz
  simpa [mul_ite,smul_eq_mul] using hz
private def key (k : Option Gen) := k.elim 100 (fun p => 10*p.1.1.val + p.1.2.val)
private def certAux : ℕ → List Row
| 1 => [t (-1) 0 16, t 1 1 17, t 1 2 18, t (-1) 3 19]
| 2 => [t (-2) 0 1, t 2 2 3]
| 3 => [t (-2) 0 17, t 2 2 19]
| 4 => [t (-2) 0 2, t (-2) 1 3]
| 5 => [t (-2) 0 18, t (-2) 1 19]
| 6 => [t (-2) 0 4, t (-2) 1 5]
| 7 => [t (-2) 0 20, t (-2) 1 21]
| 8 => [t (-2) 0 8, t (-2) 1 9]
| 9 => [t (-2) 0 24, t (-2) 1 25]
| 12 => [t (-2) 0 17, t (-2) 2 19]
| 13 => [t 2 0 1, t 2 2 3]
| 14 => [t (-2) 0 18, t 2 1 19]
| 15 => [t 2 0 2, t (-2) 1 3]
| 16 => [t (-2) 0 20, t 2 1 21]
| 17 => [t 2 0 4, t (-2) 1 5]
| 18 => [t (-2) 0 24, t 2 1 25]
| 19 => [t 2 0 8, t (-2) 1 9]
| 23 => [t (-1) 0 16, t 1 1 17, t (-1) 2 18, t 1 3 19]
| 24 => [t (-2) 0 3, t 2 1 2]
| 25 => [t (-2) 0 19, t 2 1 18]
| 26 => [t (-2) 0 5, t 2 1 4]
| 27 => [t (-2) 0 21, t 2 1 20]
| 28 => [t (-2) 0 9, t 2 1 8]
| 29 => [t (-2) 0 25, t 2 1 24]
| 34 => [t (-2) 0 19, t (-2) 1 18]
| 35 => [t 2 0 3, t 2 1 2]
| 36 => [t (-2) 0 21, t (-2) 1 20]
| 37 => [t 2 0 5, t 2 1 4]
| 38 => [t (-2) 0 25, t (-2) 1 24]
| 39 => [t 2 0 9, t 2 1 8]
| 45 => [t (-1) 0 16, t (-1) 1 17, t 1 2 18, t 1 3 19]
| 46 => [t (-2) 0 6, t 2 2 4]
| 47 => [t (-2) 0 22, t 2 2 20]
| 48 => [t (-2) 0 10, t 2 2 8]
| 49 => [t (-2) 0 26, t 2 2 24]
| 56 => [t (-2) 0 22, t (-2) 2 20]
| 57 => [t 2 0 6, t 2 2 4]
| 58 => [t (-2) 0 26, t (-2) 2 24]
| 59 => [t 2 0 10, t 2 2 8]
| 67 => [t (-1) 0 16, t (-1) 1 17, t (-1) 2 18, t 1 3 19, t 2 4 20]
| 68 => [t (-2) 0 12, t 2 4 8]
| 69 => [t (-2) 0 28, t 2 4 24]
| 78 => [t (-2) 0 28, t (-2) 4 24]
| 79 => [t 2 0 12, t 2 4 8]
| 89 => [t (-1) 0 16, t (-1) 1 17, t (-1) 2 18, t 1 3 19, t 2 8 24]
| 100 => [t 1 0 16, t 1 1 17, t 1 2 18, t (-3) 3 19, t (-2) 4 20, t (-2) 8 24]
| _ => []
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem hcert : ∀ a b : Option Gen, valZ b (certAux (key a)) = if a = b then 4 else 0 := by decide +kernel

theorem spin_two_ranks : Module.finrank ℝ spin10Subspace = 45 ∧ Module.finrank ℝ spin10u1Subspace = 46 := by
  have h := cert_li (fun a => certAux (key a)) hcert
  have hs : spin10Subspace = Submodule.span ℝ (Set.range (col ∘ some)) := by
    change Submodule.span ℝ _ = _
    congr 1
    ext x; constructor
    · rintro ⟨i,j,hij,rfl⟩; exact ⟨⟨(i,j),hij⟩,rfl⟩
    · rintro ⟨p,rfl⟩; exact ⟨p.1.1,p.1.2,p.2,rfl⟩
  have hu : spin10u1Subspace = Submodule.span ℝ (Set.range col) := by
    rw [spin10u1Subspace,hs,← Submodule.span_union]
    congr 1
    ext x; constructor
    · rintro (⟨i,rfl⟩ | hx)
      · exact ⟨some i,rfl⟩
      · exact ⟨none,hx.symm⟩
    · rintro ⟨(_|i),rfl⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨i,rfl⟩
  rw [hs,hu,finrank_span_eq_card (h.comp some (Option.some_injective _)),finrank_span_eq_card h]
  decide
end Spin10InstantonComplex
