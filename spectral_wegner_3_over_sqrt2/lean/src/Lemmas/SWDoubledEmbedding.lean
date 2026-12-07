import Lemmas.SWBase

-- Compress one edge of the doubled circle. Teeth point away from this edge.
-- Cycle vertices use even slots and positive depths use odd slots.
private def pos (L i t : ℕ) := if t = 0 then 2*i else if 2*i < L then 2*i + 2*t - 1 else 2*i + 1 - 2*t

private theorem pos_bounds {L i t : ℕ} (hi : i<L) (ht : 2*t<L) : pos L i t < 2*L-1 ∧ 2*i ≤ pos L i t + 2*t ∧ pos L i t ≤ 2*i + 2*t ∧ (pos L i t % 2 = 0 ↔ t = 0) := by
  unfold pos
  split_ifs <;> omega

private theorem pos_same {L i t u : ℕ} (ht : 2*t<L) (hu : 2*u<L) :
    (pos L i t = pos L i u → t = u) ∧
    swCirc (2*L-1) (pos L i t) (pos L i u) ≤ 2 * Nat.dist t u := by
  unfold pos swCirc Nat.dist
  split_ifs <;> omega

private theorem pos_diff {L i j t u : ℕ} (hi : i<L) (hj : j<L) (ht : 2*t<L) (hu : 2*u<L) :
    swCirc (2*L-1) (pos L i t) (pos L j u) ≤ 2 * (t + u + swCirc L i j) := by
  obtain ⟨_,A,B,_⟩ := pos_bounds hi ht
  obtain ⟨_,C,D,_⟩ := pos_bounds hj hu
  unfold swCirc
  omega

private theorem pos_inj_diff {L i j t u : ℕ} (hi : i<L) (hj : j<L) (ht : 2*t<L) (hu : 2*u<L) (hij : i ≠ j) (gap : 0<t → 0<u → t+u < swCirc L i j) : pos L i t ≠ pos L j u := by
  intro he
  obtain ⟨_,A,B,P⟩ := pos_bounds hi ht
  obtain ⟨_,C,D,Q⟩ := pos_bounds hj hu
  rw [← he] at Q
  by_cases z : t = 0
  · have z' : u = 0 := Q.mp (P.mpr z)
    simp [pos,z,z'] at he
    exact hij he
  · have z' : u ≠ 0 := fun h => z (P.mp (Q.mpr h))
    have W := gap (by omega) (by omega)
    unfold swCirc at W
    omega

theorem swDoubledEmbedding {n L : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (hp : swPacked L h) :
    ∃ f : Fin n → Fin (2*L-1), Function.Injective f ∧ ∀ u v, swCirc (2*L-1) (f u).val (f v).val ≤ 2 * G.dist u v := by
  let s (v : Fin n) := (M.coord v).1
  let t (v : Fin n) := (M.coord v).2.val
  have H (v : Fin n) : t v ≤ h (s v) := by have := (M.coord v).2.isLt; dsimp [t,s]; omega
  have T (v : Fin n) : 2*t v < L := by have := hp.1 (s v); have := H v; omega
  let f (v : Fin n) : Fin (2*L-1) := ⟨pos L (s v).val (t v), (pos_bounds (s v).isLt (T v)).1⟩
  refine ⟨f, ?_, ?_⟩
  · intro u v e
    have E := congrArg Fin.val e
    change pos L (s u).val (t u) = pos L (s v).val (t v) at E
    by_cases q : s u = s v
    · rw [←q] at E
      have td := (pos_same (i:=(s u).val) (T u) (T v)).1 E
      exact M.coord.injective (Sigma.ext q ((Fin.heq_ext_iff (by change h (s u)+1 = h (s v)+1; rw [q])).mpr td))
    · apply False.elim
      apply pos_inj_diff (s u).isLt (s v).isLt (T u) (T v) (fun eq => q (Fin.ext eq)) _ E
      intro tu tv
      have hu := H u
      have hv := H v
      have sep := hp.2 _ _ q (by omega) (by omega)
      omega
  · intro u v
    rw [M.dist]
    change swCirc _ (pos L (s u).val (t u)) (pos L (s v).val (t v)) ≤ 2*(if s u = s v then Nat.dist (t u) (t v) else t u + t v + swCirc L (s u).val (s v).val)
    by_cases q : s u = s v
    · rw [ite_eq_left q, q]
      exact (pos_same (T u) (T v)).2
    · rw [ite_eq_right q]
      exact pos_diff (s u).isLt (s v).isLt (T u) (T v)
