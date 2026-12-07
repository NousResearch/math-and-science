import Lemmas.SWRayleigh
open SpectralWegner3Sqrt2 SimpleGraph
open scoped Classical
theorem swCoreExclude {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) (f : H →g G) (inj : Function.Injective f) (hc : H.Connected) (hm : ∀ i, 2 ≤ H.degree i) (o : Fin m) (ho : 3 ≤ H.degree o) : ¬ SpectralRadiusLe G (3/Real.sqrt 2) := by
  classical
  let q : ℝ := 1/Real.sqrt 2
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have qpos : 0 < q := by dsimp [q]; positivity
  have qlt : q < 1 := by dsimp [q]; apply (div_lt_one (by positivity)).mpr; nlinarith [Real.sqrt_nonneg 2]
  have qsq : q*q=1/2 := by dsimp [q]; field_simp; nlinarith
  let d (i : Fin m) := H.dist i o
  let x (i : Fin m) := q^(d i)
  let N (i : Fin m) := Finset.univ.filter (H.Adj i)
  have cardN (i : Fin m) : (N i).card = H.degree i := by rw [← H.card_neighborFinset_eq_degree]; congr 1; ext; simp [N]
  have xp (i : Fin m) : 0 < x i := pow_pos qpos _
  have step {i j : Fin m} (he : H.Adj i j) : d j ≤ d i + 1 := by
    have H' := he.symm.reachable.dist_triangle_left o
    have e : H.dist j i ≤ 1 := H.dist_le (.cons he.symm .nil)
    dsimp [d]; omega
  have pred (i : Fin m) (hi : i ≠ o) : ∃ j ∈ N i, d i = d j + 1 := by
    obtain ⟨w,hw⟩ := (hc.preconnected i o).exists_walk_length_eq_dist
    have hlen : 0 < w.length := by have h := (hc.preconnected i o).dist_eq_zero_iff; omega
    let j := w.getVert 1
    have adj : H.Adj i j := by simpa [j] using w.adj_getVert_succ (i:=0) hlen
    have e := H.dist_le (w.drop 1)
    rw [Walk.drop_length] at e
    have t := step adj.symm
    exact ⟨j,by simp [N, adj],by change H.dist i o = H.dist (w.getVert 1) o + 1; dsimp [d,j] at t; omega⟩
  have lower {i j : Fin m} (he : j ∈ N i) : q*x i ≤ x j := by
    have h : H.Adj i j := (Finset.mem_filter.mp he).2
    simpa [x,pow_succ,mul_comm] using pow_le_pow_of_le_one qpos.le qlt.le (step h)
  have rowPair {i a b : Fin m} (ha : a ∈ N i) (hb : b ∈ N i) (hne : a ≠ b) : x a + x b ≤ ∑ j ∈ N i, x j := by
    rw [← Finset.sum_pair (f:=x) hne]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => (xp j).le)
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl|rfl <;> assumption
  have pair (i : Fin m) (hi : i ≠ o) : ∃ a b, a ∈ N i ∧ b ∈ N i ∧ a ≠ b ∧ x i = x a*q := by
    obtain ⟨a,ha,da⟩ := pred i hi
    obtain ⟨b,hb,hne⟩ := Finset.exists_mem_ne (s:=N i) (by rw [cardN]; exact hm i) a
    exact ⟨a,b,ha,hb,hne.symm, by change q^(d i) = q^(d a)*q; rw [da,pow_succ]⟩
  have base {i a : Fin m} (he : x i = x a*q) : 3*q*x i = x a + q*x i := by rw [he]; nlinarith only [congrArg (fun z : ℝ => z*x a) qsq]
  have hi (i : Fin m) : 3*q*x i ≤ ∑ j ∈ N i, x j := by
    by_cases h : i=o
    · subst i
      have lo := Finset.sum_le_sum (fun j hj => lower (i:=o) (j:=j) hj)
      simp only [Finset.sum_const, nsmul_eq_mul] at lo
      have hc : (3:ℝ) ≤ (N o).card := by exact_mod_cast (show 3 ≤ (N o).card by rw [cardN]; exact ho)
      nlinarith [mul_le_mul_of_nonneg_right hc (mul_pos qpos (xp o)).le]
    · obtain ⟨a,b,ha,hb,ne,he⟩ := pair i h
      rw [base he]; linarith only [lower hb, rowPair ha hb ne]
  obtain ⟨z,_,hz⟩ := Finset.univ.exists_max_image d ⟨o,Finset.mem_univ _⟩
  have posz : z ≠ o := by
    intro eq
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (N o).card by rw [cardN]; omega)
    have hb' : H.Adj o b := (Finset.mem_filter.mp hb).2
    have e := hz b (Finset.mem_univ _)
    rw [eq] at e
    have ds : d o = 0 := H.dist_self
    have he := (hc.preconnected b o).dist_eq_zero_iff
    change H.dist b o ≤ d o at e
    exact hb'.ne.symm (he.mp (by omega))
  obtain ⟨a,b,ha,hb,ne,he⟩ := pair z posz
  have better : x z ≤ x b := pow_le_pow_of_le_one qpos.le qlt.le (hz _ (Finset.mem_univ b))
  have strict : 3*q*x z < ∑ j ∈ N z, x j := by rw [base he]; apply lt_of_lt_of_le _ (rowPair ha hb ne); nlinarith [mul_lt_mul_of_pos_right qlt (xp z)]
  let X : Fin n → ℝ := Function.extend f x (fun _ => 0)
  have hf i : X (f i) = x i := inj.extend_apply _ _ _
  have Xpos (j : Fin n) : 0 ≤ X j := by
    by_cases h : ∃ a, f a=j
    · obtain ⟨a,rfl⟩ := h; rw [hf]; exact (xp a).le
    · change 0 ≤ Function.extend f x _ j; rw [Function.extend_apply' _ _ _ h]
  have row (i : Fin m) : (∑ j ∈ N i, x j) ≤ ∑ v : Fin n, if G.Adj (f i) v then X v else 0 := by
    let g (v : Fin n) := if G.Adj (f i) v then X v else 0
    calc
      _ = ∑ j ∈ N i, g (f j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have e : G.Adj (f i) (f j) := f.map_rel' ((Finset.mem_filter.mp hj).2)
        simp [g,e,hf]
      _ = ∑ v ∈ (N i).image f, g v := (Finset.sum_image (f:=g) (fun _ _ _ _ h => inj h)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => by dsimp [g]; split <;> simp [Xpos])
  have cap : 3/Real.sqrt 2 = 3*q := by dsimp [q]; ring
  rw [cap]
  apply swRayleighStrict G _ X Xpos
  · intro j
    by_cases h : ∃ a, f a=j
    · obtain ⟨a,rfl⟩ := h; rw [hf]; exact (hi a).trans (row a)
    · change _ * Function.extend f x _ j ≤ _; rw [Function.extend_apply' _ _ _ h, mul_zero]; exact Finset.sum_nonneg (fun i _ => by split <;> simp [Xpos])
  · exact ⟨f z, by rw [hf]; exact xp z, by rw [hf]; exact strict.trans_le (row z)⟩
