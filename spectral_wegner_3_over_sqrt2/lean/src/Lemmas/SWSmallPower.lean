import Lemmas.SWBlocks
open SpectralWegner3Sqrt2
private theorem fb (k n : ℕ) (hk : 1 ≤ k) (hn : 2*k+2 ≤ n) : swF n (k+1) ≤ k+1+((k+1)/2) := by
  let q := n/(k+1)
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have rem := Nat.lt_div_mul_add (a:=n) (show 0<k+1 by omega)
  have mul := Nat.mul_le_mul_right ((k+1)/2) hq
  change n < q*(k+1)+(k+1) at rem
  unfold swF swCd
  change (n+q-1)/q ≤ _
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega)).2
  rw [Nat.succ_mul, Nat.add_mul, Nat.mul_comm (k+1) q, Nat.mul_comm ((k+1)/2) q]
  omega
private theorem eqCoord {n L : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) {u v : Fin n} (e : (M.coord u).1 = (M.coord v).1) (f : (M.coord u).2.val = (M.coord v).2.val) : u=v := M.coord.injective (Sigma.ext e ((Fin.heq_ext_iff (by rw [e])).mpr f))
theorem swSmallPower {n L k : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (hk : 1 ≤ k) (hl : 2*k+2 ≤ L) (hp : swPacked L h) (hb : k ≤ 4 ∨ swTier h = 0) : swOn (graphPower G k) (swKeep M k) (2*k+1) := by
  have hF := fb k L hk hl
  obtain ⟨f,hf⟩ := swCircularBlocks L (k+1) (by omega) (by omega)
  let site (u : Fin n) := (M.coord u).1
  let dep (u : Fin n) := (M.coord u).2.val
  have hh (u : Fin n) : dep u ≤ h (site u) := by have := (M.coord u).2.isLt; dsimp [dep,site]; omega
  have dd (u : ↥(swKeep M k)) : 2*dep u < k := (Finset.mem_filter.mp u.property).2
  have zero (u : Fin n) (hz : swTier h = 0) : dep u = 0 := by
    have hsup := Finset.le_sup (f:=h) (Finset.mem_univ (site u))
    unfold swTier at hz
    have := hh u
    omega
  let col (u : ↥(swKeep M k)) : ℕ := if dep u = 0 then (f (site u)).val else swF L (k+1)
  have hcol (u : ↥(swKeep M k)) : col u < 2*k+1 := by
    dsimp [col]; split
    · have := (f (site u)).isLt; omega
    · have := dd u; omega
  refine ⟨fun v => ⟨col v,hcol v⟩, ?_⟩
  intro u v huv he
  have eq := congrArg (fun z : Fin (2*k+1) => z.val) he
  change col u = col v at eq
  dsimp only [col] at eq
  have dij := huv.2.2
  rw [M.dist] at dij
  change (if site u = site v then Nat.dist (dep u) (dep v) else dep u + dep v + swCirc L (site u).val (site v).val) ≤ k at dij
  by_cases hu : dep u = 0 <;> by_cases hv : dep v = 0 <;> simp only [hu,hv,ite_true,ite_false] at eq
  · have hne : site u ≠ site v := fun h => huv.1 (eqCoord M h (hu.trans hv.symm))
    rw [ite_eq_right hne,hu,hv] at dij
    exact hf _ _ hne (by omega) (Fin.ext eq)
  · have := (f (site u)).isLt; omega
  · have := (f (site v)).isLt; omega
  · have hk' : k ≤ 4 := hb.resolve_right (fun hz => hu (zero u hz))
    have du := dd u
    have dv := dd v
    have deq : dep u = dep v := by omega
    have hne : site u ≠ site v := fun he => huv.1 (eqCoord M he deq)
    rw [ite_eq_right hne] at dij
    have pu := hh u
    have pv := hh v
    have hgap := hp.2 _ _ hne (by omega) (by omega)
    omega
