import Lemmas.SWShortDeep
import Lemmas.SWShortShallow
open SpectralWegner3Sqrt2

theorem swShort {n L k : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (r : ℝ) (hs : SpectralRadiusLe G r) (hk : 1 ≤ k) (hp : swPacked L h) (hl : L/2 ≤ k) : swWin G k r := by
  classical
  obtain ⟨g,gd,gi⟩ := swShortDeep hp hl
  obtain ⟨c,f,ca,cc,fr,fc⟩ := swShortShallow hp hl
  dsimp only at ca cc fr fc
  let site (u : Fin n) := (M.coord u).1
  let dep (u : Fin n) := (M.coord u).2.val
  have dh (u) : dep u ≤ h (site u) := by have H := (M.coord u).2.isLt; dsimp [dep,site]; omega
  have inj {u v} (e : site u = site v) (q : dep u = dep v) : u=v := M.coord.injective (Sigma.ext e ((Fin.heq_ext_iff (congrArg (fun i => h i + 1) e)).mpr q))
  have dist (u v) : G.dist u v = if site u = site v then Nat.dist (dep u) (dep v) else dep u + dep v + swCirc L (site u).val (site v).val := M.dist u v
  have diam (i j : Fin L) : swCirc L i.val j.val ≤ L/2 := by have := i.isLt; have := j.isLt; unfold swCirc; omega
  let C := Finset.univ.filter fun u => dep u ≤ c (site u)
  have clique : IsCliqueIn (graphPower G k) C := by
    intro u hu v hv ne
    have du := (Finset.mem_filter.mp hu).2; have dv := (Finset.mem_filter.mp hv).2
    change dep u ≤ c (site u) at du; change dep v ≤ c (site v) at dv
    have cu := ca (site u); have cv := ca (site v)
    refine ⟨ne,M.reach u v,?_⟩
    rw [dist]; split
    · unfold Nat.dist; omega
    · rename_i ij
      have hd := diam (site u) (site v)
      by_cases h₁ : dep u = 0 <;> by_cases h₂ : dep v = 0
      · omega
      · omega
      · omega
      · have := cc (site u) (site v) ij (by omega) (by omega); omega
  let key (u : Fin n) : Fin L × ℕ := if dep u = 0 then (site u,0) else if dep u ≤ k-L/2 then f (site u) (dep u) else (g (site u) (dep u),0)
  have kr (u) : (key u).2 ≤ c (key u).1 := by
    dsimp only [key]; split
    · exact Nat.zero_le _
    · rename_i hn; split
      · rename_i ht; exact (fr _ _ (by omega) (le_min (dh u) ht)).2
      · exact Nat.zero_le _
  let pos (u : Fin n) : Σ i : Fin L, Fin (h i + 1) := ⟨(key u).1,⟨(key u).2,by have := kr u; have := ca (key u).1; omega⟩⟩
  let lab (u : Fin n) : Fin n := M.coord.symm (pos u)
  have labSite (u) : site (lab u) = (key u).1 := congrArg Sigma.fst (M.coord.apply_symm_apply (pos u))
  have labDep (u) : dep (lab u) = (key u).2 := congrArg (fun z : Σ i : Fin L, Fin (h i+1) => z.2.val) (M.coord.apply_symm_apply (pos u))
  let color (u : Fin n) : ↥C := ⟨lab u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [labDep,labSite]; exact kr u⟩⟩
  refine ⟨n,G,C,hs,clique,fun u => C.equivFin (color u),?_⟩
  have proper (u v : Fin n) (uv : (graphPower G k).Adj u v) (ord : dep u ≤ dep v) (he : key u = key v) : False := by
    have dij := uv.2.2
    rw [dist] at dij
    have hu := dh u; have hv := dh v
    by_cases V : dep v = 0
    · have U : dep u = 0 := by omega
      simp only [key,U,V,ite_true,Prod.mk.injEq,and_true] at he
      exact uv.1 (inj he (U.trans V.symm))
    by_cases V' : dep v ≤ k-L/2
    · have U' : dep u ≤ k-L/2 := by omega
      have rv := (fr (site v) (dep v) (by omega) (le_min hv V')).1
      by_cases U : dep u = 0
      · have z := congrArg Prod.snd he
        simp [key,U,V,V'] at z; omega
      · simp only [key,U,V,U',V',ite_true,ite_false] at he
        rcases fc _ _ _ _ (by omega) (le_min hu U') (by omega) (le_min hv V') he with ⟨ij,tu⟩ | ⟨ij,far⟩
        · exact uv.1 (inj ij tu)
        · rw [ite_eq_right ij] at dij; omega
    · have gdv := gd (site v) (dep v) (by omega) hv
      by_cases U : dep u = 0
      · have ij := congrArg Prod.fst he
        simp only [key,U,V,V',ite_true,ite_false] at ij
        have ne : site u ≠ site v := by rw [ij]; exact gdv.1
        rw [ite_eq_right ne, U, ij] at dij
        have sy : swCirc L (g (site v) (dep v)).val (site v).val = swCirc L (site v).val (g (site v) (dep v)).val := by unfold swCirc; omega
        rw [sy] at dij; omega
      · by_cases U' : dep u ≤ k-L/2
        · have ru := (fr (site u) (dep u) (by omega) (le_min hu U')).1
          have z := congrArg Prod.snd he
          simp [key,U,V,U',V'] at z; omega
        · have ij := congrArg Prod.fst he
          simp only [key,U,V,U',V',ite_false] at ij
          obtain ⟨e,q⟩ := gi _ _ _ _ (by omega) hu (by omega) hv ij
          exact uv.1 (inj e q)
  intro u v uv eq
  have leq := congrArg Subtype.val (C.equivFin.injective eq)
  change lab u = lab v at leq
  have he : key u = key v := Prod.ext (by simpa only [labSite] using congrArg site leq) (by simpa only [labDep] using congrArg dep leq)
  rcases le_total (dep u) (dep v) with hh | hh
  · exact proper u v uv hh he
  · exact proper v u uv.symm hh he.symm
