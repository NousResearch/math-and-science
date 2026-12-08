import Lemmas.Split
namespace E6Sp4InstantonComplex
abbrev Q4Weight := Fin 4 → ℤ
def q4Inc (s : List ℕ) (u : ℕ) : ℤ := if s.contains u then 1 else 0
def q4SW (s : List ℕ) (u : Fin 4) : ℤ := q4Inc s (2*u.val) - q4Inc s (2*u.val+1)
def q4Var (i : Fin 42) : Q4Weight := q4SW ((sCol i).headD ([],0)).1
def q4Unit (a : ℕ) (u : Fin 4) : ℤ := (if 2*u.val = a then 1 else 0) - (if 2*u.val+1 = a then 1 else 0)
def q4Gen (g : Fin 36) : Q4Weight := let (a,b) := symPairs.getD g.val (0,0); q4Unit a + q4Unit b
private def acts (g : Fin 36) := let (a,b) := symPairs.getD g.val (0,0); if a=b then [symAct a b] else [symAct a b,symAct b a]
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
private theorem same : ∀ i : Fin 42, ∀ p ∈ sCol i, ∀ u : Fin 4, q4SW p.1 u = q4Var i u := by decide +kernel
private theorem gens : ∀ g : Fin 36, ∀ p ∈ acts g, ∀ u : Fin 4, q4Unit p.2.1 u - q4Unit p.1 u = q4Gen g u := by decide +kernel
private theorem comp (s : List ℕ) (u : ℕ) (hu : u < 8) : 1 - q4Inc (compList s) u = q4Inc s u := by
  by_cases h : u ∈ s <;> simp [q4Inc,compList,h,hu]
private theorem rep (a b : ℕ) (s t : List ℕ) (k : ℤ) (e : replaceElem a b s = some (t,k)) (u : ℕ) : 1 - q4Inc t u + q4Inc s u = 1 + (if u = b then 1 else 0) - (if u = a then 1 else 0) := by
  unfold replaceElem at e; split at e <;> try contradiction
  rename_i hbs; split at e
  · rename_i he; cases e; subst b; ring
  · split at e <;> try contradiction
    rename_i has; cases e; simp only [Bool.not_eq_true', Bool.eq_false_iff] at hbs has
    simp_all only [List.contains_iff_mem]
    by_cases h1 : u=a <;> by_cases h2 : u=b <;> by_cases h3 : u ∈ s <;> by_cases h4 : u<a <;> by_cases h5 : a<u <;> simp_all [q4Inc,List.mem_filter] <;> omega
private theorem sum_zero (L : List ℤ) (h : ∀ z ∈ L, z = 0) : L.sum = 0 := by induction L with | nil => rfl | cons a l ih => simp [h a (by simp),ih (fun z hz => h z (by simp [hz]))]
private def term (r s : List ℕ × ℤ) (p : ℕ × ℕ × ℤ) := match replaceElem p.1 p.2.1 s.1 with
  | none => 0
  | some (t,e) => if t=compList r.1 then r.2*s.2*p.2.2*e*wedge4Sign r.1 t else 0
theorem q4_entry_profile (g : Fin 36) (i j : Fin 42) (h : splitEntry g i j ≠ 0) : q4Var i + q4Var j = q4Gen g := by
  funext u; by_contra hn; apply h
  change ((sCol i).flatMap (fun r => (sCol j).flatMap fun s => (acts g).map (term r s))).sum = 0
  apply sum_zero; intro z hz
  obtain ⟨r,hr,l⟩ := List.mem_flatMap.mp hz; obtain ⟨s,hs,l⟩ := List.mem_flatMap.mp l; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp l
  unfold term; split
  · rfl
  · rename_i t e he; split
    · rename_i ht; subst t; exfalso; apply hn
      have he0 := rep _ _ _ _ _ he (2*u.val); have he1 := rep _ _ _ _ _ he (2*u.val+1)
      have hc0 := comp r.1 (2*u.val) (by omega); have hc1 := comp r.1 (2*u.val+1) (by omega)
      have hg := gens g p hp u
      change q4Var i u + q4Var j u = q4Gen g u
      rw [←same i r hr u,←same j s hs u]; unfold q4SW; unfold q4Unit at hg; omega
    · rfl
end E6Sp4InstantonComplex
