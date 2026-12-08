import Lemmas.WedgeGramLookup
namespace E6InstantonComplex.WGPacked
set_option maxRecDepth 8192
set_option maxHeartbeats 60000000
def fc (i j : Fin 54) (k l : TFLabel) := ((axes (wgIndexGrade i ^^^ wgGenGrade k)).map (fun r => tfWeight r * fast k i r * fast l j r)).sum
def fe (u v : WGLabel) : ℤ := (if u=v then 3456 else 0) - tfWeight v.1 * ((tfInvRow u.2).map (fun c => c.2 * fc u.1 v.1 v.2 c.1)).sum
def fr (g : WGGrade) := let L := items g; L.map (fun u => L.map (fe u))
def smallCheck (g : WGGrade) := let M := fr g; let x := (List.range M.length).map (fun i => (2^100:ℤ)^i); let y := step M 1 0 (step M 6 (5*3456) (step M 27 (29*3456) (step M 3 (5*3456) x))); decide (M.length≤128) && M.all (fun r => r.all (fun a => decide (a.natAbs≤8192))) && y.all (· == 0)
lemma fe_eq : fe = entry := by funext u v; simp only [fe,entry,fc,cross,fast_eq]
lemma fr_eq (g : WGGrade) : fr g = rows g := by unfold fr rows; rw [fe_eq]
theorem smallSound (g : WGGrade) (h : smallCheck g = true) : wgIP (wgBlock g) = 0 := by
  apply check_sound; unfold smallCheck at h; rw [fr_eq] at h; exact h
end E6InstantonComplex.WGPacked
