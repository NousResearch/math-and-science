import Lemmas.HighestMixedCoords
namespace E6InstantonComplex.HB
noncomputable section
lemma wedge_alt (n) (x : PencilC V) (w : PencilC (Form n)) : chartAltModel (n+1) (pencilWedge n x w) = chartAltWedge (chartCotangent x) (chartAltModel n w) := by
  have hw (z : PencilC V) (u : PencilC (Form n)) : pencilWedge n z u = chartWedgeC n z u := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp [ha,hb]
    | tmul a x =>
      rw [chart_tmul_as_smul,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply]; congr 1
      induction u using TensorProduct.inductionOn with
      | add c d hc hd => simp only [map_add,hc,hd]
      | tmul b v => rw [chart_tmul_as_smul,map_smul,map_smul,chartWedgeC_real,pencilWedge_real]; rfl
  rw [hw]; change chartAltModel _ ((chartAltModel _).symm _) = _; rw [LinearEquiv.apply_symm_apply]; rfl
private lemma slot (x : PencilC V) (v : Fin 1 → ChartAxes) : chartAltModel 1 ((highestOneForm.baseChange ℂ) x) v = chartCotangent x (v 0) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha,hb]
  | tmul a x =>
    rw [chart_tmul_as_smul,map_smul,map_smul,map_smul,smul_apply,LinearMap.smul_apply]; congr 1
    let L := chartAltModel 1 ((highestOneForm.baseChange ℂ) (pencilReal x))
    have he : L = AlternatingMap.ofSubsingleton ℂ ChartAxes ℂ (0 : Fin 1) (chartCotangent (pencilReal x)) := by
      apply (chartAltCoords 1).injective; funext t; rw [chartAltCoords_apply,chartAltCoords_apply]
      change chartAltModel 1 (pencilReal (highestOneForm x)) _ = _
      rw [chartAltModel_real_apply]; change (x (t.val 0) : ℂ) = chartCotangent (pencilReal x) _; rw [chartCotangent_real_apply]
    exact congrArg (fun f : ChartAlt 1 => f v) he
abbrev drop {n : ℕ} (u : IncTuple (n+1)) (i : Fin (n+1)) : IncTuple n := ⟨u.1 ∘ i.succAbove, u.2.comp (Fin.strictMono_succAbove i)⟩
lemma wedge_ax (n) (a : IX) (w : PencilC (Form n)) (u : IncTuple (n+1)) : coords (n+1) (pencilWedge n (highestMixedAxis a) w) u = ∑ i : Fin (n+1), (-1:ℂ)^i.val * (if u.1 i=a then fac a else 0) * coords n w (drop u i) := by
 rw [coords_apply,wedge_alt,chartAltWedge,AlternatingMap.alternatizeUncurryFin_apply]; apply Finset.sum_congr rfl; intro i _; rw [coords_apply]; simp only [LinearMap.smulRight_apply,smul_apply,smul_eq_mul,mixed_ax,zsmul_eq_mul]; push_cast
 have e : i.removeNth (fun k => ax (u.1 k)) = fun k => ax ((drop u i).1 k) := rfl
 rw [e]; ring
theorem rawPair (t u : IncTuple 2) : coords 2 (gradeRawPair t) u = if u=t then fac (t.1 0) * fac (t.1 1) else 0 := by
 rw [gradeRawPair,wedge_ax,Fin.sum_univ_two]; simp only [coords_apply,slot,mixed_ax]; change (-1:ℂ)^0 * (if u.1 0=t.1 0 then _ else 0) * (if u.1 1=t.1 1 then _ else 0) + (-1:ℂ)^1 * (if u.1 1=t.1 0 then _ else 0) * (if u.1 0=t.1 1 then _ else 0) = _
 have ht := t.2 (by decide : (0:Fin 2)<1); have hu := u.2 (by decide : (0:Fin 2)<1)
 have ext' (h0 : u.1 0=t.1 0) (h1 : u.1 1=t.1 1) : u=t := by apply Subtype.ext; funext i; fin_cases i <;> assumption
 split_ifs <;> simp_all <;> omega
end
end E6InstantonComplex.HB
