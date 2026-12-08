import Lemmas.BilCF
import Lemmas.SplitColumns
namespace F4Sp3Sp1InstantonComplex
noncomputable section
theorem split_pull_entries (g : Fin 24) (t : IncTuple 2) : let i := t.val 0; let j := t.val 1; let L := fun i => lo (ix14 i); let H := fun i => hi (ix14 i); cpull splitE 2 (scalarCast (realForms g)) t = ((signedZ g (L i) (L j) - eps i * eps j * signedZ g (H i) (H j) : ℤ) : ℂ) + ((eps j * signedZ g (L i) (H j) + eps i * signedZ g (H i) (L j) : ℤ) : ℂ) * Complex.I := by
  dsimp only
  rw [cpull_apply]
  let i := t.val 0; let j := t.val 1
  have he : (fun r => splitE (cb (t.val r))) = ![splitE (cb i),splitE (cb j)] := by funext r; fin_cases r <;> rfl
  rw [he]; change bilCF _ _ _ = _
  rw [splitE_col i,splitE_col j]; simp only [map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,Int.cast_add,Int.cast_sub,Int.cast_mul]
  have hl := col_values.2 (ix14 i); have hr := col_values.2 (ix14 j)
  have h00 := bil_signedZ g (lo (ix14 i)) (lo (ix14 j)); have h01 := bil_signedZ g (lo (ix14 i)) (hi (ix14 j)); have h10 := bil_signedZ g (hi (ix14 i)) (lo (ix14 j)); have h11 := bil_signedZ g (hi (ix14 i)) (hi (ix14 j))
  simp only [hl.1,hl.2.1,hr.1,hr.2.1] at h00 h01 h10 h11
  rw [←h00,←h01,←h10,←h11]; ring_nf; simp [Complex.I_sq]; ring
end
end F4Sp3Sp1InstantonComplex
