import Lemmas.ChartAdAction
namespace E6InstantonComplex.ChartAd
open DSp Matrix
noncomputable section
abbrev Op := Module.End ℝ ACoord
def rho (u : W) : ACoord := (LinearMap.pi dReadL) (unpackA (emb 1 u))
def hv (a : J) : ℤ := if a.val < 3 then 1 else 2
set_option maxHeartbeats 6000000 in
lemma metric (u : W) (a : J) : (ip u (unit a) : ℝ) = rho u a * (hv a : ℝ) := by
  obtain ⟨p,aa,b,c,x,y,z⟩ := u
  fin_cases a <;> norm_num [ip,unit,DSp.grade,dg,rho,emb,sx,unpackA,dReadL,dRead,hv,eq_comm,Fin.ofNat] <;> first | tauto | (split_ifs <;> ring)
lemma rho_unit (a : J) : Pi.single a (1:ℝ) = rho (unit a) := by
  unfold rho; rw [←unit_raw]; funext k; fin_cases k <;> rfl
lemma rho_step (j : J) (u : W) : chartSL j (rho u) = rho (prod (unit j) u) := by
  have inv (v : AC) : rawDMap ((LinearMap.pi dReadL) v) = v := by apply dRead_ext; intro i; fin_cases i <;> rfl
  change (2:ℕ) • (LinearMap.pi dReadL) (prodL _ (rawDMap ((LinearMap.pi dReadL) _))) = _
  rw [inv,mulRep]; have he : rawAlbert (Pi.single j 1) = emb 1 (unit j) := congrArg packA (unit_raw j)
  rw [he]; change 2 • (LinearMap.pi dReadL) (unpackA (jmul _ (emb 1 u))) = _
  rw [prod_eval,emb_scale]; unfold rho; rw [emb_scale]; simp only [map_smul]; rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]; norm_num

def OMap : TFLabel → Op
  | .inl n => let p := derivPick n; chartSL p.1 * chartSL p.2 - chartSL p.2 * chartSL p.1
  | .inr n => chartSL n
abbrev RM := Matrix J J ℝ
abbrev Cplx : RM →+* ChartMatrix := (algebraMap ℝ ℂ).mapMatrix
def H : RM := Matrix.diagonal fun a => (hv a : ℝ)
def formOf (f : Op) : RM := (LinearMap.toMatrixAlgEquiv' f).transpose * H
lemma entryForm (f : Op) (a b : J) : formOf f a b = f (Pi.single a 1) b * (hv b:ℝ) := by simp [formOf,H,Matrix.mul_diagonal,LinearMap.toMatrixAlgEquiv'_apply]
lemma rep (k : TFLabel) : formOf (OMap k) = (Int.castRingHom ℝ).mapMatrix (chartZM k) := by
  ext a b; rw [entryForm,rho_unit]
  cases k with
  | inl n =>
    simp only [OMap,LinearMap.sub_apply,Module.End.mul_apply,rho_step,Pi.sub_apply,sub_mul,←metric]
    change ((ip _ _ : ℝ) - (ip _ _ : ℝ)) = ((entry (derivPick n).1 (derivPick n).2 a b : ℤ):ℝ)
    simp only [entry,commI,Int.cast_sub]
  | inr n => simp only [OMap,rho_step,←metric]; rfl
set_option maxHeartbeats 60000000 in
private lemma symJ : ∀ i j k : J, rcJEntry i j k = rcJEntry i k j := by intro i; fin_cases i <;> decide +kernel
lemma self (j : J) : (LinearMap.toMatrixAlgEquiv' (chartSL j)).transpose * H = H * LinearMap.toMatrixAlgEquiv' (chartSL j) := by
  have hs : (formOf (chartSL j)).transpose = formOf (chartSL j) := by rw [show chartSL j = OMap (.inr j) from rfl,rep]; ext a b; change (rcJEntry j b a:ℝ) = (rcJEntry j a b:ℝ); rw [symJ j b a]
  simpa only [formOf,Matrix.transpose_mul,H,Matrix.diagonal_transpose,Matrix.transpose_transpose] using hs.symm
lemma complexS (j : J) : Cplx (LinearMap.toMatrixAlgEquiv' (chartSL j)) = S j := by rw [chartZS_real]; ext i l; change ((chartZS j i l : ℝ) : ℂ) = (chartZS j i l : ℂ); norm_cast
lemma complexO (k : TFLabel) : Cplx (formOf (OMap k)) = M k := by rw [rep]; ext i l; change ((chartZM k i l : ℝ) : ℂ) = (chartZM k i l : ℂ); norm_cast
lemma intertwine (j : J) (k : TFLabel) : step (S j).transpose (S j) (M k) = Cplx (formOf (OMap k * chartSL j - chartSL j * OMap k)) := by
  rw [←complexO,←complexS]; unfold step
  have ht (A : RM) : (Cplx A).transpose = Cplx A.transpose := rfl
  rw [ht,←map_mul,←map_mul,←map_sub]; apply congrArg Cplx; unfold formOf
  simp only [map_sub,map_mul,Matrix.transpose_sub,Matrix.transpose_mul,sub_mul]
  simp only [mul_assoc]; rw [←self j]
end
end E6InstantonComplex.ChartAd
