import Lemmas.RepairGeometry
open scoped Classical

/-- Repair after two near-universal vertices have been found. The pools may be
recolored on the small high-edit set, so maximality of the original cut is not needed. -/
theorem icoRepair (G : IcoGraphs) (c : IcoCuts) (h : ∀ n, icoBest (G n)) (hm : icoMaxCut G c) (hb : icoBalanced c) (hl : icoLin G c) (hd : icoMinDeg G) (hv : icoVariance G) (hh : icoHubs G) : icoEv (fun n => icoJoin (G n)) := by
  clear hm
  obtain ⟨C,Nl,hl⟩ := hl
  obtain ⟨V,Nv,hv⟩ := hv
  obtain ⟨Nb,hb⟩ := hb (1/10000) (by norm_num)
  obtain ⟨Nd,hd⟩ := hd (1/10000) (by norm_num)
  obtain ⟨Nh,hh⟩ := hh (1/10000) (by norm_num)
  obtain ⟨M,hM⟩ := exists_nat_gt (400000000*C)
  obtain ⟨M',hM'⟩ := exists_nat_gt (100000000*V)
  refine ⟨max 10000 (max Nl (max Nv (max Nb (max Nd (max Nh (max M M')))))),?_⟩
  intro n hn
  have nn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have nh : (10000:ℝ) ≤ n := by exact_mod_cast (show 10000≤n by omega)
  have nM : (M:ℝ) ≤ n := by exact_mod_cast (show M≤n by omega)
  have nM' : (M':ℝ) ≤ n := by exact_mod_cast (show M'≤n by omega)
  have cconst : 400000000*C ≤ n := hM.le.trans nM
  have vconst : 100000000*V ≤ n := hM'.le.trans nM'
  let D := (n:ℝ)/10000
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have bn (i) : |((icoPart (c n) i).card:ℝ)-n/3| ≤ D := by simpa [D,div_eq_mul_inv,mul_comm] using hb n (by omega) i
  have de (i) : 2*(n:ℝ)/3-D ≤ icoDeg (G n) i := by have H := hd n (by omega) i; dsimp [D]; linarith
  have ed : 4*(icoInt (G n) (c n) Finset.univ + icoHole (G n) (c n)) ≤ D^2 := by
    have H := hl n (by omega); dsimp [D]; nlinarith only [H,mul_le_mul_of_nonneg_right cconst nn.le]
  obtain ⟨p,q,hpq,hp,hq⟩ := hh n (by omega)
  have hp' : n-D ≤ icoDeg (G n) p := by dsimp [D]; linarith
  have hq' : n-D ≤ icoDeg (G n) q := by dsimp [D]; linarith
  obtain ⟨k,P,d,cover,big,miss,up⟩ := icoRepairGeometry (G n) (h n).1 (c n) D hD (by dsimp [D]; linarith) bn ed de p q hpq hp' hq'
  obtain ⟨x,_,_,he,var⟩ := hv n (by omega)
  let L := ∑ i, |x i-1|
  have CS : L^2 ≤ (n:ℝ)*(∑ i, (x i-1)^2) := by simpa [L] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) (fun i => |x i-1|)
  have err : L ≤ D := by
    by_contra! hbad
    have t : 0 < L + D := by linarith
    dsimp [D] at hbad t
    nlinarith only [CS,mul_le_mul_of_nonneg_left var nn.le,mul_le_mul_of_nonneg_right vconst nn.le,mul_pos (sub_pos.mpr hbad) t]
  have coord (i) : |icoRad (G n)*x i-icoDeg (G n) i| ≤ D := by
    let S := Finset.univ.filter ((G n).Adj i)
    have e : (∑ j ∈ S, x j) = icoRad (G n)*x i := by simpa [S,Finset.sum_filter] using he i
    have eq : icoRad (G n)*x i-icoDeg (G n) i = ∑ j ∈ S, (x j-1) := by rw [←e]; simp [icoDeg,S,Finset.sum_sub_distrib]
    rw [eq]; exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_univ_sum_of_nonneg (fun j => abs_nonneg (x j-1))).trans err)
  let s := 3*icoRad (G n)/(2*n)
  let y (i : Fin n) := s*x i
  have ye (i) : (∑ j, if (G n).Adj i j then y j else 0) = icoRad (G n)*y i := by
    calc _ = s * (∑ j, if (G n).Adj i j then x j else 0) := by simp [y,Finset.mul_sum,mul_ite]
         _ = _ := by rw [he]; dsimp [y]; ring
  have eqy (i) : y i*(2*n) = 3*(icoRad (G n)*x i) := by dsimp [y,s]; field_simp
  have den : (0:ℝ) < 2*n := by positivity
  have hub (i) (hi : n-D ≤ icoDeg (G n) i) : 73/50 ≤ y i := by
    apply le_of_mul_le_mul_right _ den
    rw [eqy]; have a := (abs_le.mp (coord i)).1; dsimp [D] at hi a; linarith
  apply icoRepairFinite (G n) (h n) k P p q hpq cover big miss y ye (hub p hp') (hub q hq')
  intro i hip hiq
  obtain ⟨a,b⟩ := abs_le.mp (coord i)
  have lb := de i; have ub := up i hip hiq
  dsimp [D] at lb ub a b
  constructor
  · apply le_of_mul_le_mul_right _ den; rw [eqy]; linarith
  · apply le_of_mul_le_mul_right _ den; rw [eqy]; linarith
