import Lemmas.ChartAltWedge
import Lemmas.DerivSparseColumns
namespace E6InstantonComplex
noncomputable section
open DSp Polynomial
def chartSL (j : Fin 27) : Module.End ℝ ACoord := 2 • (LinearMap.pi dReadL).comp ((prodL (rawAlbert (Pi.single j 1))).comp rawDMap)
lemma chartSL_apply (j : Fin 27) (u : ACoord) : chartSL j u = chartS j u := by
  funext i; change 2 • dReadL i (prodL _ (rawDMap u)) = 2 • _
  rw [mulRep]; rfl
def chartPoly (s : Module.End ℝ ACoord) : Module.End ℝ ACoord := s^4 + 6 • s^3 + 23 • s^2 + 66 • s + 96 • 1
lemma chartPoly_apply (j : Fin 27) (u : ACoord) : chartPoly (chartSL j) u = chartR j u := by simp only [chartPoly, chartR,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,pow_succ,Module.End.mul_apply,pow_zero,chartSL_apply]
private def chartEmbed (t : O) (w : Six) := (LinearMap.pi dReadL) (liftV t w)
private lemma coord_unpack (u : AC) : rawDMap ((LinearMap.pi dReadL) u) = u := by
  apply dRead_ext; intro i; fin_cases i <;> rfl
private lemma chart_st (j : J) (t : O) (w : Six) : chartSL j (chartEmbed t w) = chartEmbed ((grade j) ^^^ t) (vec (prod (unit j) (mkW t w))) := by
  change (2:ℕ) • (LinearMap.pi dReadL) (prodL _ (rawDMap ((LinearMap.pi dReadL) _))) = _
  rw [coord_unpack,mulRep]
  have he : rawAlbert (Pi.single j 1) = emb 1 (unit j) := congrArg packA (unit_raw j)
  rw [he]; change 2 • (LinearMap.pi dReadL) (unpackA (jmul _ (emb 1 _))) = _
  rw [prod_eval,emb_scale]; simp only [map_smul]; rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]; norm_num; rfl
private lemma chart_unit (i : J) : Pi.single i (1:ℝ) = chartEmbed (grade i) (vec (unit i)) := by
  have h := unit_raw i
  rw [emb_scale,one_smul] at h
  change rawDUnit i = liftV (grade i) (vec (unit i)) at h
  change _ = (LinearMap.pi dReadL) _; rw [← h]
  funext k; fin_cases k <;> rfl
private def stepW (j : J) (u : W) := prod (unit j) u
private def iterW (j i : J) : ℕ → W
 | 0 => unit i
 | n+1 => stepW j (iterW j i n)
private lemma iter_eval (j i : J) (n : ℕ) : (chartSL j^n) (Pi.single i 1) = chartEmbed (iterW j i n).p (vec (iterW j i n)) := by
  induction n with
  | zero => exact chart_unit i
  | succ n ih => rw [pow_succ',Module.End.mul_apply,ih,chart_st]; rfl
private def cleanW (u : W) : Six := (dg u.p u.a,dg u.p u.b,dg u.p u.c,u.x,u.y,u.z)
private lemma embed_clean (u : W) : chartEmbed u.p (vec u) = chartEmbed u.p (cleanW u) := by
  apply congrArg (LinearMap.pi dReadL); by_cases h : u.p=0 <;> ext <;> simp [liftV,emb,mkW,vec,cleanW,dg,unpackA,h]
private def checkW (j i : J) : Prop := let a:=iterW j i 1; let b:=iterW j i 3; let c:=iterW j i 5; a.p=b.p ∧ a.p=c.p ∧ cleanW c + (4:ℤ) • cleanW a = (5:ℤ) • cleanW b
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma cert (j i : J) (hj : 11 ≤ j.val) : checkW j i := by
  have h : ∀ j i : J, decide (11 ≤ j.val) = true → (let a:=iterW j i 1; let b:=iterW j i 3; let c:=iterW j i 5; a.p=b.p ∧ a.p=c.p ∧ cleanW c + (4:ℤ) • cleanW a = (5:ℤ) • cleanW b) := by decide +kernel
  exact h j i (decide_eq_true hj)
lemma chartSL_quintic (j : J) (hj : 11 ≤ j.val) : chartSL j ^ 5 + 4 • chartSL j = 5 • chartSL j ^ 3 := by
  apply (Pi.basisFun ℝ J).ext; intro i
  rw [Pi.basisFun_apply]; simp only [LinearMap.add_apply,LinearMap.smul_apply]
  change (chartSL j ^ 5) (Pi.single i 1) + 4 • (chartSL j ^ 1) (Pi.single i 1) = 5 • (chartSL j ^ 3) (Pi.single i 1)
  rw [iter_eval,iter_eval,iter_eval,embed_clean,embed_clean (iterW j i 1),embed_clean (iterW j i 3)]
  obtain ⟨hb,hc,h⟩ := cert j i hj
  change (iterW j i 1).p = (iterW j i 3).p at hb
  change (iterW j i 1).p = (iterW j i 5).p at hc
  rw [← hc,← hb]
  have he := congrArg (chartEmbed (iterW j i 1).p) h
  have hn (n : ℕ) (u : ACoord) : (n:ℝ) • u = n • u := Nat.cast_smul_eq_nsmul _ _ _
  simpa only [chartEmbed,lift_add,lift_smul,map_add,map_smul,Int.cast_ofNat,show (4:ℝ) • _ = (4:ℕ) • _ from hn 4 _,show (5:ℝ) • _ = (5:ℕ) • _ from hn 5 _] using he
private lemma pinv (s : Module.End ℝ ACoord) (h : s^5 + 4 • s = 5 • s^3) : chartPoly s * chartPoly (-s) = (9216:ℕ) • 1 := by
  let x : ℤ[X] := X
  let p' (t : ℤ[X]) := t^4 + 6*t^3 + 23*t^2 + 66*t + 96
  have he : p' x * p' (-x) = (x^3 + 15*x) * (x^5 + 4*x - 5*x^3) + 9216 := by dsimp [p']; ring
  have hh := congrArg (aeval s) he
  have eqn : chartPoly s * chartPoly (-s) = (s^3 + 15 • s) * (s^5 + 4 • s - 5 • s^3) + (9216:ℕ) • 1 := by simpa only [chartPoly,x,p',map_mul,map_add,map_neg,map_sub,map_pow,aeval_X,map_ofNat,nsmul_eq_mul,Nat.cast_ofNat,mul_one] using hh
  rw [eqn,h,sub_self,mul_zero,zero_add]
theorem chartAlbert_inverse (j : J) (hj : 11 ≤ j.val) : chartPoly (chartSL j) * chartPoly (-chartSL j) = (9216:ℕ) • 1 := pinv _ (chartSL_quintic j hj)
end
end E6InstantonComplex
