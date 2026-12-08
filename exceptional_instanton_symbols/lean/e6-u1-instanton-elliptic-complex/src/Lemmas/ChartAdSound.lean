import Lemmas.ChartAdWords
namespace E6InstantonComplex.ChartAd
open DSp
noncomputable section
private def liftA (p : O) (v : Six) := (LinearMap.pi dReadL) (liftV p v)
private lemma cleanA (u : W) : liftA u.p (clean u.p (vec u)) = rho u := by
  unfold rho; rw [emb_scale,one_smul]; apply congrArg (LinearMap.pi dReadL); by_cases h : u.p=0 <;> ext <;> simp [liftV,emb,unpackA,mkW,vec,clean,dg,h]
private lemma gWord (w : Word) (a : J) : (wordW w a).p = gradeWord w ^^^ DSp.grade a := by induction w with | nil => exact (zxor _).symm | cons j w ih => change DSp.grade j ^^^ (wordW w a).p = _; rw [ih]; exact (Fin.xor_assoc (by decide : 8=2^3) ..).symm
private lemma sumEval (e : Expr) (a : J) (g : O) (h : ∀ t ∈ e, gradeWord t.2 = g) : liftA (g ^^^ DSp.grade a) (totalSix e a) = exprOp e (Pi.single a 1) := by
  induction e with
  | nil => simp [liftA,totalSix,exprOp,lift_zero]
  | cons p l ih =>
    obtain ⟨c,w⟩ := p
    have ht := (gWord w a).trans (congrArg (· ^^^ DSp.grade a) (h (c,w) (by simp)))
    have hl := ih fun t ht => h t (by simp [ht])
    simp only [totalSix,exprOp,List.map_cons,List.sum_cons,LinearMap.add_apply,LinearMap.smul_apply] at hl ⊢
    rw [show ∀ u v, liftA (g ^^^ DSp.grade a) (u+v) = liftA (g ^^^ DSp.grade a) u + liftA (g ^^^ DSp.grade a) v from (fun _ _ => by simp only [liftA,lift_add,map_add]),hl]
    rw [←ht,show ∀ u, liftA (wordW w a).p (c • u) = (c:ℝ) • liftA (wordW w a).p u from (fun _ => by simp only [liftA,lift_smul,map_smul]),cleanA,word_eval]
private lemma zeroEval (j : J) (k : TFLabel) (h : checkB j k = true) : exprOp (both j k) = 0 := by
  simp only [checkB,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  apply (Pi.basisFun ℝ J).ext; intro a; rw [Pi.basisFun_apply,←sumEval _ a _ h.1,h.2 a (by simp)]; simp [liftA,lift_zero]
private lemma appendE (a b : Expr) : exprOp (a++b) = exprOp a + exprOp b := by simp [exprOp]
private lemma scaleE (c : ℤ) (e : Expr) : exprOp (e.map fun (d,w) => (c*d,w)) = (c:ℝ) • exprOp e := by induction e with | nil => simp [exprOp] | cons p l ih => obtain ⟨d,w⟩ := p; simp only [List.map_cons,exprOp,List.sum_cons,smul_add,Int.cast_mul,mul_smul] at *; rw [ih]
private def F (x : Op) := Cplx (formOf x)
private lemma fadd (x y : Op) : F (x+y)=F x + F y := by simp only [F,formOf,map_add,Matrix.transpose_add,Matrix.add_mul]
private lemma fscale (c : ℤ) (x : Op) : F ((c:ℝ) • x) = (c:ℂ) • F x := by
  have h : formOf ((c:ℝ) • x) = (c:ℝ) • formOf x := by simp only [formOf,map_smul,Matrix.transpose_smul,Matrix.smul_mul]
  unfold F; rw [h]; ext a b; change (((c:ℝ)*formOf x a b :ℝ):ℂ) = (c:ℂ)*((formOf x a b:ℝ):ℂ); push_cast; rfl
private lemma expanded (l : List (ℤ × TFLabel)) : F (exprOp (expandF l)) ∈ L := by
  induction l with
  | nil => simp [expandF,F,exprOp,formOf]
  | cons p l ih =>
    obtain ⟨c,k⟩ := p
    rw [show expandF ((c,k)::l) = _ ++ expandF l from rfl,appendE,fadd,scaleE,frame_eqOp,fscale]
    apply L.add_mem _ ih; apply L.smul_mem; rw [F,complexO]; exact Submodule.subset_span (Set.mem_range_self k)
theorem checkB_sound (j : J) (k : TFLabel) (h : checkB j k = true) : BracketCheck j k := by
  have he := zeroEval j k h
  have hn (e : Expr) : exprOp (e.map fun (c,w) => (-c,w)) = - exprOp e := by
    have hh := scaleE (-1) e; simp only [neg_one_mul] at hh
    calc _ = ((-1:ℤ):ℝ) • exprOp e := hh
         _ = _ := by norm_num <;> module
  rw [both,appendE,hn,add_neg_eq_zero] at he
  have hm := expanded (selected j k); rw [←he,sides_eval] at hm
  change step _ _ _ ∈ L; rw [intertwine]; apply (L.smul_mem_iff (by norm_num : (4:ℂ) ≠ 0)).mp
  change (4:ℂ) • F _ ∈ L
  have hs : ∀ x, F ((4:ℝ) • x) = (4:ℂ) • F x := by intro x; exact fscale (4:ℤ) x
  rwa [hs] at hm
end
end E6InstantonComplex.ChartAd
