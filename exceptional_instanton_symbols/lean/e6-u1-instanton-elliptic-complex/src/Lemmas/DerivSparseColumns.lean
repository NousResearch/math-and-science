import Lemmas.DerivRawReconstruction
namespace E6InstantonComplex.DSp
abbrev Six := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
def vec (u : W) : Six := (u.a,u.b,u.c,u.x,u.y,u.z)
def mkW (t : O) (v : Six) : W := ⟨t,v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2⟩
noncomputable def liftV (t : O) (v : Six) : AC := unpackA (emb 1 (mkW t v))
lemma lift_sub (t : O) (v w : Six) : liftV t (v-w) = liftV t v - liftV t w := by ext <;> simp [liftV,unpackA,emb,mkW,sx,dg] <;> split_ifs <;> simp_all
lemma lift_zero (t : O) : liftV t 0 = 0 := by by_cases h : t=0 <;> ext <;> simp [liftV,unpackA,emb,mkW,sx,dg,h]
lemma lift_add (t : O) (v w : Six) : liftV t (v+w) = liftV t v + liftV t w := by ext <;> simp [liftV,unpackA,emb,mkW,sx,dg] <;> split_ifs <;> simp_all
lemma lift_smul (t : O) (n : ℤ) (v : Six) : liftV t (n • v) = (n:ℝ) • liftV t v := by ext <;> simp [liftV,unpackA,emb,mkW,sx,dg] <;> split_ifs <;> simp_all
lemma emb_scale (r : ℝ) (u : W) : unpackA (emb r u) = r • liftV u.p (vec u) := by ext <;> simp [liftV,vec,unpackA,emb,mkW,sx]
lemma unit_raw (i : J) : rawDUnit i = unpackA (emb 1 (unit i)) := by
  have h := basisA_scaled i
  rw [basis_eval,emb_scale,show scale i = dScale i from rfl] at h
  simpa only [emb_scale,one_smul] using ((smul_right_injective AC (dScale_ne i)) h).symm
def pairGrade (p : DPair) : O := grade p.1 ^^^ grade p.2
def triple (a b s : J) := prod (unit a) (prod (unit b) (unit s))
def col (p : DPair) (s : J) : Six := vec (triple p.1 p.2 s) - vec (triple p.2 p.1 s)
lemma trgrade (a b s : J) : (triple a b s).p = pairGrade (a,b) ^^^ grade s := (Fin.xor_assoc (show 8 = 2^3 by decide) _ _ _).symm
/-- Read a doubled-Jordan commutator column in its single octonion grade. -/
theorem col_eval (p : DPair) (s : J) : (4:ℝ) • rawDOper p (rawDUnit s) = liftV (pairGrade p ^^^ grade s) (col p s) := by
  rw [rawDOper,dOper_apply,unit_raw,unit_raw,unit_raw,pack_unpack,pack_unpack,pack_unpack]
  change (4:ℝ) • (unpackA (jmul _ (jmul _ _)) - unpackA (jmul _ (jmul _ _))) = _
  simp only [prod_eval]
  change (4:ℝ) • (unpackA (emb (1*(1*1/2)/2) (triple p.1 p.2 s)) - unpackA (emb (1*(1*1/2)/2) (triple p.2 p.1 s))) = _
  rw [emb_scale,emb_scale,trgrade,trgrade,col,lift_sub]
  have swap : pairGrade (p.2,p.1) = pairGrade p := Fin.xor_comm _ _
  simp only [swap,smul_sub,smul_smul]; norm_num
end E6InstantonComplex.DSp
