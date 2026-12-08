import Lemmas.DerivSparseAlbert
namespace E6InstantonComplex.DSp
def grade (j : J) : O := ⟨(j.val-3)%8,Nat.mod_lt _ (by decide)⟩
def unit (j : J) : W := ⟨grade j,if j=0 then 1 else 0,if j=1 then 1 else 0,if j=2 then 1 else 0,if 3 ≤ j.val ∧ j.val<11 then 1 else 0,if 11 ≤ j.val ∧ j.val<19 then 1 else 0,if 19 ≤ j.val then 1 else 0⟩
noncomputable def scale (j : J) : ℝ := if j.val<3 then Real.sqrt 2 else 1
set_option maxHeartbeats 1500000 in
lemma basis_eval (j : J) : basisA j = emb (scale j) (unit j) := by
  unfold basisA toAlbert27 emb; congr 1 <;> try funext k
  all_goals simp only [scale,unit,grade,dg,sx,Pi.single_apply, Fin.ext_iff,Fin.val_zero,Fin.val_one, Fin.isValue]
  all_goals split_ifs <;> first | (exfalso; omega) | norm_num
def ip (u v : W) : ℤ := if u.p=v.p then dg u.p (u.a*v.a+u.b*v.b+u.c*v.c) + 2*(u.x*v.x+u.y*v.y+u.z*v.z) else 0
lemma ip_eval (r s : ℝ) (u v : W) : jinner (emb r u) (emb s v) = r*s/2*(ip u v : ℝ) := by
  simp only [jinner,jtrace,jmul,emb,dot_sx,ip,dg]; split_ifs <;> simp_all <;> ring
lemma inner_sub (X Y Z : Albert) : jinner (X.sub Y) Z = jinner X Z - jinner Y Z := (innerL Z).map_sub (unpackA X) (unpackA Y)
def commI (a b c d : W) : ℤ := ip (prod a (prod b c)) d - ip (prod b (prod a c)) d
def entry (a b c d : J) := commI (unit a) (unit b) (unit c) (unit d)
/-- Real matrix coefficient of the frozen commutator on any four orthonormal basis indices. -/
theorem eval_basis (a b c d : J) : jinner (jderiv (basisA a) (basisA b) (basisA c)) (basisA d) = scale a*scale b*scale c*scale d/8*(entry a b c d : ℝ) := by
  simp only [basis_eval,jderiv,inner_sub,prod_eval,ip_eval,entry,commI,Int.cast_sub]; ring
end E6InstantonComplex.DSp
