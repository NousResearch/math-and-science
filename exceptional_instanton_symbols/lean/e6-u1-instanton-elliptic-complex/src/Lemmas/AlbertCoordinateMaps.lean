import Lemmas.AlbertBlocks
namespace E6InstantonComplex
noncomputable section
abbrev AC := ℝ × ℝ × ℝ × Octonion × Octonion × Octonion
def packA (u : AC) : Albert := ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2.1,u.2.2.2.2.2⟩
def unpackA (A : Albert) : AC := (A.a,A.b,A.c,A.x,A.y,A.z)
@[simp] lemma pack_unpack (A : Albert) : packA (unpackA A) = A := rfl
@[simp] lemma unpack_pack (u : AC) : unpackA (packA u) = u := rfl
private lemma sum_gate (p : Prop) [Decidable p] (x y : ℝ) : (if p then x+y else 0) = (if p then x else 0) + (if p then y else 0) := by split <;> simp
lemma omul_addL (x y z : Octonion) : omul (x+y) z = omul x z + omul y z := by funext k; simp [omul, mul_add, add_mul, sum_gate, Finset.sum_add_distrib]
lemma omul_addR (x y z : Octonion) : omul x (y+z) = omul x y + omul x z := by funext k; simp [omul, mul_add, sum_gate, Finset.sum_add_distrib]
lemma omul_smulL (r : ℝ) (x y : Octonion) : omul (r • x) y = r • omul x y := by
  funext k; simp only [omul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; split <;> ring
lemma omul_smulR (r : ℝ) (x y : Octonion) : omul x (r • y) = r • omul x y := by
  funext k; simp only [omul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; split <;> ring
lemma oconj_add (x y : Octonion) : oconj (x+y) = oconj x + oconj y := by funext k; by_cases h : k = 0 <;> simp [oconj,h,add_comm]
lemma oconj_smul (r : ℝ) (x : Octonion) : oconj (r • x) = r • oconj x := by funext k; by_cases h : k = 0 <;> simp [oconj,h]
lemma odot_addL (x y z : Octonion) : odot (x+y) z = odot x z + odot y z := by simp [odot,add_mul,Finset.sum_add_distrib]
lemma odot_smulL (r : ℝ) (x y : Octonion) : odot (r • x) y = r * odot x y := by simp [odot,mul_assoc,Finset.mul_sum]
lemma jprod_add (u v : AC) (X : Albert) : unpackA (jmul (packA (u+v)) X) = unpackA (jmul (packA u) X) + unpackA (jmul (packA v) X) := by
  ext <;> simp [unpackA,packA,jmul,oconj_add,omul_addL,omul_addR,odot_addL] <;> ring
lemma jprod_smul (r : ℝ) (u : AC) (X : Albert) : unpackA (jmul (packA (r • u)) X) = r • unpackA (jmul (packA u) X) := by
  ext <;> simp [unpackA,packA,jmul,oconj_smul,omul_smulL,omul_smulR,odot_smulL] <;> ring
lemma jprod_comm (A B : Albert) : jmul A B = jmul B A := by
  have hd (x y : Octonion) : odot x y = odot y x := by simp [odot, mul_comm]
  cases A; cases B; simp only [jmul,Albert.mk.injEq]; refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first | (funext k; ring) | (simp only [hd, mul_comm])
def traceAC : AC →ₗ[ℝ] ℝ where
  toFun u := u.1 + u.2.1 + u.2.2.1
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring
def innerL (Y : Albert) : AC →ₗ[ℝ] ℝ where
  toFun u := jinner (packA u) Y
  map_add' x y := by change (1/2:ℝ) * traceAC (unpackA (jmul (packA (x+y)) Y)) = _; rw [jprod_add, map_add]; exact mul_add _ _ _
  map_smul' r x := by change (1/2:ℝ) * traceAC (unpackA (jmul (packA (r • x)) Y)) = _; rw [jprod_smul, map_smul]; change (1/2:ℝ) * (r * jtrace _) = r * ((1/2:ℝ)* jtrace _); ring
def prodL (X : Albert) : AC →ₗ[ℝ] AC where
  toFun u := unpackA (jmul (packA u) X)
  map_add' u v := jprod_add u v X
  map_smul' r u := jprod_smul r u X
def jordanMap : AC →ₗ[ℝ] Form 2 where
  toFun u := iJordanForm (packA u)
  map_add' u v := by ext t; let f (a b : Albert) := (innerL b).comp (prodL a); change (f _ _) (u+v) - (f _ _) (u+v) = ((f _ _) u - (f _ _) u) + ((f _ _) v - (f _ _) v); rw [map_add, map_add]; ring
  map_smul' r u := by ext t; let f (a b : Albert) := (innerL b).comp (prodL a); change (f _ _) (r • u) - (f _ _) (r • u) = r * ((f _ _) u - (f _ _) u); rw [map_smul, map_smul]; simp [mul_sub]
lemma jmul_one (A : Albert) : jmul A albertOne = A := by
  cases A; simp [jmul,albertOne,odot,omul,oconj]; refine ⟨?_,?_,?_⟩ <;> funext k <;> ring
lemma jinner_comm (A B : Albert) : jinner A B = jinner B A := by rw [jinner, jprod_comm, ← jinner]
lemma coord27_surj : Function.Surjective toAlbert27 := by
  intro A
  let u : Fin 27 → ℝ := fun i => if i.val = 0 then A.a / Real.sqrt 2 else if i.val = 1 then A.b / Real.sqrt 2 else if i.val = 2 then A.c / Real.sqrt 2 else if h : i.val < 11 then A.x ⟨i.val-3,by omega⟩ else if h : i.val < 19 then A.y ⟨i.val-11,by omega⟩ else A.z ⟨i.val-19,by omega⟩
  refine ⟨u, ?_⟩
  cases A; simp only [toAlbert27, u, Albert.mk.injEq]; refine ⟨?_,?_,?_,?_,?_,?_⟩
  any_goals (solve | norm_num; field_simp)
  all_goals funext i; split_ifs <;> first | omega | rfl | (congr 1; apply Fin.ext; simp)
end
end E6InstantonComplex
