import Lemmas.DerivRawReconstruction
namespace E6InstantonComplex
abbrev ZOct := Fin 8 → ℤ
structure ZAlbert where
  a : ℤ
  b : ℤ
  c : ℤ
  x : ZOct
  y : ZOct
  z : ZOct
def dzSign (i j : Fin 8) : ℤ := if (![0,106,198,172,30,116,216,178] i : ℕ).testBit j.val then -1 else 1
lemma dzFano (i j : Fin 8) : fanoMul i j = ((dzSign i j : ℝ),i ^^^ j) := by
  fin_cases i <;> fin_cases j <;> first | (change _ = ((↑(-1:ℤ):ℝ),_); norm_num [fanoMul]) | (change _ = ((↑(1:ℤ):ℝ),_); norm_num [fanoMul])
def dzM (x y : ZOct) (k : Fin 8) : ℤ := ∑ i, ∑ j, if i ^^^ j = k then dzSign i j * x i * y j else 0
def dzC (x : ZOct) (i : Fin 8) : ℤ := if i=0 then x 0 else -x i
def dzD (x y : ZOct) : ℤ := ∑ i, x i * y i
noncomputable def dzOct (x : ZOct) : Octonion := fun i => x i
lemma dzM_real (x y : ZOct) (k : Fin 8) : omul (dzOct x) (dzOct y) k = (dzM x y k : ℝ) := by
  simp only [omul,dzOct,dzM,dzFano,Int.cast_sum,apply_ite,Int.cast_zero,Int.cast_mul]
lemma dzC_real (x : ZOct) : oconj (dzOct x) = dzOct (dzC x) := by funext i; by_cases h : i=0 <;> simp [h,dzC,dzOct,oconj]
lemma dzD_real (x y : ZOct) : odot (dzOct x) (dzOct y) = (dzD x y : ℝ) := by simp [dzD,dzOct,odot]
noncomputable def dzReal (v : ZAlbert) : AC := (v.a,v.b,v.c,dzOct v.x,dzOct v.y,dzOct v.z)
def dzJordan (u v : ZAlbert) : ZAlbert where
  a := 2*(u.a*v.a + dzD u.z v.z + dzD u.y v.y)
  b := 2*(u.b*v.b + dzD u.z v.z + dzD u.x v.x)
  c := 2*(u.c*v.c + dzD u.y v.y + dzD u.x v.x)
  x i := dzM (dzC u.z) (dzC v.y) i + dzM (dzC v.z) (dzC u.y) i + (u.b+u.c)*v.x i + (v.b+v.c)*u.x i
  y i := dzM (dzC u.x) (dzC v.z) i + dzM (dzC v.x) (dzC u.z) i + (u.c+u.a)*v.y i + (v.c+v.a)*u.y i
  z i := dzM (dzC u.y) (dzC v.x) i + dzM (dzC v.y) (dzC u.x) i + (u.a+u.b)*v.z i + (v.a+v.b)*u.z i
lemma dzJordan_real (u v : ZAlbert) : (2:ℝ) • prodL (packA (dzReal u)) (dzReal v) = dzReal (dzJordan u v) := by
  rw [mulRep]; ext <;> simp [dzReal,packA,unpackA,jmul,dzJordan,dzC_real,dzM_real,dzD_real,dzOct]
def dzUnit (i : DIndex) : ZAlbert := let u : DIndex → ℤ := Pi.single i 1; ⟨u 0,u 1,u 2,fun j => u ⟨3+j.val,by omega⟩,fun j => u ⟨11+j.val,by omega⟩,fun j => u ⟨19+j.val,by omega⟩⟩
lemma dzUnit_real (i : DIndex) : rawDUnit i = dzReal (dzUnit i) := by
  ext <;> simp [rawDUnit,rawDMap,dzReal,dzOct,dzUnit,Pi.single_apply,apply_ite]
def dzRead (i : DIndex) (u : ZAlbert) : ℤ := if i=0 then u.a else if i=1 then u.b else if i=2 then u.c else if h : i.val<11 then u.x ⟨i.val-3,by omega⟩ else if h : i.val<19 then u.y ⟨i.val-11,by omega⟩ else u.z ⟨i.val-19,by omega⟩
lemma dzRead_real (i : DIndex) (u : ZAlbert) : dReadL i (dzReal u) = (dzRead i u : ℝ) := by change dRead i _ = _; unfold dRead dzRead; split_ifs <;> rfl
def dzMatrix (p : DPair) (r s : DIndex) : ℤ := dzRead r (dzJordan (dzUnit p.1) (dzJordan (dzUnit p.2) (dzUnit s))) - dzRead r (dzJordan (dzUnit p.2) (dzJordan (dzUnit p.1) (dzUnit s)))
private lemma dzTwice (u v w : ZAlbert) : (4:ℝ) • prodL (packA (dzReal u)) (prodL (packA (dzReal v)) (dzReal w)) = dzReal (dzJordan u (dzJordan v w)) := by
  rw [←dzJordan_real,←dzJordan_real,map_smul,smul_smul]; norm_num
lemma dzMatrix_real (p : DPair) (r s : DIndex) : dFourEntry p r s = (dzMatrix p r s : ℝ) := by
  simp only [dFourEntry,rawDOper,dOper,dzUnit_real,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,dzMatrix,Int.cast_sub]
  rw [mul_sub]; congr 1 <;> rw [←smul_eq_mul,←map_smul,dzTwice,dzRead_real]
end E6InstantonComplex
