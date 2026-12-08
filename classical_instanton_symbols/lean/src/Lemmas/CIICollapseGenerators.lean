import Lemmas.CIICollapseSpan
namespace CartanClassicalInstantonSymbols
open scoped Quaternion Matrix
open Matrix
inductive CiiGen (q : ℕ) where
  | left (k : Fin 3)
  | diag (i : Fin q) (k : Fin 3)
  | cross (i j : Fin q)
 deriving DecidableEq
private def qU {R : Type*} [CommRing R] (k : Fin 4) : Quaternion R := ⟨if k=0 then 1 else 0,if k=1 then 1 else 0,if k=2 then 1 else 0,if k=3 then 1 else 0⟩
private def qT {R : Type*} [CommRing R] (z : Quaternion R) (k : Fin 4) : R := ![z.re,z.imI,z.imJ,z.imK] k
def ciiIntGen {q : ℕ} (g : CiiGen q) (x y : Fin q × Fin 4) : ℤ := match g with
 | .left k => if x.1=y.1 then qT (qU k.succ * qU x.2) y.2 else 0
 | .diag i k => if x.1=i ∧ y.1=i then qT (qU x.2 * qU k.succ) y.2 else 0
 | .cross i j => (if x.1=i ∧ y.1=j ∧ x.2=y.2 then 1 else 0) - (if x.1=j ∧ y.1=i ∧ x.2=y.2 then 1 else 0)
private lemma take_mul (a b k : Fin 4) : qT (qU a * qU b) k = ((qT (R:=ℤ) (qU a * qU b) k : ℤ) : ℝ) := by fin_cases a <;> fin_cases b <;> fin_cases k <;> norm_num [qT,qU]
private lemma take_unit (a k : Fin 4) : qT (R:=ℝ) (qU a) k = if a=k then 1 else 0 := by fin_cases a <;> fin_cases k <;> norm_num [qT,qU]
private lemma take_zero (k : Fin 4) : qT (R:=ℝ) 0 k = 0 := by fin_cases k <;> rfl
private lemma take_neg (z : ℍ) (k : Fin 4) : qT (-z) k = -qT z k := by fin_cases k <;> rfl
private lemma pack_single {q : ℕ} (x : Fin q × Fin 4) : rowPack _ (Pi.single x 1) = Pi.single x.1 (qU x.2) := by
  obtain ⟨i,k⟩ := x; funext j
  by_cases h : j=i
  · subst j; apply Quaternion.ext <;> simp [rowPack,Pi.single_apply,qU,eq_comm]
  · apply Quaternion.ext <;> simp [rowPack,h]
private def params {q : ℕ} (g : CiiGen q) : ℍ × Matrix (Fin q) (Fin q) ℍ := match g with
 | .left k => (qU k.succ,0)
 | .diag i k => (0, fun r c => if r=i ∧ c=i then -(qU k.succ) else 0)
 | .cross i j => (0, fun r c => (if r=j ∧ c=i then 1 else 0) - (if r=i ∧ c=j then 1 else 0))
private lemma skewParams {q : ℕ} (g : CiiGen q) : star (params g).1 = -(params g).1 ∧ star (params g).2 = -(params g).2 := by
  have hu (k : Fin 3) : star (qU (R:=ℝ) k.succ) = -qU k.succ := by fin_cases k <;> apply Quaternion.ext <;> norm_num [qU]
  cases g with
  | left k => exact ⟨hu k,by simp [params]⟩
  | diag i k => refine ⟨by simp [params],Matrix.ext fun r c => ?_⟩; change star (if c=i ∧ r=i then -qU (R:=ℝ) k.succ else 0) = -(if r=i ∧ c=i then -qU k.succ else 0); by_cases h : r=i <;> by_cases t : c=i <;> simp [h,t,hu]
  | cross i j => refine ⟨by simp [params],Matrix.ext fun r c => ?_⟩; change star ((if c=j ∧ r=i then 1 else 0) - (if c=i ∧ r=j then 1 else 0) : ℍ) = -((if r=j ∧ c=i then 1 else 0) - (if r=i ∧ c=j then 1 else 0)); simp only [show (c=j ∧ r=i) ↔ (r=i ∧ c=j) from and_comm,show (c=i ∧ r=j) ↔ (r=j ∧ c=i) from and_comm]; split_ifs <;> simp
private lemma crossTable (p t : Prop) [Decidable p] [Decidable t] (a b : Fin 4) : qT (-(qU a * ((if t then (1:ℍ) else 0) - (if p then 1 else 0)))) b = (((if p ∧ a=b then (1:ℤ) else 0) - (if t ∧ a=b then 1 else 0) : ℤ) : ℝ) := by by_cases hp : p <;> by_cases ht : t <;> by_cases h : a=b <;> simp [hp,ht,h,take_zero,take_neg,take_unit]
private lemma table {q : ℕ} (g : CiiGen q) (x y : Fin q × Fin 4) : ciiAction (params g).1 (params g).2 (Pi.single x 1) y = (ciiIntGen g x y : ℝ) := by
  rw [ciiAction,pack_single,Matrix.single_vecMul]
  change qT _ y.2 = _
  cases g with
  | left k => by_cases h : x.1=y.1 <;> simp [params,ciiIntGen,h,eq_comm,take_mul,take_zero,Matrix.row,Pi.smul_apply]
  | diag i k => by_cases h : x.1=i ∧ y.1=i <;> simp [params,ciiIntGen,h,take_mul,take_zero,Matrix.row,Pi.smul_apply]
  | cross i j =>
    change qT ((0:ℍ) * _ - qU x.2 * ((if x.1=j ∧ y.1=i then (1:ℍ) else 0) - (if x.1=i ∧ y.1=j then (1:ℍ) else 0))) y.2 = _
    simpa only [ciiIntGen,← and_assoc,zero_mul,zero_sub] using crossTable (x.1=i ∧ y.1=j) (x.1=j ∧ y.1=i) x.2 y.2
private lemma antisym {q : ℕ} (g : CiiGen q) (x y : Fin q × Fin 4) : ciiIntGen g x y = -ciiIntGen g y x := by
  have hh : ∀ (t : Fin 3) (a b : Fin 4), qT (R:=ℤ) (qU t.succ * qU a) b = -qT (qU t.succ * qU b) a ∧ qT (R:=ℤ) (qU a * qU t.succ) b = -qT (qU b * qU t.succ) a := by decide
  cases g with
  | left k => by_cases he : x.1=y.1 <;> simp only [ciiIntGen,show (y.1=x.1) ↔ x.1=y.1 from eq_comm,he,ite_true,ite_false,neg_zero]; exact (hh k _ _).1
  | diag i k => by_cases he : x.1=i ∧ y.1=i <;> simp only [ciiIntGen,show (y.1=i ∧ x.1=i) ↔ (x.1=i ∧ y.1=i) from and_comm,he,ite_true,ite_false,neg_zero]; exact (hh k _ _).2
  | cross i j => simp only [ciiIntGen,show (y.2=x.2) ↔ x.2=y.2 from eq_comm,neg_sub,and_left_comm]
theorem cii_collapse_generators {q : ℕ} (g : CiiGen q) : ∃ w ∈ K_CII1 q, ∀ x y, w ![Pi.single x 1,Pi.single y 1] = (ciiIntGen g x y : ℝ) := by
  let T := ciiActionL (params g).1 (params g).2
  let F := LinearMap.mk₂ ℝ (fun x y => dotProduct (T x) y) (by simp [map_add,add_dotProduct]) (by simp [map_smul,smul_dotProduct]) (by simp [dotProduct_add]) (by simp [dotProduct_smul])
  have he : F = -F.flip := by
    apply (Pi.basisFun ℝ _).ext; intro i; apply (Pi.basisFun ℝ _).ext; intro j
    simp only [Pi.basisFun_apply,LinearMap.neg_apply,LinearMap.flip_apply, F,LinearMap.mk₂_apply,dotProduct_single_one]
    change ciiAction _ _ _ _ = -ciiAction _ _ _ _
    rw [table,table,antisym g i j,Int.cast_neg]
  have hs (x y) : dotProduct (T x) y = -dotProduct x (T y) := by simpa [F,dotProduct_comm x] using DFunLike.congr_fun (DFunLike.congr_fun he x) y
  refine ⟨twoFormOfSkew T hs,(cii_mem_iff_action _).2 ⟨_,_,(skewParams g).1,(skewParams g).2,fun _ _ => rfl⟩,?_⟩
  intro x y; change dotProduct (T (Pi.single x 1)) (Pi.single y 1) = _; rw [dotProduct_single_one]; exact table g x y
end CartanClassicalInstantonSymbols
