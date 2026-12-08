import Lemmas.TraceAxisEntries
namespace E6InstantonComplex
open scoped TensorProduct
abbrev TFPos := TFIndex × TFIndex
def tfMate (i : TFIndex) : TFIndex := if h : i.val < 27 then ⟨i.val+27,by omega⟩ else ⟨i.val-27,by omega⟩
def tfSign (i : TFIndex) : ℤ := if i.val<27 then 1 else -1
def tfJE (i k : TFIndex) : ℤ := if tfMate i=k then tfSign i else 0
private lemma sev (i k : TFIndex) : eVec i k = if k.val=i.val then 1 else 0 := by simp [eVec,Fin.ext_iff]
private lemma tfRaw_ev (i k : TFIndex) : (traceJraw (eVec i)) k = (tfJE i k : ℝ) := by
  change (if h : k.val<27 then -eVec i ⟨27+k.val,by omega⟩ else eVec i ⟨k.val-27,by omega⟩) = _
  unfold tfJE tfMate tfSign; split_ifs <;> simp only [sev] <;> split_ifs <;> simp_all only [Fin.ext_iff,Int.cast_one,Int.cast_neg,Int.cast_zero] <;> first | omega | norm_num
private lemma tfVecInner (w : V) (i : TFIndex) : inner ℝ w (eVec i) = w i := by
  change inner ℝ w (EuclideanSpace.single i 1) = _; simp [EuclideanSpace.inner_single_right]
private lemma tfRawAdj (i : TFIndex) : traceJraw.adjoint (eVec i) = -traceJraw (eVec i) := by
  ext k
  rw [←tfVecInner,LinearMap.adjoint_inner_left,real_inner_comm (traceJraw _),tfVecInner]; change _ = -(traceJraw (eVec i) k)
  rw [tfRaw_ev,tfRaw_ev,(by decide +kernel : ∀ i k : TFIndex, tfJE k i = -tfJE i k) i k,Int.cast_neg]
lemma tfJ_ev (i : TFIndex) : traceJ (eVec i) = (tfSign i : ℝ) • eVec (tfMate i) := by
  rw [traceJ,LinearMap.smul_apply,LinearMap.sub_apply,tfRawAdj,sub_neg_eq_add]
  ext k; change 1/2*((traceJraw (eVec i)) k + (traceJraw (eVec i)) k) = (tfSign i : ℝ) * eVec (tfMate i) k
  rw [tfRaw_ev,sev]; unfold tfJE; split_ifs <;> simp_all [Fin.ext_iff]; ring
lemma tfLeftJ (a b : TFIndex) : traceLeftJ (traceAxis a b) = (tfSign a : ℝ) • traceAxis (tfMate a) b := by rw [traceLeftJ,traceAxis,TensorProduct.map_tmul,tfJ_ev,LinearMap.id_apply,←TensorProduct.smul_tmul']; rfl
lemma tfBothJ (a b : TFIndex) : (TensorProduct.map traceJ traceJOne) (traceAxis a b) = ((tfSign a * tfSign b : ℤ) : ℝ) • traceAxis (tfMate a) (tfMate b) := by
  have h : traceJOne (traceOne (eVec b)) = (tfSign b : ℝ) • traceOne (eVec (tfMate b)) := by
    change traceOne (traceJ (traceOne.symm (traceOne (eVec b)))) = _; rw [traceOne.symm_apply_apply,tfJ_ev,map_smul]
  rw [traceAxis,TensorProduct.map_tmul,tfJ_ev,h,←TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul,Int.cast_mul]; rfl
private lemma tfVecDelta (a i : TFIndex) : inner ℝ (eVec a) (eVec i) = if i=a then 1 else 0 := by rw [tfVecInner,sev]; simp [Fin.ext_iff]
lemma tfAxDelta (a b i j : TFIndex) : inner ℝ (traceAxis a b) (traceAxis i j) = if i=a ∧ j=b then 1 else 0 := by
  rw [traceAxis,traceAxis,TensorProduct.inner_tmul,traceOne.inner_map_map,tfVecDelta,tfVecDelta]; split_ifs <;> simp_all
noncomputable def tfON := (EuclideanSpace.basisFun TFIndex ℝ).tensorProduct ((EuclideanSpace.basisFun TFIndex ℝ).map traceOne)
lemma tfON_ax (p : TFPos) : tfON p = traceAxis p.1 p.2 := by rcases p with ⟨a,b⟩; simp [tfON,traceAxis,EuclideanSpace.basisFun_apply,eVec]
end E6InstantonComplex
