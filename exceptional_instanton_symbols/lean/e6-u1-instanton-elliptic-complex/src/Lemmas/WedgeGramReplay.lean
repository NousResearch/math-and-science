import Lemmas.WedgeGramSupport
import Lemmas.TraceGramCertificate
import Mathlib.Data.List.NodupEquivFin
namespace E6InstantonComplex
set_option maxRecDepth 8000
def wgLabels := List.ofFn (fun k : Fin 79 => tfLabelAt k.val)
def wgItems (g : WGGrade) := ((List.finRange 54).product wgLabels).filter (fun u => decide (wgGrade u = g))
private lemma labsND : wgLabels.Nodup := by decide +kernel
private lemma labsAll : ∀ l : TFLabel, l ∈ wgLabels := by decide +kernel
private lemma itemsND (g : WGGrade) : (wgItems g).Nodup := List.Nodup.filter _ (List.Nodup.product (List.nodup_finRange _) labsND)
private lemma memItems (g : WGGrade) (u : WGLabel) : u ∈ wgItems g ↔ wgGrade u = g := by rcases u with ⟨i,k⟩; simp [wgItems,labsAll]
def wgEnum (g : WGGrade) : Fin (wgItems g).length ≃ WGFiber g := (List.Nodup.getEquiv (wgItems g) (itemsND g)).trans (Equiv.subtypeEquivRight (memItems g))
abbrev WGArray (n : ℕ) := Vector (Vector ℤ n) n
def wgPack {n} (f : Fin n → Fin n → ℤ) : WGArray n := Vector.ofFn (fun i => Vector.ofFn (f i))
def wgRead {n} (a : WGArray n) : Matrix (Fin n) (Fin n) ℤ := Matrix.of (fun i j => (a.get i).get j)
@[simp] lemma wgRead_pack {n} (f : Fin n → Fin n → ℤ) (i j) : wgRead (wgPack f) i j = f i j := by simp [wgRead,wgPack]
def wgArrMul {n} (a b : WGArray n) : WGArray n := wgPack fun i j => (List.ofFn (fun k => wgRead a i k * wgRead b k j)).sum
def wgArrFactor {n} (a : WGArray n) (s t : ℤ) : WGArray n := wgPack fun i j => s * wgRead a i j - (if i=j then t else 0)
def wgArrP {n} (m : WGArray n) := wgArrMul m (wgArrMul (wgArrMul (wgArrFactor m 6 (5*3456)) (wgArrFactor m 27 (29*3456))) (wgArrFactor m 3 (5*3456)))
lemma wgRead_mul {n} (a b : WGArray n) : wgRead (wgArrMul a b) = wgRead a * wgRead b := by ext i j; simp [wgArrMul,List.sum_ofFn,Matrix.mul_apply]
lemma wgRead_factor {n} (a : WGArray n) (s t : ℤ) : wgRead (wgArrFactor a s t) = s • wgRead a - t • 1 := by
  ext i j; rw [wgArrFactor,wgRead_pack]; change _ = s • (wgRead a i j) - t • ((1 : Matrix (Fin n) (Fin n) ℤ) i j); simp only [Matrix.one_apply,zsmul_eq_mul]; by_cases h : i=j <;> simp [h]
lemma wgRead_p {n} (a : WGArray n) : wgRead (wgArrP a) = wgIP (wgRead a) := by simp only [wgArrP,wgRead_mul,wgRead_factor,wgIP]
def wgAllZero {n} (a : WGArray n) := a.toList.all (fun r => r.toList.all (· == (0:ℤ)))
lemma wgZero_sound {n} (a : WGArray n) (h : wgAllZero a = true) : wgRead a = 0 := by
  ext i j; have hi := List.all_eq_true.mp h (a.get i) (Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt)); have hj := List.all_eq_true.mp hi ((a.get i).get j) (Vector.mem_toList_iff.mpr (Vector.getElem_mem j.isLt)); exact beq_iff_eq.mp hj
def wgLiteral (g : WGGrade) : WGArray (wgItems g).length := wgPack fun i j => wgMatrixInt ((wgItems g).get i) ((wgItems g).get j)
def wgReplay (g : WGGrade) := wgAllZero (wgArrP (wgLiteral g))
attribute [local irreducible] wgItems wgIP wgRead wgGrade
set_option maxHeartbeats 600000 in
theorem wgReplay_sound (g : WGGrade) (h : wgReplay g = true) : wgIP (wgBlock g) = 0 := by
  let R := Matrix.reindexRingEquiv ℤ (wgEnum g).symm
  have hm : R (wgBlock g) = wgRead (wgLiteral g) := by ext i j; rw [wgLiteral,wgRead_pack]; rfl
  have hz := wgZero_sound _ h
  rw [wgRead_p] at hz
  apply R.injective
  change R.toRingHom (wgIP (wgBlock g)) = R.toRingHom 0
  have hm' : R.toRingHom (wgBlock g) = wgRead (wgLiteral g) := hm
  unfold wgIP at hz ⊢; simp only [map_mul,map_sub,map_one,map_zsmul,map_zero,hm']; exact hz
end E6InstantonComplex
