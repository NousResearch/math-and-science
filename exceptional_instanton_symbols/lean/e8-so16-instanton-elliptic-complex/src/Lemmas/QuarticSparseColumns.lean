import Lemmas.QuarticBlocks
import Lemmas.AxisSparseMatrix
namespace E8So16InstantonComplex.QuarticSparse
open private decode from Lemmas.XorCoordinates
abbrev Ax := Fin 128
abbrev Gen := Fin 120
def fastMask (a : Ax) : ℕ := let t := a.val%64; let m := 2*t + (BitVec.ofNat 8 t).cpop.toNat%2; if a.val<64 then m else m ^^^ 255
private theorem fastOK : ∀ a : Ax, fastMask a = splitMask a := by decide +kernel
def bit (a : Ax) (i : Fin 8) := (fastMask a >>> i.val) % 2
lemma bit_eq (a i) : bit a i = qbit a i := by simp [bit,qbit,fastOK]
def pack (f : Fin 8 → ℕ) := f 0 + 2*f 1 + 4*f 2 + 8*f 3 + 16*f 4 + 32*f 5 + 64*f 6 + 128*f 7
lemma pack_bits : ∀ a : Ax, pack (bit a) = splitMask a := by decide +kernel
def need (w : Weight 4) (g : Gen) (i : Fin 8) := (w i).val - (quarticRelMass g i).val
def feasible (w : Weight 4) (g : Gen) := ∀ i, (quarticRelMass g i).val ≤ (w i).val ∧ need w g i ≤ 2
instance (w g) : Decidable (feasible w g) := by unfold feasible; infer_instance
def partner (w : Weight 4) (g : Gen) (a : Ax) := unmask (pack fun i => need w g i - bit a i)
def localCol (w : Weight 4) (g : Gen) (a : Ax) : Option (QuarticFiber w) :=
  let b := partner w g a
  if h : a < b then
    let c : QuarticColumn := (⟨(a,b),h⟩,g)
    if e : ∀ i, bit a i + bit b i + (quarticRelMass g i).val = (w i).val then some ⟨c,funext fun i => Fin.ext (by simpa only [c,quarticColWeight,bit_eq] using e i)⟩ else none
  else none
def cols (w : Weight 4) := (List.finRange 120).flatMap fun g => if feasible w g then (List.finRange 128).filterMap (localCol w g) else []
lemma col_mem {w} (c : QuarticFiber w) : c ∈ cols w := by
  obtain ⟨⟨⟨⟨a,b⟩,hab⟩,g⟩,hw⟩ := c
  have h (i) : bit a i + bit b i + (quarticRelMass g i).val = (w i).val := by simpa only [quarticColWeight,bit_eq] using congrArg Fin.val (congrFun hw i)
  have hf : feasible w g := by intro i; have hu : bit a i < 2 := Nat.mod_lt _ (by decide); have hv : bit b i < 2 := Nat.mod_lt _ (by decide); have := h i; unfold need; omega
  have he : partner w g a = b := by
    have hb (i) : need w g i - bit a i = bit b i := by have := h i; unfold need; omega
    unfold partner; simp only [hb,pack_bits,decode]
  apply List.mem_flatMap.mpr; refine ⟨g,List.mem_finRange _,?_⟩
  rw [ite_eq_left hf]; apply List.mem_filterMap.mpr; refine ⟨a,List.mem_finRange _,?_⟩
  simp [localCol,he,hab,h]
theorem col_cover (w : Weight 4) : Function.Surjective (cols w).get := fun c => List.mem_iff_get.mp (col_mem c)
end E8So16InstantonComplex.QuarticSparse
