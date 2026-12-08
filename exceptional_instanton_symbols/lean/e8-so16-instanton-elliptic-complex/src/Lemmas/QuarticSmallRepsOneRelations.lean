import Lemmas.QuarticSmallRepsOneCols
namespace E8So16InstantonComplex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private def coords (a b : Fin 128) : Fin 4 → Fin 128 := ![0,a,b,srLast a b]
private def raw (f : Fin 4 → Fin 128) (p : Fin 28) :=
  let pair := fun i j : Fin 4 => pairAltZ 0 (srV p) (f i) (f j)
  let q := fun i j : Fin 4 => quarticRelZ (srG p) (f i) (f j)
  pair 0 1 * q 2 3 - pair 0 2 * q 1 3 + pair 0 3 * q 1 2 + pair 1 2 * q 0 3 - pair 1 3 * q 0 2 + pair 2 3 * q 0 1
private def good (a b : Fin 128) : Prop := 0 < a ∧ a < b ∧ splitMask a &&& splitMask b = 0 ∧ b < srLast a b
private instance (a b) : Decidable (good a b) := by unfold good; infer_instance
private def batch (k : Fin 16) := ∀ j : Fin 8, ∀ b : Fin 128, let a : Fin 128 := ⟨8*k.val+j.val,by omega⟩; good a b → ∑ p, raw (coords a b) p = 0
private instance (k : Fin 16) : Decidable (batch k) := by unfold batch; infer_instance
private lemma sums0 (k : Fin 16) : batch k := by fin_cases k <;> decide +kernel
private lemma sums (a b : Fin 128) (hg : good a b) : ∑ p, raw (coords a b) p = 0 := by
  let k : Fin 16 := ⟨a.val/8,by omega⟩; let j : Fin 8 := ⟨a.val%8,by omega⟩
  have he : (⟨8*k.val+j.val,by omega⟩ : Fin 128) = a := Fin.ext (by dsimp [k,j]; omega)
  have h := sums0 k j b; exact (by simpa only [he] using h : good a b → ∑ p, raw (coords a b) p = 0) hg
lemma srOneRelation (r : QuarticRow false srOne) : ∑ p, quarticBlockZ false srOne r (srOneCol p) = 0 := by
  let f := r.val.val
  have hw (i : Fin 8) : qbit (f 0) i + qbit (f 1) i + qbit (f 2) i + qbit (f 3) i = 1 := by
    have H := r.2.2 i; change mass r.val i = 1 at H; simpa only [mass,Fin.sum_univ_four,qbit,f] using H
  by_cases hz : f 0 = 0
  · have hbits (i : Fin 8) : qbit (f 1) i + qbit (f 2) i + qbit (f 3) i = 1 := by have := hw i; rw [hz,(by decide +kernel : ∀ i : Fin 8, qbit 0 i = 0)] at this; omega
    obtain ⟨hl,hd⟩ := srLast_bits _ _ _ hbits
    have hf : f = coords (f 1) (f 2) := by funext j; fin_cases j <;> first | exact hz | exact hl | rfl
    have h1 := r.val.2 (by decide : (0:Fin 4)<1); have h2 := r.val.2 (by decide : (1:Fin 4)<2); have h3 := r.val.2 (by decide : (2:Fin 4)<3)
    change f 0 < f 1 at h1; rw [hz] at h1
    have hg : good (f 1) (f 2) := ⟨h1,h2,hd,hl ▸ h3⟩
    change ∑ p, raw f p = 0; exact (congrArg (fun u => ∑ p, raw u p) hf).trans (sums _ _ hg)
  · have hn (j : Fin 4) : f j ≠ 0 := by have hu : f 0 ≤ f j := r.val.2.monotone (Fin.zero_le _); intro z; rw [z] at hu; exact hz (le_antisymm hu (Fin.zero_le _))
    apply Finset.sum_eq_zero; intro p _; change quarticEntryZ r.val 0 (srV p) (srG p) = 0
    change ∀ j, r.val.val j ≠ 0 at hn; simp [quarticEntryZ,pairAltZ,axisDeltaZ,hn]
end E8So16InstantonComplex
