import Lemmas.QcGenerators
import Lemmas.QcOrbit
namespace E7Su8InstantonComplex
private def walk : ℕ → ℕ → Fin 8 → Fin 8
| 0,_,i => i
| f+1,k,i => if k ≤ 1 then i else walk f (k/2) (qcMove8 (k%2==1) i)
private def word (i j : Fin 8) := ([1,43685,132114,132130,132162,132226,1541,258,43685,1,43669,133156,133188,133252,1545,260,132114,43669,1,43605,135240,135304,1553,264,132130,133156,43605,1,43349,139408,1569,272,132162,133188,135240,43349,1,42325,1601,288,132226,133252,135304,139408,42325,1,1665,320,1541,1545,1553,1569,1601,1665,1,3,258,260,264,272,288,320,3,1] : List ℕ).getD (i.val*8+j.val) 1
private theorem word_ok : ∀ i j k, walk 18 (word i j) k = Equiv.swap i j k := by decide +kernel
private theorem stable (w : QcWeight) (n b : ℕ) : Module.finrank ℂ (qcBlock false (w ∘ walk n b)) = Module.finrank ℂ (qcBlock false w) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    by_cases h : b ≤ 1
    · have he : walk (n+1) b = id := by funext i; simp [walk,h]
      rw [he]; rfl
    · have he : walk (n+1) b = walk n (b/2) ∘ qcMove8 (b%2==1) := by funext i; simp [walk,h]
      rw [he]; exact (qc_generator_rank (b%2==1) (w ∘ walk n (b/2))).trans (ih _)
theorem qc_full_perm (π : Equiv.Perm (Fin 8)) (w : QcWeight) : Module.finrank ℂ (qcBlock false (w ∘ π)) = Module.finrank ℂ (qcBlock false w) := by
  have sw (a b : Fin 8) (v : QcWeight) : Module.finrank ℂ (qcBlock false (v ∘ Equiv.swap a b)) = Module.finrank ℂ (qcBlock false v) := by rw [←funext (word_ok a b)]; exact stable v _ _
  induction π using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap p a b hab ih => exact (sw a b (w ∘ p)).trans ih
private theorem reord {n} (f : Fin n → ℤ) (p : Equiv.Perm (Fin n)) : (List.ofFn (f ∘ p)).Perm (List.ofFn f) := by
  have H : ((List.finRange n).map p).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map p.injective) (List.nodup_finRange n)).mpr; intro i; simp [List.mem_map, p.surjective i]
  simpa only [List.ofFn_eq_map,List.map_map] using H.map f
lemma qc_sorted_rep {n} (f : Fin n → ℤ) : (List.ofFn f).mergeSort = List.ofFn (f ∘ Tuple.sort f) := by
  apply List.Perm.eq_of_pairwise' (r:= (· ≤ ·)) _ _ ((List.mergeSort_perm _ _).trans (reord _ _).symm)
  · simpa only [decide_eq_true_eq] using List.pairwise_mergeSort (le:=fun x y : ℤ => decide (x ≤ y)) (by simp; omega) (by simp; omega) (List.ofFn f)
  · exact List.pairwise_ofFn.mpr (fun _ _ h => Tuple.monotone_sort f h.le)
theorem qc_full_key_rank (w : QcWeight) : Module.finrank ℂ (qcBlock false w) = Module.finrank ℂ (qcBlock false (qcRep (qcKey false w))) := by
  have he : qcRep (qcKey false w) = w ∘ Tuple.sort w := by
    funext j; change ((List.ofFn w).mergeSort).getD j.val 0 = _; rw [qc_sorted_rep,List.getD_eq_getElem _ _ (by simpa using j.isLt),List.getElem_ofFn]
  rw [he]; exact (qc_full_perm _ _).symm
end E7Su8InstantonComplex
