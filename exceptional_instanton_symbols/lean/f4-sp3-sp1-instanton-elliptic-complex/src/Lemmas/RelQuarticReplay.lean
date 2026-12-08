import Lemmas.RelQuarticData
namespace F4Sp3Sp1InstantonComplex.RelQ
def invP (s : S) (i : U) : U := if s=1 then P s (P s i) else P s i
private theorem hInv : ∀ (s:S) (i:U), invP s (P s i) = i := by decide +kernel
private def coords (g:G) : List (U×U) := (C3Sparse.pairs g).flatMap (fun x => [x.1,x.1.swap])
private lemma absent (r : ZRows.Row (U × U)) (q : U × U) (h : ∀ p ∈ r, p.1 ≠ q) : ZRows.val r q = 0 := by
  induction r with
  | nil => rfl
  | cons p l ih => simp only [ZRows.val,List.map_cons,List.sum_cons,ite_eq_right (h p (by simp)),zero_add]; exact ih (fun q' hq => h q' (by simp [hq]))
private lemma skew_zero (g:G) (i j:U) (h : (i,j) ∉ coords g) : skew g i j = 0 := by
  have hh (p : (U×U)×ℤ) (hp : p ∈ C3Sparse.pairs g) : p.1 ≠ (i,j) ∧ p.1 ≠ (j,i) := by
    constructor <;> intro he <;> apply h <;> apply List.mem_flatMap.mpr <;> refine ⟨p,hp,?_⟩ <;> simp [he]
  unfold skew; split_ifs <;> simp [absent _ _ (fun p hp => (hh p hp).1),absent _ _ (fun p hp => (hh p hp).2)]
def entryOK (s:S) (g:G) (q : U×U) := decide (sign s q.1 * sign s q.2 * skew g (P s q.1) (P s q.2) = signG s g * skew (permG s g) q.1 q.2)
def test (s:S) (g:G) := (coords (permG s g) ++ (coords g).map (fun q => (invP s q.1,invP s q.2))).all (entryOK s g)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
theorem cert (s:S) (g:G) (i j:U) : sign s i * sign s j * skew g (P s i) (P s j) = signG s g * skew (permG s g) i j := by
  have replay (a : S) (b : G) : test a b = true := by fin_cases a <;> fin_cases b <;> decide +kernel
  have H := List.all_eq_true.mp (replay s g)
  by_cases h : (i,j) ∈ coords (permG s g)
  · exact of_decide_eq_true (H (i,j) (List.mem_append_left _ h))
  by_cases h' : (P s i,P s j) ∈ coords g
  · apply of_decide_eq_true (H (i,j) (List.mem_append_right _ (List.mem_map.mpr ⟨(P s i,P s j),h',by simp [hInv]⟩)))
  · simp [skew_zero _ _ _ h,skew_zero _ _ _ h']
end F4Sp3Sp1InstantonComplex.RelQ
