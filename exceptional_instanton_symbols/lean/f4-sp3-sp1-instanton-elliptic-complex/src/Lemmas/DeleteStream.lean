import Lemmas.DeleteTripleRun
import Lemmas.SplitThreeCert
namespace F4Sp3Sp1InstantonComplex.DeleteRank
open ZRows FourElim
abbrev DTab := Std.TreeMap ℕ Row
def norm (r : Row) : Row := (C3Sparse.normalize r).filter (fun p => p.2 != 0)
def red (t : DTab) : ℕ → Row → DTab
  | 0,_ => t
  | _+1,[] => t
  | f+1,(k,v)::r => match t[k]? with
    | none => t.insert k ((k,v)::r)
    | some q => let u := q.head!.2; let g := (Int.gcd u v : ℤ); red t f (norm (ZRows.scale (u/g) ((k,v)::r) ++ ZRows.scale (-(v/g)) q))
def tab (d : Fin 28) : DTab := (fullRows d).foldl (fun t r => red t 100 (norm r)) ∅
private lemma filterZero (r : Row) (a : ℕ) : ZRows.val (r.filter (fun p => p.2 != 0)) a = ZRows.val r a := by
  induction r with
  | nil => rfl
  | cons p l ih => rcases p with ⟨k,v⟩; by_cases hp : v=0 <;> simp [hp,C3Sparse.valCons,ih]
private lemma norm_eval (r : Row) (a : ℕ) : ZRows.val (norm r) a = ZRows.val r a := (filterZero _ _).trans (C3Sparse.eval_normalize _ _)
private def fits (d : Fin 28) (r : Row) := FourElim.Mem (srcZ d) (ZRows.val r)
private def OK (d : Fin 28) (t : DTab) := ∀ (k : ℕ) (r : Row), t[k]? = some r → fits d r
private lemma normFits {d : Fin 28} {r : Row} (h : fits d r) : fits d (norm r) := by unfold fits at *; simpa only [funext (norm_eval r)] using h
private lemma redOK (d : Fin 28) (t : DTab) (ht : OK d t) (f : ℕ) (r : Row) (hr : fits d r) : OK d (red t f r) := by
  induction f generalizing r with
  | zero => exact ht
  | succ f ih =>
    cases r with
    | nil => exact ht
    | cons p r =>
      obtain ⟨k,v⟩ := p
      unfold red; split <;> rename_i h
      · intro j s hs; rw [Std.TreeMap.getElem?_insert] at hs; split at hs
        · cases hs; exact hr
        · exact ht j s hs
      · rename_i q
        apply ih; apply normFits
        have H := mlin hr (ht k q h) (q.head!.2/(Int.gcd q.head!.2 v : ℤ)) (-(v/(Int.gcd q.head!.2 v : ℤ)))
        unfold fits; convert H using 1; funext a
        rw [C3Sparse.valAppend,C3Sparse.val_scale',C3Sparse.val_scale']
private lemma tabOK (d : Fin 28) : OK d (tab d) := by
  have loop (rs : List Row) (h : ∀ r ∈ rs,fits d r) (t : DTab) (ht : OK d t) : OK d (rs.foldl (fun t r => red t 100 (norm r)) t) := by
    induction rs generalizing t with
    | nil => exact ht
    | cons r rs ih => apply ih (fun q hq => h q (by simp [hq])); exact redOK _ _ ht _ _ (normFits (h r (by simp)))
  apply loop
  · intro r hr; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr; exact generator (srcZ d) p
  · intro k r h; simp at h
private def good (t : DTab) := t.keys.all (fun k => ZRows.checkPivot t[k]! k id)
def test (d : Fin 28) := let t := tab d; decide (t.size = 620) && good t
set_option maxRecDepth 8192 in
theorem stream_lower (d : Fin 28) (h : test d = true) : 620 ≤ Module.finrank ℂ (C3a.map (erase d)) := by
  let t := tab d
  change (decide (t.size=620) && good t) = true at h
  obtain ⟨hs,hg⟩ := Bool.and_eq_true_iff.mp h
  have hlen : t.keys.length = 620 := Std.TreeMap.length_keys.trans (of_decide_eq_true hs)
  let p : Fin t.keys.length → ℕ := t.keys.get
  let w (i : Fin t.keys.length) := ZRows.val t[p i]!
  have hlt : t.keys.Pairwise (· < ·) := (Std.TreeMap.ordered_keys (t:=t)).imp fun h => Nat.compare_eq_lt.mp h
  have hc (i : Fin t.keys.length) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hg (p i) (t.keys.get_mem i))
  have hli := zPivotLI w p (fun i => of_decide_eq_true (hc i).1) (fun i j hij => C3Sparse.lower_zero _ _ _ (hc j).2 (List.pairwise_iff_get.mp hlt i j hij))
  have hle : ZRows.spanC w ≤ ZRows.spanC (srcZ d) := by
    apply ZRows.combinations_le; intro i; apply tabOK d (p i) t[p i]!; exact Std.TreeMap.getElem?_eq_some_getElem! (Std.TreeMap.mem_keys.mp (t.keys.get_mem i))
  have : Module.Finite ℂ (ZRows.spanC (srcZ d)) := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hh := Submodule.finrank_mono hle
  have hw := finrank_span_eq_card hli
  change Module.finrank ℂ (ZRows.spanC w) = _ at hw
  rw [Fintype.card_fin] at hw
  rw [deletion_run_eq]
  have H : ZRows.Certificate (srcZ d) (fullRank d) := by
    apply FourElim.transfer (w:=FourElim.family (fullRows d)) _ _ (FourElim.run_sound _ _ rfl)
    · rintro ⟨i,g⟩; apply FourElim.generator (FourElim.family (fullRows d)) ⟨_,List.mem_map_of_mem (by simp [keys3] : (i,g) ∈ keys3)⟩
    · rintro ⟨s,hs⟩; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs; exact FourElim.generator (srcZ d) p
  exact (hw.trans hlen) ▸ (sparse_echelon_sound H ▸ hh)
end F4Sp3Sp1InstantonComplex.DeleteRank
