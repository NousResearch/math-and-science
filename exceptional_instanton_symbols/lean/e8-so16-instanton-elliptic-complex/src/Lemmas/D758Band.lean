import Lemmas.D758TagData
namespace E8So16InstantonComplex.D758
open RelLoss Sparse QuarticSparse
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option Elab.async false
private lemma ofList_ok (d : Dict) (k : Key) : (Std.TreeMap.ofList d.toList : Dict).getD k 0 = d.getD k 0 := by
  simp only [Std.TreeMap.getD_eq_getD_getElem?]; congr 1
  cases h : d[k]? with
  | some a => exact Std.TreeMap.getElem?_ofList_of_mem (by simp) Std.TreeMap.distinct_keys_toList (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h)
  | none => apply Std.TreeMap.getElem?_ofList_of_contains_eq_false; apply Bool.eq_false_iff.mpr; intro hk; have hm := List.contains_iff_mem.mp hk; obtain ⟨⟨j,a⟩,hp,rfl⟩ := List.mem_map.mp hm; have e := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp; rw [h] at e; contradiction
theorem fast_eq : fast = tag eqs := by
  apply Eq.trans _ v_eq; funext k; unfold fast v; rw [←tab_ok]; exact ofList_ok _ _
def band (g : Gen) := (runGen false w g).all (ok fast)
theorem compare (h : ∀ g, band g) : qRank false w ≤ qRank true w + 7 := by
  have c := RelLoss.cert_bound w free eqs (Bool.and_eq_true_iff.mpr ⟨good.2,List.all_eq_true.mpr (by intro x hx; obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hx; exact valid_of _ fast_eq _ (List.all_eq_true.mp (h g) x hg))⟩)
  rwa [good.1] at c
end E8So16InstantonComplex.D758
