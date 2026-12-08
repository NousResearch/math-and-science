import Lemmas.RankSlices
namespace E8E7Sp1InstantonComplex.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem pair_weight : ∀ g : G, (pairs g).all (fun p => wt p.1 + wt p.2.1 == gw g) = true := by decide +kernel
private theorem winv_wt : ∀ i : Fin 112, winv (wt i.val) = some i.val := by decide +kernel
private theorem winv_zero : winv 0 = none := by decide +kernel
theorem cubIds_iff (d e : Bool) (w : ℕ) (g : G) (a : ℕ) : (g,a) ∈ cubIds d e w ↔ a < 112 ∧ (e = false ∨ g.val < 133) ∧ (d = false ∨ a ≠ 0) ∧ gw g + wt a = w := by
  constructor
  · intro hm; obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hm
    split at hj <;> try contradiction
    obtain ⟨a',ha',hh⟩ := Option.bind_eq_some_iff.mp hj
    split at hh <;> try contradiction
    cases hh
    have hb : a < 112 := List.mem_range.mp (List.mem_of_find?_eq_some ha')
    have ht : wt a = w - gw g := beq_iff_eq.mp (List.find?_some (p:=fun i => wt i == w - gw g) ha')
    have hgw : gw g ≤ w := by by_contra! h; rw [Nat.sub_eq_zero_of_le h.le,winv_zero] at ha'; contradiction
    refine ⟨hb,?_,?_,by omega⟩ <;> cases e <;> cases d <;> simp_all
  · rintro ⟨ha,he,hd,rfl⟩
    apply List.mem_filterMap.mpr; refine ⟨g,List.mem_finRange _,?_⟩
    have hw : winv (gw g + wt a - gw g) = some a := by simpa using winv_wt ⟨a,ha⟩
    cases e <;> cases d <;> simp_all
end E8E7Sp1InstantonComplex.Replay
