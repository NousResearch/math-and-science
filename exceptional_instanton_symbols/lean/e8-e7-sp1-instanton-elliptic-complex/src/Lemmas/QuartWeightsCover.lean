import Lemmas.QuartWeightsCells
namespace E8E7Sp1InstantonComplex.QuartWeights
open QuartSym QuarticDictionary Replay
lemma key_inj {v w : List D} (h : v.length=9) (k : w.length=9) (e : key v = key w) : v=w := by
  have p := encodeW_inj e; apply List.ext_getElem (h.trans k.symm); intro i hi hj
  simpa only [prof,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using congrFun p (⟨i,by omega⟩ : Fin 9)
lemma parts_inj {a b c e : List D} {t u : D} (h : a.length=b.length) (k : c.length=e.length) (n : a.length+c.length=8) (eq : key (a++c++[t]) = key (b++e++[u])) : a=b ∧ c=e ∧ t=u := by
  have hh := key_inj (v:=a++c++[t]) (w:=b++e++[u]) (by simp; omega) (by simp; omega) eq
  rw [List.append_assoc,List.append_assoc] at hh
  obtain ⟨ab,hc⟩ := List.append_inj hh h; obtain ⟨ce,tu⟩ := List.append_inj hc k; exact ⟨ab,ce,by simpa using tu⟩
lemma mem_cell {r : Cell} {w : Nat} : w ∈ cellKeys r ↔ ∃ a c : List D, a.Perm r.1 ∧ c.Perm r.2.1 ∧ key (a++c++[r.2.2])=w := by simp [cellKeys,orders_spec]
lemma cell_nodup (r : Cell) (hn : r.1.length+r.2.1.length=8) : (cellKeys r).Nodup := by
  apply List.nodup_flatMap.mpr; constructor
  · intro a ha; have al := ((orders_spec _ _ _ rfl).mp ha).length_eq
    apply List.Nodup.map_on _ (orders_nodup ..); intro c hc e he hh
    have cl := ((orders_spec _ _ _ rfl).mp hc).length_eq; have el := ((orders_spec _ _ _ rfl).mp he).length_eq
    exact (parts_inj rfl (cl.trans el.symm) (by omega) hh).2.1
  · apply (orders_nodup ..).imp_of_mem; intro a b ha hb h
    apply List.disjoint_left.mpr; rintro _ hw hv; obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw; obtain ⟨e,he,hh⟩ := List.mem_map.mp hv
    have al := ((orders_spec _ _ _ rfl).mp ha).length_eq; have bl := ((orders_spec _ _ _ rfl).mp hb).length_eq
    have cl := ((orders_spec _ _ _ rfl).mp hc).length_eq; have el := ((orders_spec _ _ _ rfl).mp he).length_eq
    exact h (parts_inj (bl.trans al.symm) (el.trans cl.symm) (by omega) hh).1.symm
def normalCell (n : Nat) (r : Cell) := r.1.length=n ∧ r.1.length+r.2.1.length=8 ∧ r.1.Pairwise (· ≥ ·) ∧ r.2.1.Pairwise (· ≥ ·)
lemma separate {n} {r s : Cell} (hr : normalCell n r) (hs : normalCell n s) (h : r ≠ s) : (cellKeys r).Disjoint (cellKeys s) := by
  apply List.disjoint_left.mpr; rintro _ hw hv
  obtain ⟨a,c,ha,hc,rfl⟩ := mem_cell.mp hw; obtain ⟨b,e,hb,he,hh⟩ := mem_cell.mp hv
  obtain ⟨r1,r2,ra,rb⟩ := hr; obtain ⟨s1,s2,sa,sb⟩ := hs
  have al := ha.length_eq; have bl := hb.length_eq; have cl := hc.length_eq; have el := he.length_eq
  obtain ⟨ab,ce,tu⟩ := parts_inj (by omega) (by omega) (by omega) hh; subst b; subst e
  have h1 := List.Perm.eq_of_pairwise' ra sa (ha.symm.trans hb); have h2 := List.Perm.eq_of_pairwise' rb sb (hc.symm.trans he)
  exact h (Prod.ext h1 (Prod.ext h2 tu.symm))
theorem sum_of_cover (d : Bool) (R : List Cell) (n : Nat) (hd : R.Nodup) (hn : ∀ r ∈ R, normalCell n r) (hg : ∀ r ∈ R, good d r) (hc : ∀ (g : G) (a b : Nat), a < b → b < 112 → (d=false ∨ a≠0) → gw g + wt a + wt b ∈ R.flatMap cellKeys) : idealDim false 4 d = (R.map (fun r => cellWeight r * blockRank d (cellRep r))).sum := by
  have nod : (R.flatMap cellKeys).Nodup := List.nodup_flatMap.mpr ⟨fun r hr => cell_nodup r (hn r hr).2.1,hd.imp_of_mem (fun hx hy h => separate (hn _ hx) (hn _ hy) h)⟩
  rw [ideal4_fast,space4_of_cover d _ hc,quartic_block_sum _ _ nod]; change (((R.flatMap cellKeys).map (blockRank d)).sum) = _
  rw [sum_flat]; apply congrArg List.sum; apply List.map_congr_left; exact fun r hr => cell_sum d r (hg r hr)
end E8E7Sp1InstantonComplex.QuartWeights
