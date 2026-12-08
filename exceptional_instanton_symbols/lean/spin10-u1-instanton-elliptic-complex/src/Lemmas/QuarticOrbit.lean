import Lemmas.WalshWeights
namespace Spin10InstantonComplex
namespace QOrbit
abbrev Op := Fin 6
def bitSwap (p b : ℕ) := if b.testBit p = b.testBit (p+1) then b else b ^^^ (3 <<< p)
def slot (o : Op) (a : Fin 32) : Fin 32 := if o.val < 4 then ⟨(16*(a.val/16)+bitSwap o.val (evenBit5 ⟨a.val%16,by omega⟩)/2)%32,by omega⟩ else a ^^^ (if o.val = 4 then 1 else 16)
def sgn (o : Op) (a : Fin 32) : ℤ := let b := evenBit5 ⟨a.val%16,by omega⟩; if o.val < 4 && b.testBit o.val && b.testBit (o.val+1) then -1 else 1
def idx (o : Op) (off : Bool) (a : Fin 10) : Fin 10 := let i := a.val/2; let t := a.val%2; let j := if o.val < 4 then if i=o.val then i+1 else if i=o.val+1 then i-1 else i else i; let u := if off && decide (4 ≤ o.val ∧ (o.val = 5 ∨ i < 2)) then 1-t else t; ⟨(2*j+u)%10,by omega⟩
def gen (o : Op) (g : WG) : WG := match g with
 | none => none
 | some p => let a := idx o (wOff g) p.val.1; let b := idx o (wOff g) p.val.2; if h : a < b then some ⟨(a,b),h⟩ else if h : b < a then some ⟨(b,a),h⟩ else none
def val (g : WG) (c : Fin 32) : ℤ := if c.val < 16 then -(wCoeff g (delMate g c)) else wCoeff g c
def entry (g : WG) (r c : Fin 32) : ℤ := if r = delMate g c then val g c else 0
def gs (o : Op) (g : WG) : ℤ := if (match g with | none => o.val == 5 | some p => let i := p.val.1.val/2; let j := p.val.2.val/2; if o.val < 4 then decide (i = o.val ∧ j = i+1) else if o.val = 4 then decide (j < 2 ∨ i = 1) else decide (i = j)) then -1 else 1
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000
private theorem slot_spec : ∀ (o : Op) (a : Fin 32), slot o (slot o a) = a ∧ sgn o (slot o a) = sgn o a ∧ sgn o a * sgn o a = 1 := by decide +kernel
private theorem gen_spec : ∀ (o : Op) (g : WG), gen o (gen o g) = g ∧ gs o g ≠ 0 := by decide +kernel
private theorem equiv_cert : ∀ (o : Op) (g : WG) (c : Fin 32), delMate (gen o g) (slot o c) = slot o (delMate g c) ∧ sgn o (delMate g c) * sgn o c * val (gen o g) (slot o c) = gs o g * val g c := by intro o; fin_cases o <;> decide +kernel
private theorem skew_cert : ∀ (g : WG) (c : Fin 32), val g (delMate g c) = -val g c := by decide +kernel
private theorem entry_skew (g : WG) (r c : Fin 32) : entry g c r = -entry g r c := by
 have h : c = delMate g r ↔ r = delMate g c := by constructor <;> intro H <;> subst_vars <;> simp only [(delMate_props _ _).1]
 simp only [entry,h]; split_ifs with he
 · subst r; exact skew_cert g c
 · simp
private theorem entry_base (g : WG) (t : IncTuple 2) : entry g (t.val 0) (t.val 1) = wBaseZ g t := by
 let r := t.val 0; let c := t.val 1
 have hrc : r < c := t.2 (by decide : (0 : Fin 2)<1)
 by_cases h : c.val < 16
 · have hm := (delMate_props g c).2.2.2.2 h
   have hn : r ≠ delMate g c := by intro e; have := congrArg Fin.val e; change r.val < c.val at hrc; omega
   change (if r = delMate g c then _ else 0) = if wAt g r c then _ else 0
   rw [ite_eq_right hn,ite_eq_right (fun hw => (not_le_of_gt h) hw.1)]
 · change (if r = delMate g c then val g c else 0) = if wAt g r c then _ else 0
   simp only [delMate,val,wAt,ite_eq_right h,not_lt.mp h,true_and]; rfl
private theorem alt_entry (g : WG) (r c : Fin 32) : tupleAlt 2 (wColumn g) ![axis r,axis c] = (entry g r c : ℂ) := by
 have hlt (u v : Fin 32) (h : u < v) : tupleAlt 2 (wColumn g) ![axis u,axis v] = (entry g u v : ℂ) := by
   let t := delPair u v h
   have e : ![axis u,axis v] = (fun j => axis (t.val j)) := by funext j; fin_cases j <;> rfl
   rw [e,tupleAlt_eval]; exact congrArg (fun z : ℤ => (z:ℂ)) (entry_base g t).symm
 rcases lt_trichotomy r c with h|rfl|h
 · exact hlt _ _ h
 · rw [(tupleAlt 2 (wColumn g)).map_eq_zero_of_eq _ (i:=0) (j:=1) rfl (by decide)]; simp [entry,Ne.symm (delMate_props g r).2.2.1]
 · have e : ![axis r,axis c] = ![axis c,axis r] ∘ Equiv.swap (0 : Fin 2) 1 := by funext j; fin_cases j <;> simp
   rw [e,AlternatingMap.map_swap _ _ (by decide),hlt _ _ h,entry_skew g c r,Int.cast_neg]
private theorem entry_op (o : Op) (g : WG) (r c : Fin 32) : sgn o r * sgn o c * entry (gen o g) (slot o r) (slot o c) = gs o g * entry g r c := by
 have hi : Function.Injective (slot o) := Function.LeftInverse.injective (fun a => (slot_spec o a).1)
 simp only [entry,(equiv_cert o g c).1,hi.eq_iff]; split_ifs with h
 · subst r; exact (equiv_cert o g c).2
 · simp
noncomputable section
def changeV (o : Op) : CV ≃ₗ[ℂ] CV where
 toFun f a := (sgn o a : ℂ) * f (slot o a)
 invFun f a := (sgn o a : ℂ) * f (slot o a)
 left_inv f := by funext a; simp only [(slot_spec o a).1,(slot_spec o a).2.1,← mul_assoc,← Int.cast_mul,(slot_spec o a).2.2,Int.cast_one,one_mul]
 right_inv f := by funext a; simp only [(slot_spec o a).1,(slot_spec o a).2.1,← mul_assoc,← Int.cast_mul,(slot_spec o a).2.2,Int.cast_one,one_mul]
 map_add' _ _ := by ext; simp [mul_add]
 map_smul' _ _ := by ext; simp [mul_left_comm]
private theorem axis_eq (o : Op) (i : Fin 32) : changeV o (axis i) = (sgn o i : ℂ) • axis (slot o i) := by
 funext a
 have he : slot o a = i ↔ a = slot o i := by constructor <;> rintro rfl <;> rw [(slot_spec _ _).1]
 change (sgn o a : ℂ) * axis i (slot o a) = (sgn o i : ℂ) * axis (slot o i) a
 by_cases h : a = slot o i
 · subst a; simp [axis,(slot_spec _ _).1,(slot_spec _ _).2.1]
 · simp [axis,h,he]
private theorem cov_axis (o : Op) (i : Fin 32) : covPull (changeV o) (axis i) = (sgn o i : ℂ) • axis (slot o i) := by
 funext j; change evalCov (axis i) (changeV o (axis j)) = _
 rw [axis_eq,map_smul,evalCov_axis]; exact congrFun (axis_eq o i) j
private theorem pull_base (o : Op) (g : WG) : tuplePull (changeV o) 2 (wColumn (gen o g)) = (gs o g : ℂ) • wColumn g := by
 funext t; rw [← tupleAlt_eval 2 (tuplePull _ _ _) t]
 simp only [tuplePull,LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
 let r := t.val 0; let c := t.val 1
 change tupleAlt 2 (wColumn (gen o g)) (fun j => changeV o (axis (t.val j))) = (gs o g : ℂ) * wBaseZ g t
 have h : (fun j => changeV o (axis (t.val j))) = fun j => (sgn o (t.val j) : ℂ) • (![axis (slot o r),axis (slot o c)] : Fin 2 → CV) j := by funext j; fin_cases j <;> exact axis_eq _ _
 rw [h,AlternatingMap.map_smul_univ,Fin.prod_univ_two,alt_entry,← entry_base,smul_eq_mul]
 exact_mod_cast entry_op o g r c
def tailOp (o : Op) : (n : ℕ) → tailIdx n → tailIdx n
 | 0,g => gen o g
 | n+1,(a,g) => (slot o a,tailOp o n g)
private theorem pull_tail (o : Op) (n : ℕ) (g : tailIdx n) : ∃ c : ℂ, c ≠ 0 ∧ tuplePull (changeV o) (n+2) (wTailC n g) = c • wTailC n (tailOp o n g) := by
 induction n with
 | zero =>
   refine ⟨(gs o (gen o g) : ℂ),by exact_mod_cast (gen_spec o (gen o g)).2,?_⟩
   change tuplePull _ 2 (wColumn g) = _ • wColumn (gen o g)
   simpa only [(gen_spec o g).1] using pull_base o (gen o g)
 | succ n ih =>
   rcases g with ⟨a,g⟩; obtain ⟨c,hc,he⟩ := ih g
   have hsn : (sgn o a : ℂ) ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
   refine ⟨(sgn o a : ℂ)*c,mul_ne_zero hsn hc,?_⟩
   have we (i : Fin 32) (j : tailIdx n) : wTailC (n+1) (i,j) = cwedge (n+2) (axis i) (wTailC n j) := funext (wedgeZ_cast (n+2) i (walshZ n j))
   change tuplePull _ _ (wTailC (n+1) (a,g)) = _ • wTailC (n+1) (slot o a,tailOp o n g)
   rw [we,we,tuplePull_cwedge,cov_axis,he,map_smul]
   change c • (cwedgeFirst _ _ (_ • _)) = _
   rw [map_smul,smul_smul,mul_comm]; rfl
private theorem tail_inv (o : Op) (n : ℕ) (g : tailIdx n) : tailOp o n (tailOp o n g) = g := by
 induction n with
 | zero => exact (gen_spec o g).1
 | succ n ih => rcases g with ⟨a,g⟩; exact Prod.ext (slot_spec o a).1 (ih g)
def space (n : ℕ) (S : Set (tailIdx n)) := Submodule.span ℂ (wTailC n '' S)
private theorem space_map (o : Op) (n : ℕ) (S : Set (tailIdx n)) : (space n S).map (tuplePull (changeV o) (n+2)).toLinearMap = space n (tailOp o n '' S) := by
 let E := tuplePull (changeV o) (n+2)
 rw [space,Submodule.map_span]; apply le_antisymm
 · apply Submodule.span_le.mpr; rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
   obtain ⟨c,_,he⟩ := pull_tail o n g
   change E (wTailC n g) ∈ _; rw [show E (wTailC n g) = _ from he]
   exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,⟨g,hg,rfl⟩,rfl⟩)
 · apply Submodule.span_le.mpr; rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
   obtain ⟨c,hc,he⟩ := pull_tail o n g
   apply (Submodule.smul_mem_iff _ hc).mp; rw [← he]; exact Submodule.subset_span ⟨_,⟨g,hg,rfl⟩,rfl⟩
private theorem del_dim (n : ℕ) (U : Submodule ℂ (CF (n+2))) : Module.finrank ℂ (U.map (delProj (n+2))) + Module.finrank ℂ ↥(U ⊓ (delProj (n+2)).ker) = Module.finrank ℂ U := by
 have h := ((delProj (n+2)).domRestrict U).finrank_range_add_finrank_ker
 rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq U,Submodule.map_comap_subtype] at h; exact h
private theorem ker_map (o : Op) (n : ℕ) (h0 : o.val < 4) : (delProj (n+2)).ker.map (tuplePull (changeV o) (n+2)).toLinearMap = (delProj (n+2)).ker := by
 have hz : ∀ o : Op, o.val < 4 → slot o 0 = 0 ∧ sgn o 0 = 1 := by decide +kernel
 rw [delProj_ker,tuplePull_range,cov_axis,(hz o h0).1,(hz o h0).2,Int.cast_one,one_smul]
/-- Signed symmetries act on arbitrary selected column spans, including the zero-axis projection when the generator fixes zero. -/
theorem orbit_ranks (o : Op) (n : ℕ) (S : Set (tailIdx n)) :
 Module.finrank ℂ (space n (tailOp o n '' S)) = Module.finrank ℂ (space n S) ∧
 (o.val < 4 → Module.finrank ℂ ((space n (tailOp o n '' S)).map (delProj (n+2))) = Module.finrank ℂ ((space n S).map (delProj (n+2)))) := by
 let E := tuplePull (changeV o) (n+2)
 have hf := E.finrank_map_eq (space n S); rw [show (space n S).map E.toLinearMap = _ from space_map o n S] at hf
 refine ⟨hf,fun h => ?_⟩
 have hi := E.finrank_map_eq (space n S ⊓ (delProj (n+2)).ker)
 rw [Submodule.map_inf _ E.injective,show (space n S).map E.toLinearMap = _ from space_map o n S,show (delProj (n+2)).ker.map E.toLinearMap = _ from ker_map o n h] at hi
 have h₁ := del_dim n (space n S); have h₂ := del_dim n (space n (tailOp o n '' S)); omega
abbrev Grade := Fin 6 → ℕ
def occ (a : Fin 32) (p : Fin 6) : ℕ := if p.val=5 then a.val/16 else (splitWeight a ⟨p.val%5,by omega⟩).toNat
def occBase (g : WG) : Grade := let c := weightRef g; occ (delWord g c).1 + occ c
def grade : (n : ℕ) → tailIdx n → Grade
 | 0,g => occBase g
 | n+1,(a,g) => occ a + grade n g
def pack (q : Grade) := ∑ p : Fin 6, q p * 8^p.val
def bit (o : Op) (p : Fin 6) := if o.val < 4 then Equiv.swap o ⟨(o.val+1)%6,by omega⟩ p else p
def flip (o : Op) (p : Fin 6) := decide (o.val = 5 ∨ (o.val = 4 ∧ p.val < 2))
def act (o : Op) (k : ℕ) (q : Grade) : Grade := fun p => if flip o p then k-q (bit o p) else q (bit o p)
private theorem occ_pack : ∀ a : Fin 32, pack (occ a) = weightSlot a := by decide +kernel
private theorem occ_action : ∀ (o : Op) (a : Fin 32) (p : Fin 6), occ (slot o a) p = act o 1 (occ a) p := by decide +kernel
private theorem base_action : ∀ (o : Op) (g : WG) (p : Fin 6), occBase (gen o g) p = act o 2 (occBase g) p := by intro o; fin_cases o <;> decide +kernel
private theorem occ_bound : ∀ (a : Fin 32) (p : Fin 6), occ a p ≤ 1 := by decide +kernel
private theorem grade_bound (n : ℕ) (g : tailIdx n) (p : Fin 6) : grade n g p ≤ n+2 := by
 induction n with
 | zero => change occ _ p + occ _ p ≤ 2; exact Nat.add_le_add (occ_bound _ _) (occ_bound _ _)
 | succ n ih => rcases g with ⟨a,g⟩; change occ a p + grade n g p ≤ n+1+2; have := occ_bound a p; have := ih g; omega
private theorem pack_add (u v : Grade) : pack (u+v) = pack u + pack v := by simp [pack,add_mul,Finset.sum_add_distrib]
theorem grade_pack (n : ℕ) (g : tailIdx n) : pack (grade n g) = weightTail n g := by
 induction n with
 | zero => exact (pack_add _ _).trans (congrArg₂ (·+·) (occ_pack _) (occ_pack _))
 | succ n ih => rcases g with ⟨a,g⟩; exact (pack_add _ _).trans (congrArg₂ (·+·) (occ_pack a) (ih g))
theorem grade_action (o : Op) (n : ℕ) (g : tailIdx n) : grade n (tailOp o n g) = act o (n+2) (grade n g) := by
 induction n with
 | zero => exact funext (base_action o g)
 | succ n ih =>
   rcases g with ⟨a,g⟩; funext p
   change occ (slot o a) p + grade n (tailOp o n g) p = act o (n+1+2) (occ a + grade n g) p
   rw [occ_action,ih]; simp only [act,Pi.add_apply]; split_ifs
   · have := occ_bound a (bit o p); have := grade_bound n g (bit o p); omega
   · rfl
private theorem pack_inj {u v : Grade} (hu : ∀ p, u p < 8) (hv : ∀ p, v p < 8) (he : pack u = pack v) : u=v := by
 simp only [pack,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton] at he
 norm_num at he
 have h (p : Fin 6) := And.intro (hu p) (hv p)
 have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
 have e5 : u 5 = v 5 := by omega
 have e4 : u 4 = v 4 := by omega
 have e3 : u 3 = v 3 := by omega
 have e2 : u 2 = v 2 := by omega
 have e1 : u 1 = v 1 := by omega
 have e0 : u 0 = v 0 := by omega
 funext p; fin_cases p <;> first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5
def block (w : ℕ) := space 2 {g | weightTail 2 g = w}
private theorem fiber (j g : tailIdx 2) : weightTail 2 j = weightTail 2 g ↔ grade 2 j = grade 2 g := by
 rw [← grade_pack,← grade_pack]; exact ⟨pack_inj (fun p => (grade_bound 2 j p).trans_lt (by decide)) (fun p => (grade_bound 2 g p).trans_lt (by decide)),congrArg pack⟩
/-- Rank congruence of the actual packed Walsh blocks: adjacent transpositions fix the deleted axis, the even bit-flip and duality additionally act in the full problem. -/
theorem quartic_orbit_blocks (o : Op) (g : tailIdx 2) :
 Module.finrank ℂ (block (weightTail 2 (tailOp o 2 g))) = Module.finrank ℂ (block (weightTail 2 g)) ∧
 (o.val < 4 → Module.finrank ℂ ((block (weightTail 2 (tailOp o 2 g))).map (delProj 4)) = Module.finrank ℂ ((block (weightTail 2 g)).map (delProj 4))) := by
 have hset : tailOp o 2 '' {j | weightTail 2 j = weightTail 2 g} = {j | weightTail 2 j = weightTail 2 (tailOp o 2 g)} := by
   ext j; constructor
   · rintro ⟨i,hi,rfl⟩; exact (fiber _ _).2 (by rw [grade_action,grade_action,(fiber _ _).1 hi])
   · intro hj; refine ⟨tailOp o 2 j,(fiber _ _).2 ?_,tail_inv _ _ _⟩
     rw [grade_action, (fiber _ _).1 hj,← grade_action,tail_inv]
 have H := orbit_ranks o 2 {j | weightTail 2 j = weightTail 2 g}
 rw [hset] at H
 exact H
end
end QOrbit
end Spin10InstantonComplex
