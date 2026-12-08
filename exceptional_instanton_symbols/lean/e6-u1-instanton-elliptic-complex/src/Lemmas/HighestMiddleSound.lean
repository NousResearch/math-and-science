import Lemmas.HighestMiddlePairs
namespace E6InstantonComplex.HB.Mid
abbrev SRow := RCSparse.Row GradeIdealIndex
def tot (w:ZList) := RCSparse.bindRow w (fun k => tri (dec k))
def diff (t:Nat) (w:ZList) : SRow := RCSparse.scaleRow (-2) (tri (dec t)) ++ tot w
def valid {n:Nat} (j:Fin 7) (T:Fin n → Nat) (k:Nat) : Bool := ((dec k).1 0 != 0 && wt (dec k) == (j.val:ℤ)-1) || (List.ofFn T).contains k
def checkW {n:Nat} (j:Fin 7) (T:Fin n → Nat) (t:Nat) (w:ZList) : Bool := w.all (fun p => valid j T p.1) && (diff t w).all (fun p => RCSparse.coeff (diff t w) p.1 == 0)
private lemma allZ (r:SRow) (h:r.all (fun p => RCSparse.coeff r p.1 == 0)=true) (c:GradeIdealIndex) : RCSparse.coeff r c = 0 := by
 by_cases e : ∃ p ∈ r, p.1=c
 · obtain ⟨p,hp,rfl⟩:=e; exact beq_iff_eq.mp (List.all_eq_true.mp h p hp)
 · unfold RCSparse.coeff; apply List.sum_eq_zero; intro z hz; rcases List.mem_map.mp hz with ⟨p,hp,rfl⟩; rw [ite_eq_right (fun he => e ⟨p,hp,he⟩)]
private def vec (w:ZList) : RowVec := (w.map fun p => (p.2:ℂ) • zrow (dec p.1)).sum
private lemma tot_ev (w:ZList) (c:GradeIdealIndex) : (RCSparse.coeff (tot w) c : ℂ) = vec w c := by
 induction w with
 | nil => change ((0:ℤ):ℂ) = 0; exact Int.cast_zero
 | cons p w ih => rw [show tot (p::w) = RCSparse.scaleRow p.2 (tri (dec p.1)) ++ tot w from rfl,RCSparse.coeff_append,RCSparse.coeff_scale,tri_ok,Int.cast_add,Int.cast_mul,ih]; rfl
lemma upper_from {j : Fin 7} {n : Nat} (T : Fin n → Nat) (ws:Nat → ZList) (hc : ∀ u:Head j, checkW j T (enc u.1.1) (ws (enc u.1.1)) = true) : rk (defect j) ≤ n := by
 classical
 let q := (Rspace j true).mkQ
 let vs (i:Fin n) := q (zrow (dec (T i)))
 let S := Submodule.span ℂ (Set.range vs)
 have hs : defect j ≤ S := by
   apply Submodule.span_le.mpr; rintro _ ⟨u,rfl⟩
   let w := ws (enc u.1.1); have hh := Bool.and_eq_true_iff.mp (hc u)
   have he : (2:ℂ) • zrow u.1.1 = vec w := by
     funext c; have h0 := allZ _ hh.2 c; change RCSparse.coeff (diff _ w) c = 0 at h0; rw [diff,RCSparse.coeff_append,RCSparse.coeff_scale,dec_enc,tri_ok] at h0
     change (2:ℂ) * (colZ c.1 c.2 u.1.1:ℂ) = vec w c; rw [←tot_ev]; exact_mod_cast (show 2*colZ c.1 c.2 u.1.1= RCSparse.coeff (tot w) c by linarith)
   have mem (k:Nat) (h:valid j T k = true) : q (zrow (dec k)) ∈ S := by
     rcases Bool.or_eq_true_iff.mp h with hk|hk
     · obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hk; have hz : (dec k).1 0 ≠ 0 := bne_iff_ne.mp ha
       have hm : zrow (dec k) ∈ Rspace j true := Submodule.subset_span ⟨⟨dec k,beq_iff_eq.mp hb,fun _ => hz⟩,rfl⟩
       change Submodule.Quotient.mk _ ∈ S; rw [(Submodule.Quotient.mk_eq_zero _).mpr hm]; exact S.zero_mem
     · obtain ⟨i,hi⟩ := List.mem_ofFn.mp (List.contains_iff_mem.mp hk); exact Submodule.subset_span ⟨i,congrArg (fun t => q (zrow (dec t))) hi⟩
   have hv (l:ZList) (h:l.all (fun p => valid j T p.1)=true) : q (vec l) ∈ S := by
     induction l with
     | nil => change q 0 ∈ S; simp
     | cons p l ih => obtain ⟨hp,hl⟩ := Bool.and_eq_true_iff.mp h; change q (_ • zrow (dec p.1) + vec l) ∈ S; rw [map_add,map_smul]; exact S.add_mem (S.smul_mem _ (mem _ hp)) (ih hl)
   change q (zrow u.1.1) ∈ S; apply (Submodule.smul_mem_iff S (by norm_num : (2:ℂ) ≠ 0)).mp; rw [←map_smul,he]; exact hv w hh.1
 have hcard := finrank_range_le_card (R:=ℂ) vs; rw [Fintype.card_fin] at hcard; change Module.finrank ℂ (Submodule.span ℂ (Set.range vs)) ≤ n at hcard
 exact (Submodule.finrank_mono hs).trans hcard
end E6InstantonComplex.HB.Mid
