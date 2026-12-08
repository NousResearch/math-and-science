import Lemmas.QuarticAutoElim
namespace E8So16InstantonComplex.RelLoss
open Sparse QuarticSparse
open private good_tuple covered from Lemmas.QuarticSparseBridge
abbrev Id := Fin Size
abbrev Term := Id × ℤ
abbrev Eqn := Id × ℤ × List Term
def keep (i : Id) : Bool := i.val % 128 != 0
private lemma keep_ix (k : Key) : keep (ix k) = decide (k.1 ≠ 0) := by
  obtain ⟨a,b,c,d⟩ := k
  have ha := a.isLt
  have he : (a.val+128*b.val+16384*c.val+2097152*d.val)%128 = a.val := by omega
  simp only [keep,ix,he]; by_cases h : a.val = 0 <;> simp [h,Fin.ext_iff]
private def R (w : Weight 4) (i : Id) : QuarticFiber w → ℂ := fun c => (val (sparseCol false c.1) i : ℂ)
private def S (w : Weight 4) := Submodule.span ℂ (Set.range ((quarticBlockZ true w).map (Int.cast : ℤ → ℂ)).transpose.col)
private lemma R_keep (w i) (h : keep i) : R w i ∈ S w := by
  obtain hz|⟨r,rfl⟩ := covered true w i
  · have eq (c : QuarticFiber w) : val (sparseCol false c.val) i = val (sparseCol true c.val) i := by
      obtain ⟨k,rfl⟩ := ix_surj i
      rw [keep_ix,decide_eq_true_eq] at h
      simp [val_raw,good,h]
    have he : R w i = 0 := by ext c; simp [R,eq,hz c]
    rw [he]; exact (S w).zero_mem
  · apply Submodule.subset_span; refine ⟨r,?_⟩
    funext c; change (_ : ℂ) = (val _ _ : ℂ)
    rw [val_tuple,ite_eq_left (good_tuple r.val (Or.inl rfl))]; rfl
private lemma val_absent (x : Row Size) (i : Id) (h : i ∉ x.map Prod.fst) : val x i = 0 := by
  induction x with
  | nil => rfl
  | cons p l ih => obtain ⟨j,a⟩ := p; simp only [List.map_cons,List.mem_cons,not_or] at h; simp [val,h.1,ih h.2]
def combine (x : Row Size) : List Term → ℤ
  | [] => 0
  | (j,a)::t => a * val x j + combine x t
private def lin (w : Weight 4) : List Term → (QuarticFiber w → ℂ)
  | [] => 0
  | (j,a)::t => (a : ℂ) • R w j + lin w t
private lemma lin_eval (w c l x) (h : ∀ i, val x i = val (sparseCol false c.val) i) : lin w l c = (combine x l : ℂ) := by
  induction l with
  | nil => simp [lin,combine]
  | cons p t ih => obtain ⟨j,a⟩ := p; simp [lin,combine,Pi.add_apply,Pi.smul_apply,R,h,ih]
private lemma lin_mem (w l) (T : Submodule ℂ (QuarticFiber w → ℂ)) (h : ∀ j ∈ l, R w j.1 ∈ T) : lin w l ∈ T := by
  induction l with
  | nil => exact T.zero_mem
  | cons p t ih => exact T.add_mem (T.smul_mem _ (h p List.mem_cons_self)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
def valid (free : List Id) (eqs : List Eqn) (x : Row Size) : Bool :=
  x.all (fun z => keep z.1 || free.contains z.1 || (eqs.map Prod.fst).contains z.1) && eqs.all (fun e => e.2.1 * val x e.1 == combine x e.2.2)
def cert (w : Weight 4) (free : List Id) (eqs : List Eqn) : Bool :=
  eqs.all (fun e => e.2.1 != 0 && e.2.2.all (fun z => keep z.1 || free.contains z.1)) && (fastInput false w).all (valid free eqs)
private lemma input_wit (w : Weight 4) (c : QuarticFiber w) : ∃ x ∈ fastInput false w, ∀ i, val x i = val (sparseCol false c.val) i := by
  rw [fast_eq]; exact ⟨column false c.1,List.mem_map_of_mem (col_mem c),column_ok _ _⟩
private lemma one_eq (w free eqs) (hc : cert w free eqs) (e : Eqn) (he : e ∈ eqs) : (e.2.1 : ℂ) • R w e.1 = lin w e.2.2 := by
  have hb := (Bool.and_eq_true_iff.mp hc).2
  funext c; obtain ⟨x,hx,hs⟩ := input_wit w c
  have hv := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hb x hx)).2
  have h := beq_iff_eq.mp (List.all_eq_true.mp hv e he)
  rw [lin_eval w c _ x hs]; change (e.2.1 : ℂ) * (val _ _ : ℂ) = _
  rw [← hs]; exact_mod_cast h
private lemma no_eq (w free eqs) (hc : cert w free eqs) (i : Id) (hn : ¬keep i) (hf : i ∉ free) (he : i ∉ eqs.map Prod.fst) : R w i = 0 := by
  funext c; obtain ⟨x,hx,hs⟩ := input_wit w c
  have ht := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 x hx)).1
  have h0 : i ∉ x.map Prod.fst := by
    rintro hh; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hh
    have := List.all_eq_true.mp ht p hp
    simp_all
  change (val _ _ : ℂ) = 0; rw [← hs,val_absent _ _ h0,Int.cast_zero]
theorem cert_bound (w free eqs) (hc : cert w free eqs) : qRank false w ≤ qRank true w + free.length := by
  classical
  let E := (free.map (R w)).toFinset
  let U := Submodule.span ℂ (E : Set (QuarticFiber w → ℂ))
  let T := S w ⊔ U
  have easy (i : Id) (h : keep i ∨ i ∈ free) : R w i ∈ T := by
    rcases h with hk|hf
    · exact (show S w ≤ T from le_sup_left) (R_keep w i hk)
    · exact (show U ≤ T from le_sup_right) (Submodule.subset_span (by change R w i ∈ (free.map _).toFinset; simp [List.mem_map_of_mem hf]))
  have allmem (i : Id) : R w i ∈ T := by
    by_cases h : keep i ∨ i ∈ free
    · exact easy i h
    by_cases hem : i ∈ eqs.map Prod.fst
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hem
      have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1 e he)
      have hn : (e.2.1 : ℂ) ≠ 0 := by exact_mod_cast (bne_iff_ne.mp hh.1)
      apply (T.smul_mem_iff hn).mp; rw [one_eq _ _ _ hc _ he]; apply lin_mem
      intro j hj; apply easy; simpa using List.all_eq_true.mp hh.2 j hj
    · rw [no_eq _ _ _ hc i (fun hk => h (Or.inl hk)) (fun hf => h (Or.inr hf)) hem]; exact T.zero_mem
  have full : qRank false w ≤ Module.finrank ℂ T := by
    rw [qRank,← Matrix.rank_transpose,Matrix.rank_eq_finrank_span_cols]; apply Submodule.finrank_mono; apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    have e : ((quarticBlockZ false w).map (Int.cast : ℤ → ℂ)).transpose.col r = R w (ix (tupleKey r.val)) := by
      funext c; change (_ : ℂ) = (val _ _ : ℂ); rw [val_tuple,ite_eq_left (good_tuple r.val (Or.inl rfl))]; rfl
    rw [e]; exact allmem _
  have del : qRank true w = Module.finrank ℂ (S w) := (Matrix.rank_transpose _).symm.trans (Matrix.rank_eq_finrank_span_cols _)
  have hu : Module.finrank ℂ U ≤ E.card := finrank_span_finset_le_card E
  have hh := (free.map (R w)).toFinset_card_le
  rw [List.length_map] at hh
  have ht := Submodule.finrank_sup_add_finrank_inf_eq (S w) U
  change Module.finrank ℂ T + _ = _ at ht
  rw [del]; change E.card ≤ free.length at hh; omega
end E8So16InstantonComplex.RelLoss
