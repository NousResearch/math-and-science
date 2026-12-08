import Lemmas.BigDelTranspose
import Lemmas.QuarticAutoElim
namespace E8So16InstantonComplex.BigDel
open QuarticSparse Sparse
abbrev Basis := Std.TreeMap ℕ Planes
def cover : Planes → ℕ | [] => 0 | (_,t)::l => t ||| cover l
def primitive (z : Planes) := let g : ℤ := (z.foldl (fun (t : ℕ) p => t.gcd p.1.natAbs) 0 : ℕ); if g > 1 then let y := z.map (fun p => (p.1/g,p.2)); if mulP g y = z then y else z else z

def adjoin : ℕ → Basis → Planes → Option Basis
| 0,_,_ => none
| t+1,d,z => if z.isEmpty then some d else let i := (cover z).log2; match d[i]? with
  | none => some (d.insert i z)
  | some p => let a := pv p i; if a=0 then none else adjoin t d (primitive (axpy a (-(pv z i)) z p))

def fill (m : ℕ) : List Planes → Basis → Option Basis
| [],d => some d
| z::zs,d => (adjoin (m+1) d z).bind (fill m zs)

def ordered (m : ℕ) : List (ℕ × Planes) → ℕ → Bool
| [],_ => true
| (i,z)::l,b => decide (i < m) && (pv z i != 0) && (!b.testBit i) && ordered m l (b ||| cover z)

def cert (m : ℕ) (xs : List Planes) : Option ℕ := do let d ← fill m xs ∅; let l := d.toList; if ordered m l 0 then return l.length else none

def certRows {n} (xs : List (Row n)) := cert xs.length (packed xs)
lemma pvec_mul (m a z) : pvec m (mulP a z) = (a:ℂ) • pvec m z := by ext i; simp [pvec,mulP_val]
lemma pvec_axpy (m a b z p) : pvec m (axpy a b z p) = (a:ℂ) • pvec m z + (b:ℂ) • pvec m p := by ext i; simp [pvec,axpy_val]
lemma prim_mem {m} (S : Submodule ℂ (Fin m → ℂ)) (z) : pvec m (primitive z) ∈ S ↔ pvec m z ∈ S := by
  unfold primitive; dsimp only; split
  · rename_i h; split
    · rename_i he
      conv_rhs => rw [← he,pvec_mul]
      apply Iff.symm; apply S.smul_mem_iff; norm_cast; omega
    · rfl
  · rfl
lemma axpy_mem {m} (S : Submodule ℂ (Fin m → ℂ)) (a b : ℤ) (z p) (ha : a≠0) (hp : pvec m p ∈ S) : pvec m (axpy a b z p) ∈ S ↔ pvec m z ∈ S := by rw [pvec_axpy,S.add_mem_iff_left (S.smul_mem _ hp),S.smul_mem_iff (by exact_mod_cast ha : (a:ℂ) ≠ 0)]
def InS {m} (S : Submodule ℂ (Fin m → ℂ)) (d : Basis) := ∀ (j : ℕ) (p : Planes), d[j]? = some p → pvec m p ∈ S
lemma adjoin_mem {m} (S : Submodule ℂ (Fin m → ℂ)) (t d z e) (h : adjoin t d z = some e) : InS S e ↔ InS S d ∧ pvec m z ∈ S := by
  induction t generalizing d z e with
  | zero => simp [adjoin] at h
  | succ t ih =>
    rw [adjoin] at h; split at h
    · rename_i he; cases h; have hz := List.isEmpty_iff.mp he; subst z; have hv : pvec m [] = 0 := by ext; simp [pvec,pv]
      simp [hv]
    · dsimp only at h; split at h
      · rename_i hn; cases h; constructor
        · intro H; refine ⟨?_,?_⟩
          · intro j p hj; apply H j p; rw [Std.TreeMap.getElem?_insert]; have ne : (cover z).log2 ≠ j := by rintro rfl; rw [hn] at hj; contradiction
            simp [ne,hj]
          · apply H (cover z).log2 z; simp
        · rintro ⟨H,hz⟩ j p hj; rw [Std.TreeMap.getElem?_insert] at hj; split at hj
          · cases hj; exact hz
          · exact H _ _ hj
      · rename_i p hp; split at h
        · contradiction
        · rename_i ha; rw [ih _ _ _ h,prim_mem]; constructor
          · rintro ⟨H,Hx⟩; exact ⟨H,(axpy_mem _ _ _ _ _ ha (H _ _ hp)).mp Hx⟩
          · rintro ⟨H,Hx⟩; exact ⟨H,(axpy_mem _ _ _ _ _ ha (H _ _ hp)).mpr Hx⟩
lemma fill_mem {m} (S : Submodule ℂ (Fin m → ℂ)) (l d e) (h : fill m l d = some e) : InS S e ↔ InS S d ∧ ∀ z ∈ l, pvec m z ∈ S := by
  induction l generalizing d e with
  | nil => cases h; simp
  | cons z zs ih => cases hh : adjoin (m+1) d z with
                    | none => simp [fill,hh] at h
                    | some f => simp [fill,hh] at h; rw [ih _ _ h,adjoin_mem _ _ _ _ _ hh]; simp [and_assoc]
lemma pspace_cons (m z zs) : pspace m (z::zs) = pspace m zs ⊔ ℂ ∙ pvec m z := by
  apply le_antisymm
  · apply pspace_le.mpr; intro v hv; rcases List.mem_cons.mp hv with rfl|h
    · exact (show ℂ ∙ pvec m v ≤ _ from le_sup_right) (Submodule.mem_span_singleton_self _)
    · exact (show pspace m zs ≤ _ from le_sup_left) (pspace_le.mp le_rfl _ h)
  · apply sup_le
    · apply pspace_le.mpr; intro v hv; exact pspace_le.mp le_rfl _ (List.mem_cons_of_mem _ hv)
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr; exact pspace_le.mp le_rfl _ List.mem_cons_self
lemma cover_miss (x : Planes) (i) (h : (cover x).testBit i = false) : pv x i = 0 := by
  induction x with
  | nil => rfl
  | cons p xs ih => obtain ⟨a,t⟩ := p; simp only [cover,Nat.testBit_or,Bool.or_eq_false_iff] at h; simp [pv,h.1,ih h.2]
lemma ordered_dim (m) (l : List (ℕ × Planes)) (acc : List Planes) (b : ℕ) (hb : ∀ x ∈ acc, ∀ i, b.testBit i = false → pv x i = 0) (ho : ordered m l b = true) : Module.finrank ℂ (pspace m (l.map Prod.snd ++ acc)) = Module.finrank ℂ (pspace m acc) + l.length := by
  induction l generalizing acc b with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i,z⟩ := p; simp only [ordered,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,Bool.not_eq_true'] at ho
    obtain ⟨⟨⟨hi,hz⟩,hm⟩,ht⟩ := ho
    have hb' : ∀ x ∈ z::acc, ∀ j, (b ||| cover z).testBit j = false → pv x j = 0 := by intro x hx j hj; simp only [Nat.testBit_or,Bool.or_eq_false_iff] at hj; rcases List.mem_cons.mp hx with rfl|h; exact cover_miss _ _ hj.2; exact hb _ h _ hj.1
    have hn : pvec m z ∉ pspace m acc := by
      let K := LinearMap.ker (LinearMap.proj (⟨i,hi⟩ : Fin m) : (Fin m → ℂ) →ₗ[ℂ] ℂ)
      have sub : pspace m acc ≤ K := by apply pspace_le.mpr; intro x h; change (pv x i : ℂ) = 0; rw [hb _ h i hm]; simp
      intro h; have hx := sub h; change (pv z i : ℂ) = 0 at hx; exact hz (by exact_mod_cast hx)
    have he : pspace m ((l.map Prod.snd) ++ z::acc) = pspace m (z::(l.map Prod.snd ++ acc)) := by apply le_antisymm <;> apply pspace_le.mpr <;> intro x h <;> apply pspace_le.mp le_rfl <;> simpa only [List.mem_append,List.mem_cons,or_left_comm,or_assoc,or_comm] using h
    have hh := ih _ _ hb' ht; rw [he,pspace_cons m z acc,Submodule.finrank_sup_span_singleton hn] at hh
    change Module.finrank ℂ (pspace m (z::(l.map Prod.snd ++ acc))) = Module.finrank ℂ (pspace m acc) + (l.length+1); omega
lemma basis_le {m} (d : Basis) (S : Submodule ℂ (Fin m → ℂ)) : pspace m (d.toList.map Prod.snd) ≤ S ↔ InS S d := by
  rw [pspace_le]; constructor
  · intro H i z hz; apply H; exact List.mem_map.mpr ⟨(i,z),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hz,rfl⟩
  · intro H z hz; obtain ⟨⟨i,p⟩,hp,rfl⟩ := List.mem_map.mp hz; exact H _ _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
lemma cert_sound (m xs r) (h : cert m xs = some r) : Module.finrank ℂ (pspace m xs) = r := by
  cases hh : fill m xs ∅ with
  | none => simp [cert,hh] at h
  | some d =>
    by_cases ho : ordered m d.toList 0 = true
    · simp [cert,hh,ho] at h; subst r
      have hd (S : Submodule ℂ (Fin m → ℂ)) : pspace m (d.toList.map Prod.snd) ≤ S ↔ pspace m xs ≤ S := by rw [basis_le,fill_mem _ _ _ _ hh,pspace_le]; simp [InS]
      have he := le_antisymm ((hd _).mpr le_rfl) ((hd _).mp le_rfl)
      have hh' := ordered_dim _ _ [] _ (by simp) ho
      have hz : pspace m [] = ⊥ := by simp [pspace]
      rw [List.append_nil,hz] at hh'; rw [← he]; simpa using hh'
    · simp [cert,hh,ho] at h
theorem cert_rank {n} (xs : List (Row n)) (r) (h : certRows xs = some r) : (mat xs).rank = r := (packed_rank xs).trans (cert_sound _ _ _ h)
end E8So16InstantonComplex.BigDel
