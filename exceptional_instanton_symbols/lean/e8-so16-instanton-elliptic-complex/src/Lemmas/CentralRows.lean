import Lemmas.CentralLoss
import Lemmas.QuarticAutoElim
namespace E8So16InstantonComplex.Central
open QuarticSparse Sparse
open private good_tuple from Lemmas.QuarticSparseBridge
abbrev KeyIx := Fin Size
def keyOf (k : KeyIx) : Key := let p (n:ℕ) := Fin.ofNat 128 n; (p k.val,p (k.val/128),p (k.val/16384),p (k.val/2097152))
lemma key_inv (k : KeyIx) : ix (keyOf k) = k := by apply Fin.ext; change k.val%128 + 128*(k.val/128%128) + 16384*(k.val/16384%128) + 2097152*(k.val/2097152%128) = k.val; have h : k.val < 268435456 := k.isLt; omega
lemma key_ix (k : Key) : keyOf (ix k) = k := ix_inj (key_inv _)
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
def bFast (j : Fin 36) := unmask (symJump (seedG j))
private lemma b_ok : ∀ j, bFast j = seedB (seedG j) := by decide +kernel
private lemma pos : ∀ j, 0 < bFast j := by decide +kernel
def col (j : Fin 36) : QuarticColumn := (⟨(0,bFast j),pos j⟩,seedG j)
def raw (j : Fin 36) := cachedCol false 0 (bFast j) (relation (seedG j))
lemma raw_val (j k) : val (raw j) k = val (sparseCol false (col j)) k := by exact (congrArg (fun r => val r k) (cachedCol_ok false (col j))).trans (column_ok _ _ _)
lemma uncentered {u : Space} (hu : u ∈ I) (c : A) (t : IncTuple 4) (h : ¬ Centered t) : P c u t = 0 := support_I (stay c hu) _ h
lemma chars (c : A) (t : Origin) (ht : Centered t.val) : (∑ i, ch c (t.val.val i)) = if chiZ c (t.val.val 1)=1 ∧ chiZ c (t.val.val 2)=1 then (4:ℂ) else 0 := by
  have hz : ch c 0 = 1 := by unfold ch; rw [(by decide +kernel : ∀ c, chiZ c 0 = 1) c]; norm_num
  have hpm (a : A) : chiZ c a = 1 ∨ chiZ c a = -1 := by unfold chiZ symSgn; split <;> simp
  rw [Fin.sum_univ_four,t.property,hz,← finishPlane t ht,ch_add]; rcases hpm (t.val.val 1) with a|a <;> rcases hpm (t.val.val 2) with b|b <;> norm_num [ch,a,b]
def keep (c : A) (k : KeyIx) : Bool := let t := keyOf k; decide (t.1=0 ∧ chiZ c t.2.1=1 ∧ chiZ c t.2.2.1=1)
def row (c : A) (j : Fin 36) := (raw j).filter fun z => keep c z.1
lemma val_filter (c : A) (l : Row Size) (k : KeyIx) : val (l.filter fun z => keep c z.1) k = if keep c k then val l k else 0 := by induction l with | nil => simp [val] | cons a l ih => obtain ⟨i,z⟩ := a; by_cases e : k=i <;> by_cases h : keep c i <;> by_cases h' : keep c k <;> simp_all [val]
lemma val_origin (c j) (t : Origin) : (val (row c j) (ix (tupleKey t.val)) : ℂ) = 32 * originMatrix c t j := by
  have hg := good_tuple t.val (d:=false) (Or.inl rfl)
  rw [row,val_filter,raw_val,val_tuple,ite_eq_left hg]; simp only [keep,key_ix,tupleKey,t.property,true_and,decide_eq_true_eq]
  change _ = 32 * P c (seed j) t.val
  by_cases h : Centered t.val
  · rw [anchored_avg c _ (origin_seed j) _ h,chars _ _ h]
    have he : seed j t.val = (quarticEntryZ t.val 0 (bFast j) (seedG j) : ℂ) := by unfold seed; simp only [Filter,rowFilter,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left h,b_ok]; exact wedgeCol_two_entryZ _ _ _ _
    rw [he]; split_ifs <;> norm_num [col]; ring
  · rw [uncentered (seed_mem j) c _ h,mul_zero]
    have hcol : quarticColWeight (col j) = W := by
      have hh := (by decide +kernel : ∀ j, ∀ i, bit 0 i + bit (bFast j) i + (quarticRelMass (seedG j) i).val = (2:ℕ)) j
      funext i; apply Fin.ext; change qbit 0 i + qbit (bFast j) i + (quarticRelMass (seedG j) i).val = 2; simpa only [bit_eq] using hh i
    have he : quarticEntryZ t.val 0 (bFast j) (seedG j) = 0 := by by_contra hn; apply h; refine ⟨Or.inl rfl,fun i => ?_⟩; apply (quarticColumn_mass (col j) t.val ?_ i).trans (congrArg Fin.val (congrFun hcol i)); rw [show quarticInclude (col j) = (0,bFast j,seedG j) from rfl,wedgeCol_two_entryZ]; exact_mod_cast hn
    split_ifs <;> simp [col,he]
end E8So16InstantonComplex.Central
