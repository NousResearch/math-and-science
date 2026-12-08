import Lemmas.RankQuarticSlices
namespace E6Su6Sp1InstantonComplex.RankSlice
open RankExterior RankBridge RankFast RankDelete
private def genW (g : G) : ℤ := ([0,0,0,0,0,-1,-3,-7,-15,-31,-2,-6,-14,-30,-4,-12,-28,-8,-24,-16,1,3,7,15,31,2,6,14,30,4,12,28,8,24,16,0,191,-191] : List ℤ).getD g.val 0
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem weight2 : ∀ (g : G) (i j : U), i < j → splitEntry g i j = 0 ∨ wt i + wt j = genW g := by decide +kernel
def tW {k} (t : IncTuple k) : ℤ := ∑ j,wt (t.val j)
def colW (p : Ix) := wt p.1 + (wt p.2.1 + genW p.2.2)
private lemma suppW {k} (i : U) (v : IncTuple k → ℤ) (w : ℤ) (h : ∀ t, tW t ≠ w → v t=0) (t : IncTuple (k+1)) (hw : tW t ≠ wt i+w) : zWedge i v t=0 := by
  apply Finset.sum_eq_zero; intro j _; split <;> rename_i hh
  · have H := Fin.sum_univ_succAbove (fun l => wt (t.val l)) j
    have H' : tW ⟨t.val ∘ j.succAbove,t.2.comp (Fin.strictMono_succAbove j)⟩ ≠ w := by
      intro e; apply hw; change ∑ l, _ = _; rw [H,←hh,←e]; rfl
    rw [h _ H',mul_zero]
  · rfl
private lemma supp4 (p : Ix) (t : IncTuple 4) (hw : tW t ≠ colW p) : column p t=0 := by
  change (val (row4 p) t : ℂ) = 0; rw [row4_spec]; apply Int.cast_eq_zero.mpr
  refine suppW p.1 (z3 p.2) _ ?_ t hw
  intro s hs; refine suppW p.2.1 (z2 p.2.2) _ ?_ s hs
  intro q hq; obtain hz|hz := weight2 p.2.2 _ _ (q.2 (by decide : (0 : Fin 2)<1)); exact hz
  exact False.elim (hq (by simpa only [tW,Fin.sum_univ_two] using hz))
private lemma all_mem (p : Ix) : p ∈ ids4 := by rcases p with ⟨i,j,g⟩; simp [ids4]
def slice (m : ℕ) (b : ℕ) := ids4.filter (fun p => decide (((colW p).emod m).toNat = b))
def tag (m : ℕ) (t : IncTuple 4) := ((tW t).emod m).toNat
def cg (m : ℕ) (p : Ix) := ((colW p).emod m).toNat
private lemma inSlice (m b : ℕ) (p : Ix) : p ∈ slice m b ↔ cg m p=b := by simp [slice,cg,all_mem]
private def joint (F : ℕ → Submodule ℂ (CF 4)) : List ℕ → Submodule ℂ (CF 4)
 | [] => ⊥
 | b::bs => F b ⊔ joint F bs
private lemma joint_le (F : ℕ → Submodule ℂ (CF 4)) (bs : List ℕ) (S : Submodule ℂ (CF 4)) (h : ∀ b ∈ bs,F b ≤ S) : joint F bs ≤ S := by
  induction bs with
  | nil => exact bot_le
  | cons b bs ih => exact sup_le (h b List.mem_cons_self) (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))
private lemma le_joint (F : ℕ → Submodule ℂ (CF 4)) {b : ℕ} (bs : List ℕ) (h : b ∈ bs) : F b ≤ joint F bs := by
  induction bs with
  | nil => contradiction
  | cons c cs ih => rcases List.mem_cons.mp h with rfl|hs; exact le_sup_left; exact (ih hs).trans le_sup_right
private theorem joint_rank (tag : IncTuple 4 → ℕ) (F : ℕ → Submodule ℂ (CF 4)) (support : ∀ b i, tag i ≠ b → ∀ v ∈ F b, v i=0) (bs : List ℕ) (hn : bs.Nodup) : Module.finrank ℂ (joint F bs) = (bs.map (fun b => Module.finrank ℂ (F b))).sum := by
  induction bs with
  | nil => exact finrank_bot ℂ (CF 4)
  | cons b bs ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp hn
    have hd : Disjoint (F b) (joint F bs) := by
      apply Submodule.disjoint_def.mpr; intro v hv₁ hv₂; funext i; by_cases he : tag i=b
      · let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : IncTuple 4 => ℂ) i).ker
        have hs : joint F bs ≤ P := joint_le F bs P (fun c hc x hx => support c i (fun e => hb ((he.symm.trans e) ▸ hc)) x hx)
        exact hs hv₂
      · exact support b i he v hv₁
    have hc := Submodule.finrank_sup_add_finrank_inf_eq (F b) (joint F bs)
    rw [hd.eq_bot,finrank_bot,Nat.add_zero,ih ht] at hc; exact hc
private lemma joint_map (F : ℕ → Submodule ℂ (CF 4)) (bs : List ℕ) : (joint F bs).map (erase 0) = joint (fun b => (F b).map (erase 0)) bs := by
  induction bs with
  | nil => exact Submodule.map_bot _
  | cons b bs ih => simp only [joint,Submodule.map_sup,ih]
private lemma joint_eq (m : ℕ) (hm : 0 < m) : joint (fun b => subspace (slice m b)) (List.range m) = C4a := by
  rw [quartic_sparse_span]; apply le_antisymm
  · apply joint_le; intro b _; apply Submodule.span_mono; exact Set.image_subset_range _ _
  · apply Submodule.span_le.mpr; rintro _ ⟨p,rfl⟩
    have hb : cg m p ∈ List.range m := by apply List.mem_range.mpr; change (colW p % (m:ℤ)).toNat < m; have h := Int.emod_lt_of_pos (colW p) (by exact_mod_cast hm : (0 : ℤ) < m); omega
    apply le_joint _ _ hb; exact Submodule.subset_span ⟨p,(inSlice _ _ _).mpr rfl,rfl⟩
private lemma support (m b : ℕ) (t : IncTuple 4) (hw : tag m t ≠ b) : ∀ v ∈ subspace (slice m b),v t=0 := by
  let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : IncTuple 4 => ℂ) t).ker
  have H : subspace (slice m b) ≤ P := by
    apply Submodule.span_le.mpr; rintro _ ⟨p,hp,rfl⟩; apply supp4; intro e
    exact hw ((congrArg (fun w : ℤ => (w.emod m).toNat) e).trans ((inSlice _ _ _).mp hp))
  exact fun _ hv => H hv
def target (d : Bool) : Submodule ℂ (CF 4) := if d then C4a.map (erase 0) else C4a
theorem block_finrank (d : Bool) (m : ℕ) (hm : 0 < m) : Module.finrank ℂ (target d) = ((List.range m).map fun b => Module.finrank ℂ (piece d (slice m b))).sum := by
  cases d
  · change Module.finrank ℂ C4a = _; rw [←joint_eq m hm]; exact joint_rank (tag m) _ (support m) _ List.nodup_range
  · change Module.finrank ℂ (C4a.map (erase 0)) = _; rw [←joint_eq m hm,joint_map]; apply joint_rank (tag m) _ _ _ List.nodup_range
    intro b t ht v hv; obtain ⟨u,hu,rfl⟩ := hv; change (if ∃ j,t.val j=0 then (0:ℂ) else u t) = 0; simp [support m b t ht u hu]
end E6Su6Sp1InstantonComplex.RankSlice
