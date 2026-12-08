import Lemmas.QuarticBlocks
namespace E8So16InstantonComplex
abbrev SmallRepKey := Fin 128 × Fin 128 × Fin 120
def smallKey (c : QuarticColumn) : SmallRepKey := (c.1.val.1,c.1.val.2,c.2)
def srPack (v : Fin 8 → ℕ) := ∑ i, v i * 8^i.val
def srAxis := (List.finRange 128).map (fun a => (a,srPack (qbit a)))
def srFeas (w : Weight 4) (g : Fin 120) := ∀ i, (quarticRelMass g i).val ≤ (w i).val ∧ (w i).val ≤ (quarticRelMass g i).val + 2
instance (w g) : Decidable (srFeas w g) := by unfold srFeas; infer_instance
def srPairs (d : Bool) (x : ℕ) (g : Fin 120) : List SmallRepKey :=
  let axes := srAxis.filter (fun a => (a.2 ≤ x) && (!d || a.1 != 0))
  axes.flatMap fun a => ((axes.filter fun b => a.1 < b.1 && a.2 + b.2 == x).map fun b => (a.1,b.1,g))
def smallRepCols (d : Bool) (w : Weight 4) : List SmallRepKey :=
  ((List.finRange 120).filter (fun g => decide (srFeas w g))).flatMap fun g => srPairs d (srPack (fun i => (w i).val) - srPack (fun i => (quarticRelMass g i).val)) g
private theorem pack_eq (w : Weight 4) (c : QuarticFiber w) : srPack (fun i => (w i).val) = srPack (qbit c.1.1.val.1) + srPack (qbit c.1.1.val.2) + srPack (fun i => (quarticRelMass c.1.2 i).val) := by
  obtain ⟨c,rfl⟩ := c; simp [srPack,quarticColWeight,Nat.add_mul,Finset.sum_add_distrib]
theorem smallKey_mem {d w} (c : QuarticFiber w) (h : d = false ∨ c.1.1.val.1 ≠ 0) : smallKey c.val ∈ smallRepCols d w := by
  let a := c.1.1.val.1; let b := c.1.1.val.2; let g := c.1.2
  have hab : a < b := c.1.1.2
  have hg : srFeas w g := by
    intro i; have he : qbit a i + qbit b i + (quarticRelMass g i).val = (w i).val := congrArg Fin.val (congrFun c.2 i)
    have ha : qbit a i < 2 := Nat.mod_lt _ (by decide); have hb : qbit b i < 2 := Nat.mod_lt _ (by decide); omega
  let x := srPack (fun i => (w i).val) - srPack (fun i => (quarticRelMass g i).val)
  have he : x = srPack (qbit a) + srPack (qbit b) := by dsimp [x,g,a,b]; rw [pack_eq w c]; omega
  have hda : d = false ∨ a ≠ 0 := h
  have hdb : d = false ∨ b ≠ 0 := Or.inr (by intro ht; rw [ht] at hab; exact (Fin.not_lt_zero _) hab)
  have memax (i : Fin 128) (hi : srPack (qbit i) ≤ x) (hd : d = false ∨ i ≠ 0) : (i,srPack (qbit i)) ∈ srAxis.filter (fun a => (a.2 ≤ x) && (!d || a.1 != 0)) := by
    simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne]; exact ⟨List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,hi,hd⟩
  unfold smallRepCols
  apply List.mem_flatMap.mpr; refine ⟨g,by simp [hg],?_⟩
  apply List.mem_flatMap.mpr; refine ⟨(a,srPack (qbit a)),memax a (by omega) hda,?_⟩
  apply List.mem_map.mpr; refine ⟨(b,srPack (qbit b)),?_,rfl⟩
  apply List.mem_filter.mpr; exact ⟨memax b (by omega) hdb,by simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using And.intro hab he.symm⟩
open private colsDrop from Lemmas.QuarticBlocks
noncomputable section
abbrev srActive (d : Bool) (w : Weight 4) := {c : QuarticFiber w // d = false ∨ c.1.1.val.1 ≠ 0}
private theorem srZero {w} (r : QuarticRow true w) (c : QuarticFiber w) (hz : c.1.1.val.1 = 0) : quarticBlockZ true w r c = 0 := by
  have hn : ∀ j, r.val.val j ≠ 0 := r.2.1.resolve_left (by decide)
  simp [quarticBlockZ,quarticEntryZ,pairAltZ,axisDeltaZ,hz,hn]
theorem smallRep_rank_le (d : Bool) (w : Weight 4) : ((quarticBlockZ d w).map (Int.cast : ℤ → ℂ)).rank ≤ (smallRepCols d w).length := by
  classical
  let A := (quarticBlockZ d w).map (Int.cast : ℤ → ℂ)
  let f : srActive d w → QuarticFiber w := Subtype.val
  have he : A.rank = (A.submatrix id f).rank := by
    apply colsDrop; intro c; by_cases h : d = false ∨ c.1.1.val.1 ≠ 0
    · exact Or.inr ⟨⟨c,h⟩,Or.inl rfl⟩
    · left; cases d with
      | false => exact False.elim (h (Or.inl rfl))
      | true => have hz : c.1.1.val.1 = 0 := by by_contra hn; exact h (Or.inr hn)
                funext r; change (quarticBlockZ true w r c : ℂ) = 0; exact_mod_cast srZero r c hz
  let s := (smallRepCols d w).toFinset
  let emb (c : srActive d w) : s := ⟨smallKey c.1.1,List.mem_toFinset.mpr (smallKey_mem c.1 c.2)⟩
  have hinj : Function.Injective emb := by
    rintro ⟨⟨⟨⟨⟨a,b⟩,hab⟩,g⟩,hw⟩,hd⟩ ⟨⟨⟨⟨⟨a',b'⟩,hab'⟩,g'⟩,hw'⟩,hd'⟩ h
    have H := congrArg Subtype.val h; change (a,b,g) = (a',b',g') at H; cases H; rfl
  change A.rank ≤ _; rw [he]; exact (A.submatrix id f).rank_le_card_width.trans ((Fintype.card_le_of_injective emb hinj).trans ((Fintype.card_coe _).le.trans (List.toFinset_card_le _)))
end
end E8So16InstantonComplex
