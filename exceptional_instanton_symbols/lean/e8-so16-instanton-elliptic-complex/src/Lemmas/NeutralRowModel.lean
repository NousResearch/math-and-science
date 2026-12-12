import Lemmas.StreamLiteralTree
import Lemmas.NeutralAxisModel
namespace E8So16InstantonComplex.Neutral
open Sparse QuarticSparse
open private combine from Lemmas.StreamLiteralTree
open private covered good_tuple from Lemmas.QuarticSparseBridge
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
private theorem all_of_left_bands {α : Type} (l : List α) (f : α → Bool)
    (hlen : l.length = 816)
    (h0 : ((l.drop 0).take 64).all f)
    (h1 : ((l.drop 64).take 64).all f)
    (h2 : ((l.drop 128).take 256).all f)
    (h3 : ((l.drop 384).take 256).all f)
    (h4 : ((l.drop 640).take 176).all f) : ∀ i ∈ l, f i := by
  have tail : (l.drop 816).all f := by
    rw [List.drop_eq_nil_of_le (Nat.le_of_eq hlen)]
    rfl
  exact List.all_eq_true.mp
    (combine l f 0 64 h0
      (combine l f 64 64 h1
        (combine l f 128 256 h2
          (combine l f 384 256 h3
            (combine l f 640 176 h4 tail)))))

lemma leftOK : ∀ i, Stream.leftCheck Stream.tree Stream.access i := by
  intro i
  exact all_of_left_bands (List.finRange 816) (Stream.leftCheck Stream.tree Stream.access)
    List.length_finRange Stream.left0 Stream.left1 Stream.left2 Stream.left3 Stream.left4
    i (List.mem_finRange i)
lemma rightOK : ∀ q ∈ Stream.tree.items, Stream.rightCheck Stream.tree Stream.access q := by
  have hr : (Stream.tree.items.drop 0).all (Stream.rightCheck Stream.tree Stream.access) := by
    apply combine _ _ _ _ Stream.right0; apply combine _ _ _ _ Stream.right1; apply combine _ _ _ _ Stream.right2; apply combine _ _ _ _ Stream.right3; apply combine _ _ _ _ Stream.right4; apply combine _ _ _ _ Stream.right5; decide +kernel
  exact List.all_eq_true.mp hr
lemma src_eq : Stream.original = (cols W).map (fun c => column false c.1) := Stream.original_ok.symm.trans (fast_eq false W)
lemma src_count : (cols W).length = 816 := by rw [← Stream.count816,src_eq,List.length_map]
def src (i : Fin 816) : QuarticFiber W := (cols W).get (i.cast src_count.symm)
lemma src_ok (i) (k : Fin Size) : val (Stream.access i) k = val (sparseCol false (src i).1) k := by
  rw [Stream.access_ok]; unfold Stream.original816; rw [src_eq,getElem!_pos _ _ (by rw [List.length_map,src_count]; exact i.isLt),List.getElem_map]; exact column_ok _ _ _
def survives (m : Fin 128) (k : ℕ) := (k%128 != m.val) && (k/128%128 != m.val) && (k/16384%128 != m.val) && (k/2097152%128 != m.val)
lemma survives_tuple (m : Fin 128) (t : IncTuple 4) : survives m (ix (tupleKey t)).val ↔ ∀ j, t.val j ≠ m := by
  obtain ⟨f,hf⟩ := t
  have h0 := (f 0).isLt; have h1 := (f 1).isLt; have h2 := (f 2).isLt; have h3 := (f 3).isLt
  simp only [survives,ix,tupleKey,Bool.and_eq_true,bne_iff_ne]
  constructor
  · intro h j; fin_cases j <;> dsimp <;> omega
  · intro h; have := h 0; have := h 1; have := h 2; have := h 3; dsimp at *; omega
abbrev items := Stream.tree.items
abbrev allRows := items.map Prod.snd
def liveRows (m : Fin 128) := (items.filter (fun q => survives m q.1)).map Prod.snd
lemma full : qRank false W = Module.finrank ℂ (space allRows) := Stream.literal_tree.trans (by rw [← Stream.sequence_ok,Stream.priority_space])
noncomputable def target (m : Fin 128) : Matrix (IncTuple 4) (Col 2) ℂ := fun t g => rowFilter (live m W) (wedgeCol 2 g) t
lemma targetRank (m : Fin 128) : (target m).rank = axisRank m W := by rw [Matrix.rank_eq_finrank_span_cols]; exact congrArg (fun S : Submodule ℂ (CF 4) => Module.finrank ℂ S) (projected_columns 2 _).symm
lemma rowval (k : ℕ) (r : Row 816) (h : (k,r) ∈ items) : ∃ j : Fin Size, j.val = k ∧ ∀ i : Fin 816, val r i = val (sparseCol false (src i).1) j := by
  have hh := rightOK _ h; simp only [Stream.rightCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
  let j : Fin Size := ⟨k,hh.1.1⟩
  refine ⟨j,rfl,fun i => ?_⟩; have e := Stream.entries _ _ leftOK rightOK i j
  change val ((Stream.tree.find k).getD []) i = _ at e
  rw [hh.1.2] at e; exact e.trans (src_ok _ _)
lemma live_le (m : Fin 128) : Module.finrank ℂ (space (liveRows m)) ≤ axisRank m W := by
  classical
  let A := (target m).submatrix id (fun i : Fin 816 => quarticInclude (src i).1)
  have sub : space (liveRows m) ≤ Submodule.span ℂ (Set.range A.transpose.col) := by
    apply space_le.mpr; intro r hr
    obtain ⟨⟨k,v⟩,hv,hr⟩ := List.mem_map.mp hr; subst r
    obtain ⟨hin,hkeep⟩ := List.mem_filter.mp hv
    obtain ⟨j,rfl,ev⟩ := rowval _ _ hin
    obtain hz|⟨t,he⟩ := covered false W j
    · have h0 : vec v = 0 := by ext i; change (val v i : ℂ) = 0; rw [ev,hz,Int.cast_zero]
      rw [h0]; exact Submodule.zero_mem _
    · have hs : ∀ l, t.val.val l ≠ m := (survives_tuple m t.val).mp (he ▸ hkeep)
      apply Submodule.subset_span; refine ⟨t.val,?_⟩; funext i
      have hl : live m W t.val := ⟨hs,t.2⟩
      change rowFilter (live m W) (wedgeCol 2 (quarticInclude (src i).1)) t.val = (val v i : ℂ)
      rw [ev,he,val_tuple,ite_eq_left (good_tuple t.val t.2.1)]
      change (if live m W t.val then _ else _) = _; rw [ite_eq_left hl]; exact wedgeCol_two_entryZ _ _ _ _
  have hh := Submodule.finrank_mono sub
  rw [← Matrix.rank_eq_finrank_span_cols,Matrix.rank_transpose] at hh
  exact hh.trans ((target m).rank_submatrix_le _ _ |>.trans_eq (targetRank _))
end E8So16InstantonComplex.Neutral
