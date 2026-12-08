import Lemmas.NeutralRowModel
namespace E8So16InstantonComplex.Neutral
open Sparse
abbrev R := Row 816
abbrev Bank := Stream.Trie (ℕ × R)
def getR (k : ℕ) : R := (Stream.tree.find k).getD []
def red (D : Bank) (cut : ℕ) : ℕ → R → Option R
  | 0,_ => none
  | _+1,[] => some []
  | n+1,(i,b)::x => if i.val < cut then match D.find i.val with
    | none => some ((i,b)::x)
    | some (_,(j,a)::y) => if i=j ∧ a≠0 then red D cut n (Stream.esc a b x y) else none
    | _ => none
    else some ((i,b)::x)
lemma red_mem (D cut) (S : Submodule ℂ (Fin 816 → ℂ)) (hd : ∀ i s p, i < cut → D.find i = some (s,p) → vec p ∈ S) (n) (x y : R) (h : red D cut n x = some y) : vec y ∈ S ↔ vec x ∈ S := by
  induction n generalizing x y with
  | zero => contradiction
  | succ n ih =>
    cases x with
    | nil => cases h; rfl
    | cons q x => obtain ⟨i,b⟩ := q; rw [red] at h; split at h
                  · rename_i hi; cases he : D.find i.val with
                    | none => simp [he] at h; subst y; rfl
                    | some q => obtain ⟨s,p⟩ := q; cases p with
                                | nil => simp [he] at h
                                | cons q p => obtain ⟨j,a⟩ := q; simp only [he] at h; split at h
                                              · rename_i hj; obtain ⟨rfl,ha⟩ := hj; exact (ih _ _ h).trans (Stream.esc_mem S ha (hd _ _ _ hi he))
                                              · contradiction
                  · cases h; rfl
abbrev LiftSpace (m : Fin 128) (free : List ℕ) := space (liveRows m) ⊔ space (free.map getR)
lemma source_mem (m free k) (h : survives m k || (free : List ℕ).contains k) : vec (getR k) ∈ LiftSpace m free := by
  rcases Bool.or_eq_true_iff.mp h with hl|hf
  · cases hg : Stream.tree.find k with
    | none => have hz : vec (getR k) = 0 := by ext i; simp [getR,hg,vec,val]
              rw [hz]; exact Submodule.zero_mem _
    | some r => apply (show space (liveRows m) ≤ LiftSpace m free from le_sup_left); rw [getR,hg]; apply mem_space; exact List.mem_map.mpr ⟨(k,r),List.mem_filter.mpr ⟨Stream.tree.found _ _ hg,hl⟩,rfl⟩
  · apply (show space (free.map getR) ≤ LiftSpace m free from le_sup_right); exact mem_space (List.mem_map_of_mem (by simpa using hf : k ∈ free))
def pivotOK (m : Fin 128) (free : List ℕ) (D : Bank) (q : ℕ × ℕ × R) := (survives m q.2.1 || free.contains q.2.1) && (red D q.1 817 (getR q.2.1) == some q.2.2)
lemma bank_mem (m free D) (h : ∀ q ∈ D.items, pivotOK m free D q) (i s p) (e : D.find i = some (s,p)) : vec p ∈ LiftSpace m free := by
  induction i using Nat.strong_induction_on generalizing s p with
  | h i ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp (h _ (D.found _ _ e)); exact (red_mem D i _ (fun j t r hj he => ih j hj t r he) _ _ _ (beq_iff_eq.mp h2)).mpr (source_mem _ _ _ h1)
def erased (m : Fin 128) := (items.filter (fun q => !survives m q.1)).map Prod.fst
lemma count_space (l : List R) : Module.finrank ℂ (space l) ≤ l.length := (QuarticSparse.mat_rank_space l).symm.trans_le ((mat l).rank_le_card_height.trans_eq (Fintype.card_fin _))
theorem loss_of_lifts (m free D) (hp : ∀ q ∈ D.items, pivotOK m free D q) (he : ∀ k ∈ erased m, red D 816 817 (getR k) = some []) : qRank false W ≤ axisRank m W + free.length := by
  let S := LiftSpace m free
  have sub : space allRows ≤ S := by
    apply space_le.mpr; intro r hr; obtain ⟨⟨k,v⟩,hk,rfl⟩ := List.mem_map.mp hr
    have hh := rightOK _ hk; simp only [Stream.rightCheck,Bool.and_eq_true,beq_iff_eq] at hh
    have get : getR k = v := by rw [getR,hh.1.2]; rfl
    rw [← get]; by_cases hs : survives m k
    · exact source_mem _ _ _ (by simp [hs])
    · have hmem : k ∈ erased m := List.mem_map.mpr ⟨(k,v),List.mem_filter.mpr ⟨hk,by simpa using hs⟩,rfl⟩
      apply (red_mem D 816 _ (fun j t r _ hj => bank_mem _ _ _ hp _ _ _ hj) _ _ _ (he k hmem)).mp
      have ez : vec (n:=816) [] = 0 := by ext i; simp [vec,val]
      rw [ez]; exact Submodule.zero_mem _
  have t := Submodule.finrank_mono sub; have u := Submodule.finrank_sup_add_finrank_inf_eq (space (liveRows m)) (space (free.map getR)); change Module.finrank ℂ S + _ = _ at u
  have v := count_space (free.map getR); rw [List.length_map] at v
  have w := live_le m; rw [full]; omega
end E8So16InstantonComplex.Neutral
