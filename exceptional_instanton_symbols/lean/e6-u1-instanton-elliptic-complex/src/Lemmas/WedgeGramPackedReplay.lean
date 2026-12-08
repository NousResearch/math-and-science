import Lemmas.WedgeGramSparseCross
import Lemmas.WedgeGramRadixSound
namespace E6InstantonComplex.WGPacked
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def items (g : WGGrade) : List WGLabel := wgLabels.flatMap (fun k => (axes (g ^^^ wgGenGrade k)).map (fun i => (i,k)))
def expected (g : WGGrade) := if g.val % 32 = 0 then 57 else if g.val % 32 < 8 then 60 else 69
theorem sizes : ∀ g, (items g).length = expected g := by decide +kernel
private lemma ndLab : wgLabels.Nodup := by decide +kernel
private lemma ndAx : ∀ g, (axes g).Nodup := by decide +kernel
private lemma nd (g : WGGrade) : (items g).Nodup := by
  apply List.nodup_flatMap.mpr; constructor
  · intro k _; exact List.Nodup.map (fun _ _ h => congrArg Prod.fst h) (ndAx _)
  · apply ndLab.imp; intro k l h u hu hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,_,hh⟩ := List.mem_map.mp hv
    exact h (congrArg Prod.snd hh).symm
private lemma allLab : ∀ k : TFLabel, k ∈ wgLabels := by decide +kernel
private lemma ax : ∀ (g : WGGrade) (r : Fin 54), r ∈ axes g ↔ wgIndexGrade r = g := by decide +kernel
private lemma xx (a b c : WGGrade) : a = c ^^^ b ↔ a ^^^ b = c := by
  constructor <;> intro h
  · rw [h,Fin.xor_assoc (show 64=2^6 by decide),Fin.xor_self,Fin.xor_zero]
  · rw [←h,Fin.xor_assoc (show 64=2^6 by decide),Fin.xor_self,Fin.xor_zero]
private lemma mem (g : WGGrade) (u : WGLabel) : u ∈ items g ↔ wgGrade u = g := by
  rcases u with ⟨i,k⟩; simp [items,allLab,ax,wgGrade]; exact xx _ _ _
def enum (g : WGGrade) : Fin (items g).length ≃ WGFiber g := (List.Nodup.getEquiv (items g) (nd g)).trans (Equiv.subtypeEquivRight (mem g))
theorem block_size (g : WGGrade) : Fintype.card (WGFiber g) = expected g := by rw [←Fintype.card_congr (enum g),Fintype.card_fin,sizes]
def entry (u v : WGLabel) : ℤ := (if u=v then 3456 else 0) - tfWeight v.1 * ((tfInvRow u.2).map (fun c => c.2 * cross u.1 v.1 v.2 c.1)).sum
lemma entry_eq (u v : WGLabel) : entry u v = wgMatrixInt u v := by simp only [entry,wgMatrixInt,Matrix.of_apply,wgDualCross,cross_eq]
def rows (g : WGGrade) : List (List ℤ) := let L := items g; L.map (fun u => L.map (entry u))
def step (M : List (List ℤ)) (s t : ℤ) (x : List ℤ) := M.zipWith (fun row a => s*(row.zipWith (·*·) x).sum - t*a) x
def check (g : WGGrade) := let M := rows g; let x := (List.range M.length).map (fun i => (2^100:ℤ)^i); let y := step M 1 0 (step M 6 (5*3456) (step M 27 (29*3456) (step M 3 (5*3456) x))); decide (M.length≤128) && M.all (fun r => r.all (fun a => decide (a.natAbs≤8192))) && y.all (· == 0)
private def asList {n} (m : Mat n) := List.ofFn (fun i => List.ofFn (m i))
private lemma zipFns {α β γ} (F : α → β → γ) : ∀ {n} (f : Fin n → α) (g : Fin n → β), (List.ofFn f).zipWith F (List.ofFn g) = List.ofFn (fun i => F (f i) (g i)) := by
  intro n; induction n with
  | zero => intros; rfl
  | succ n ih => intro f g; rw [List.ofFn_succ,List.ofFn_succ,List.zipWith_cons_cons,List.ofFn_succ,ih]
private lemma step_eq {n} (m : Mat n) (s t : ℤ) (v : Fin n → ℤ) : step (asList m) s t (List.ofFn v) = List.ofFn ((s • m-t • 1).mulVec v) := by
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]; unfold step asList; rw [zipFns]; congr 1; funext i
  simp only [zipFns,List.sum_ofFn,Pi.sub_apply,Pi.smul_apply]; rfl
private lemma rangeFn (n : ℕ) : List.range n = List.ofFn (fun i : Fin n => i.val) := by apply List.ext_getElem <;> simp
private def mtrx (g : WGGrade) : Mat (items g).length := Matrix.of (fun i j => entry ((items g).get i) ((items g).get j))
private lemma rows_eq (g : WGGrade) : rows g = asList (mtrx g) := by
  unfold rows asList mtrx
  conv_lhs => rw [←List.ofFn_getElem (xs:=items g)]
  simp only [List.map_ofFn,Function.comp_def,List.get_eq_getElem]; rfl
private lemma boundz (x : ℤ) (h : x.natAbs ≤ 8192) : |x| ≤ 8192 := by rw [←Int.natCast_natAbs]; exact_mod_cast h
attribute [local irreducible] items wgIP entry
set_option maxHeartbeats 700000 in
theorem check_sound (g : WGGrade) (h : check g = true) : wgIP (wgBlock g) = 0 := by
  let m := mtrx g
  let n := (items g).length
  have hh := h
  simp only [check,rows_eq,asList,List.length_ofFn,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with ⟨⟨hs,hb⟩,hp⟩
  have bound : Bound m 8192 := by
    intro i j
    have hi := List.all_eq_true.mp hb (List.ofFn (m i)) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have hj := List.all_eq_true.mp hi (m i j) (List.mem_ofFn.mpr ⟨j,rfl⟩)
    exact boundz _ (of_decide_eq_true hj)
  change ((step (asList m) 1 0 (step (asList m) 6 _ (step (asList m) 27 _ (step (asList m) 3 _ ((List.range n).map _))))).all _) = true at hp
  rw [rangeFn,List.map_ofFn] at hp
  simp only [step_eq,Function.comp_def,one_smul,zero_smul,sub_zero,Matrix.mulVec_mulVec] at hp
  have hz : (wgIP m).mulVec (fun i => (2^100:ℤ)^i.val) = 0 := by
    funext i
    apply beq_iff_eq.mp (List.all_eq_true.mp hp _ (List.mem_ofFn.mpr ⟨i,?_⟩))
    unfold wgIP; rw [mul_assoc ((6:ℤ) • m - _)]
  have hm := packedSound m hs bound hz
  let R := Matrix.reindexRingEquiv ℤ (enum g).symm
  have eqm : R (wgBlock g) = m := by ext i j; change wgMatrixInt _ _ = entry _ _; rw [entry_eq]; rfl
  apply R.injective
  change R.toRingHom (wgIP (wgBlock g)) = R.toRingHom 0
  have e : R.toRingHom (wgBlock g) = m := eqm
  unfold wgIP at hm ⊢; simp only [map_mul,map_sub,map_one,map_zsmul,map_zero,e]; exact hm
end E6InstantonComplex.WGPacked
