import Lemmas.QuartDelLoss292
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
open Sparse QuartSym CubicDictionary QuarticDictionary
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
private theorem kmod (t : IncTuple 4) : key t % 112 = (t.val 0).val := by
  change ((t.val 0).val + 112*pack (Fin.tail t.val)) %112 = _; have hh := (t.val 0).isLt; omega
private theorem packed (s : ZRow (IncTuple 4)) : cutR (encode (clip4 false s)) = encode (clip4 true s) := by
  induction s with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨t,v⟩; by_cases h : t.val 0 = 0
    · have h' : (t.val 0).val = 0 := by rw [h]; rfl
      simpa [cutR,encode,clip4,keep4,kmod,h,h'] using ih
    · have h' : (t.val 0).val ≠ 0 := fun e => h (Fin.ext e)
      simpa [cutR,encode,clip4,keep4,kmod,h,h'] using ih
private lemma vperm {r s : Row} (h : r.Perm s) : vec r = vec s := by funext j; exact congrArg (Int.cast : ℤ → ℂ) ((h.map (fun q : ℕ × ℤ => if q.1=j then q.2 else 0)).sum_eq)
private lemma colcut (p : SrcQ) : cutMap (vec (rt false p)) = vec (rt true p) := by
  rw [←vperm (row4_perm false false p),←vperm (row4_perm false true p),cut_vec]; exact congrArg vec (packed _)
private lemma srcCut (w : Nat) : (space (selRows false w)).map cutMap = space (selRows true w) := by
  unfold space; rw [Submodule.map_span]; congr 1; ext v; constructor
  · rintro ⟨_,⟨r,hr,rfl⟩,rfl⟩; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    refine ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
    by_cases hw : tagS p = w <;> simp [hw,colcut,show vec [] = 0 by ext; simp [vec,Sparse.val]]
  · rintro ⟨r,hr,rfl⟩; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    refine ⟨_,⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,rfl⟩,?_⟩
    by_cases hw : tagS p = w <;> simp [hw,colcut,show vec [] = 0 by ext; simp [vec,Sparse.val]]
lemma cutBlock (w : Nat) : (space (quartBlock false w)).map cutMap = space (quartBlock true w) := by rw [←chart_space,←chart_space,srcCut]
lemma lossU {w : Nat} (hz : (lost w).all (fun r => (cutR r).isEmpty) = true) : blockRank true w + Module.finrank ℂ (space (lost w)) ≤ blockRank false w := by
  let rs := quartBlock false w; let S := space rs
  have : Module.Finite ℂ S := Module.Finite.span_of_finite ℂ (rs.finite_toSet.image vec)
  have he : S.map cutMap = space (quartBlock true w) := cutBlock w
  have hfull : space (MP.rows false w) = S := ((blockEq false w).trans (congrArg space (MP.same false w))).symm
  have hl : space (lost w) ≤ S ⊓ cutMap.ker := by
    apply Submodule.span_le.mpr; rintro _ ⟨r,hr,rfl⟩; refine ⟨hfull ▸ Submodule.subset_span ⟨r,lost_mem hr,rfl⟩,?_⟩
    change cutMap (vec r) = 0; rw [cut_vec,List.isEmpty_iff.mp (List.all_eq_true.mp hz _ hr)]; ext; simp [vec,Sparse.val]
  have eqn := (cutMap.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq S,Submodule.map_comap_subtype,he] at eqn
  change Module.finrank ℂ (space (quartBlock true w)) + _ ≤ Module.finrank ℂ S
  rw [←eqn]; exact Nat.add_le_add_left (Submodule.finrank_mono hl) _
lemma byU {w a n k f : Nat} (hr : valid false (a,f)) (he : canonFast false w = canonFast false a) (hz : (lost w).all (fun r => (cutR r).isEmpty) = true) (hk : k ≤ Module.finrank ℂ (space (lost w))) (hm : n ≤ blockRank true w) (hf : n+k=f) : valid true (w,n) := by
  apply le_antisymm _ hm
  have hw := canon_rank false w; have ha := canon_rank false a; rw [←fast_eq] at hw ha
  have hfull : blockRank false w = f := ((hw.symm.trans (congrArg (blockRank false) he)).trans ha).trans hr
  have b := lossU hz; rw [hfull,←hf] at b
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left hk _).trans b)
macro "upperGap" w:num a:num n:num k:num f:num h:term:max : tactic => `(tactic| apply byU (w:=$w) (a:=$a) (n:=$n) (k:=$k) (f:=$f) $h (by decide +kernel) (by decide +kernel) (smallBound (p:=97) (use:=eval% (mkSmall $w $k 97).1) (q:=eval% (mkSmall $w $k 97).2) (by decide +kernel)) _ rfl)
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
