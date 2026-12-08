import Lemmas.RankExactTable
namespace E6Su6Sp1InstantonComplex.RankCert
open private fit_ins triLI vcons czero from Lemmas.RankExactTable
private def scaleM (a : ℤ) (xs : Row) : Row := if a = 1 then xs else xs.map fun p => (p.1, a*p.2)
private def putM (k : ℕ) (v : ℤ) (xs : Row) := if v=0 then xs else (k,v)::xs
private theorem valScaleM (a : ℤ) (xs : Row) (j : ℕ) : val (scaleM a xs) j = a*val xs j := by
  unfold scaleM; split
  · simp_all
  · induction xs with
    | nil => simp [val]
    | cons p xs ih => simp only [List.map_cons,vcons,ih]; split <;> ring
private theorem valPutM (k j : ℕ) (v : ℤ) (xs : Row) : val (putM k v xs) j = (if k=j then v else 0)+val xs j := by
  by_cases hv : v=0 <;> simp [hv,putM,vcons]
/-- The inner cursor consumes only right entries preceding the current left entry. -/
private def cursorM (a b : ℤ) (p : ℕ × ℤ) (ps : Row) (next : Row → Row) : Row → Row
  | [] => scaleM a (p::ps)
  | q::qs => if p.1 = q.1 then putM p.1 (a*p.2+b*q.2) (next qs) else if p.1 < q.1 then (p.1,a*p.2)::next (q::qs) else (q.1,b*q.2)::cursorM a b p ps next qs
/-- Fraction-free linear combination, with structural recursion on both cursors. -/
def mergeRows (a b : ℤ) : Row → Row → Row
  | [],ys => scaleM b ys
  | p::ps,ys => cursorM a b p ps (mergeRows a b ps) ys
private theorem valMerge (a b : ℤ) (xs ys : Row) (j : ℕ) : val (mergeRows a b xs ys) j = a*val xs j+b*val ys j := by
  induction xs generalizing ys with
  | nil => simp [mergeRows,valScaleM,show val [] j=0 from rfl]
  | cons p ps ih =>
    simp only [mergeRows]; induction ys with
    | nil => simp [cursorM,valScaleM,show val [] j=0 from rfl]
    | cons q qs rec =>
      simp only [cursorM]; split <;> rename_i h
      · rw [valPutM,ih,vcons,vcons]; rw [h]; split <;> ring
      · split
        · rw [vcons,ih,vcons p ps]; by_cases hj : p.1=j <;> simp [hj]
          ring
        · rw [vcons,rec,vcons q qs]; by_cases hj : q.1=j <;> simp [hj]
          ring
/-- Unit pivots and identical heads avoid gcd and integer division entirely. -/
private def pivotCoeffs (u v : ℤ) : ℤ × ℤ :=
  if u=1 then (1,-v) else if u = -1 then (1,v) else if u=v then (1,-1) else
  let g : ℤ := Int.gcd u v; (u/g,-(v/g))
private lemma pivot_eq (u v : ℤ) : (pivotCoeffs u v).1*v + (pivotCoeffs u v).2*u = 0 := by
  simp only [pivotCoeffs]; split_ifs with h h h <;> try solve | simp [h]
  let g : ℤ := Int.gcd u v
  have hu : u/g*g = u := Int.ediv_mul_cancel (Int.gcd_dvd_left u v)
  have hv : v/g*g = v := Int.ediv_mul_cancel (Int.gcd_dvd_right u v)
  change u/g*v + -(v/g)*u = 0
  calc _ = u/g*((v/g)*g) + -(v/g)*((u/g)*g) := congrArg₂ (·+·) (congrArg (u/g*·) hv.symm) (congrArg (-(v/g)*·) hu.symm)
       _ = 0 := by ring
private lemma cancelVec (u v : ℤ) (k : ℕ) (ps qs : Row) :
    vec (mergeRows (pivotCoeffs u v).1 (pivotCoeffs u v).2 ps qs) =
      ((pivotCoeffs u v).1:ℂ) • vec ((k,v)::ps) + ((pivotCoeffs u v).2:ℂ) • vec ((k,u)::qs) := by
  ext j; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,vec,←Int.cast_mul,←Int.cast_add,Int.cast_inj,valMerge,vcons]
  split <;> first | linear_combination -(pivot_eq u v) | ring
private def mergeRed (t : Tab) : ℕ → Row → Option Tab
  | 0,_ => none
  | _+1, [] => some t
  | f+1, (k,v)::ps => match t[k]? with
    | none => some (t.insert k ((k,v)::ps))
    | some [] => none
    | some ((j,u)::qs) => let c := pivotCoeffs u v
                          if k=j ∧ c.1 ≠ 0 then mergeRed t f (mergeRows c.1 c.2 ps qs) else none
private theorem mergeRed_spec (S : Submodule ℂ (ℕ → ℂ)) (t : Tab) (f : ℕ) (r : Row) (s : Tab) (hs : mergeRed t f r = some s) : Fits S s ↔ Fits S t ∧ vec r ∈ S := by
  induction f generalizing r with
  | zero => contradiction
  | succ f ih => cases r with
    | nil => cases hs; simp
    | cons p ps =>
      obtain ⟨k,v⟩ := p; unfold mergeRed at hs
      split at hs <;> rename_i hq
      · cases hs; exact fit_ins _ _ _ _ hq
      · contradiction
      · rename_i j u qs; dsimp only at hs; split at hs <;> rename_i h
        · obtain ⟨rfl,h⟩ := h; rw [ih _ hs]; apply and_congr_right; intro ht
          have hmem := ht _ _ hq
          rw [cancelVec,S.add_mem_iff_left (S.smul_mem _ hmem),S.smul_mem_iff (by exact_mod_cast h : ((pivotCoeffs u v).1:ℂ) ≠ 0)]
        · contradiction
private def pairRuns : List Row → List Row
  | [] => []
  | [r] => [r]
  | r::s::rs => mergeRows 1 1 r s :: pairRuns rs
private def fuseRuns : ℕ → List Row → Row
  | 0,rs => rs.flatten
  | _+1,[] => []
  | _+1,[r] => r
  | n+1,r::s::rs => fuseRuns n (mergeRows 1 1 r s :: pairRuns rs)
private def vRuns (rs : List Row) (j : ℕ) := (rs.map (val · j)).sum
private lemma vPair (rs : List Row) (j : ℕ) : vRuns (pairRuns rs) j = vRuns rs j := by
  induction rs using pairRuns.induct with
  | case1 | case2 => rfl
  | case3 r s rs ih => change val (mergeRows 1 1 r s) j + vRuns (pairRuns rs) j = val r j + (val s j + vRuns rs j); simp [ih,valMerge,add_assoc]
private lemma vFlat (rs : List Row) (j : ℕ) : val rs.flatten j = vRuns rs j := by simp [vRuns,val,List.map_flatten,List.sum_flatten,Function.comp_def,List.map_map]
private lemma vFuse (n : ℕ) (rs : List Row) (j : ℕ) : val (fuseRuns n rs) j = vRuns rs j := by
  induction n generalizing rs with
  | zero => exact vFlat rs j
  | succ n ih => cases rs with
    | nil => rfl
    | cons r rs => cases rs with
      | nil => simp [fuseRuns,vRuns]
      | cons s rs => rw [fuseRuns,ih]; change val (mergeRows 1 1 r s) j + vRuns (pairRuns rs) j = val r j + (val s j + vRuns rs j); simp [vPair,valMerge,add_assoc]
private def quickOrder : Row → Bool
  | [] => true
  | [p] => p.2 != 0
  | p::q::rs => p.2 != 0 && p.1 < q.1 && quickOrder (q::rs)
/-- Strictly sorted signed rows pass straight through; otherwise use bottom-up merge sort, adding duplicates in the same pass. -/
private def normR (r : Row) : Row := if quickOrder r then r else fuseRuns r.length (r.map (fun p => putM p.1 p.2 []))
private lemma vecNorm (r : Row) : vec (normR r) = vec r := by
  ext j; apply congrArg Int.cast; unfold normR; split
  · rfl
  · rw [vFuse]; simp only [vRuns,List.map_map,Function.comp_def,valPutM,show val [] j=0 from rfl,add_zero]; rfl
private def mergeBuild (f : ℕ) : Tab → List Row → Option Tab
  | t,[] => some t
  | t,r::rs => (mergeRed t f (normR r)).bind (fun s => mergeBuild f s rs)
private theorem mergeBuild_spec (S : Submodule ℂ (ℕ → ℂ)) (f : ℕ) (rs : List Row) (t s : Tab) (hb : mergeBuild f t rs = some s) : Fits S s ↔ Fits S t ∧ ∀ r ∈ rs, vec r ∈ S := by
  induction rs generalizing t with
  | nil => cases hb; simp
  | cons r rs ih =>
    unfold mergeBuild at hb; cases h : mergeRed t f (normR r) with
    | none => simp [h] at hb
    | some u => rw [h] at hb; rw [ih u hb,mergeRed_spec S t _ _ u h]; simp only [vecNorm,List.mem_cons,forall_eq_or_imp,and_assoc]
/-- Return a rank only if all operations finish and the resulting table is triangular. -/
def mergeRank? (f : ℕ) (rs : List Row) : Option ℕ := (mergeBuild f ∅ rs).bind (fun t => if good t then some t.size else none)
theorem merge_rank {rs : List Row} {f n : ℕ} (h : mergeRank? f rs = some n) : Module.finrank ℂ (space rs) = n := by
  unfold mergeRank? at h; cases hb : mergeBuild f ∅ rs with
  | none => simp [hb] at h
  | some t =>
    rw [hb] at h; dsimp only [Option.bind] at h; split at h <;> rename_i hg
    · cases h
      let p : Fin t.keys.length → ℕ := t.keys.get
      let v (i : Fin t.keys.length) := val t[p i]!
      have ht : t.keys.Pairwise (· < ·) := (Std.TreeMap.ordered_keys (t:=t)).imp fun e => Nat.compare_eq_lt.mp e
      have H (i : Fin t.keys.length) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hg (p i) (t.keys.get_mem i))
      have li := triLI v p (fun i => of_decide_eq_true (H i).1) (by
        intro i j hij; apply List.sum_eq_zero; intro z hz; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
        have hl : p j ≤ q.1 := of_decide_eq_true (List.all_eq_true.mp (H j).2 _ hq)
        have hl' : p i < p j := List.pairwise_iff_get.mp ht i j hij
        simp [show q.1 ≠ p i by omega])
      let S := Submodule.span ℂ (Set.range (fun i => vec t[p i]!))
      have emp (R : Submodule ℂ (ℕ → ℂ)) : Fits R ∅ := by intro k r hr; simp at hr
      have hfit : Fits S t := by
        intro k r hr; have hm := (Std.TreeMap.getElem?_eq_some_iff.mp hr).choose
        obtain ⟨i,hi⟩ := List.mem_iff_get.mp (Std.TreeMap.mem_keys.mpr hm); change p i=k at hi
        apply Submodule.subset_span; refine ⟨i,?_⟩; change vec t[p i]! = vec r; rw [hi]; exact congrArg vec (Option.some.inj ((Std.TreeMap.getElem?_eq_some_getElem! hm).symm.trans hr))
      have hle : space rs ≤ S := Submodule.span_le.mpr (by rintro _ ⟨r,hr,rfl⟩; exact ((mergeBuild_spec S f rs _ _ hb).mp hfit).2 r hr)
      have hfit' : Fits (space rs) t := (mergeBuild_spec _ f rs _ _ hb).mpr ⟨emp _,fun r hr => Submodule.subset_span ⟨r,hr,rfl⟩⟩
      have hge : S ≤ space rs := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hfit' (p i) _ (Std.TreeMap.getElem?_eq_some_getElem! (Std.TreeMap.mem_keys.mp (t.keys.get_mem i))))
      rw [le_antisymm hle hge]; exact (finrank_span_eq_card li).trans (Fintype.card_fin _ |>.trans Std.TreeMap.length_keys)
    · contradiction
example : mergeRank? 16 [[(2,3),(0,6),(0,-2)],[(0,6),(1,3)],[(2,3),(0,4)],[(8,0)]] = some 2 := by decide +kernel
example : mergeRank? 1 [[(0,1)],[(0,2)]] = none := by decide +kernel
end E6Su6Sp1InstantonComplex.RankCert
