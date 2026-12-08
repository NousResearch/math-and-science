import Lemmas.QcCert
namespace E7Su8InstantonComplex.QcPacked.Drop
open LowRankCert
noncomputable instance spaceFinite (m : List Row) : Module.Finite ℂ (space m) := Module.Finite.span_of_finite ℂ (m.finite_toSet.image vec)
def project (d : Std.TreeMap ℕ ℕ) (r : Row) : Row := r.filterMap fun (j,v) => (d[j]?).map (fun a => (a,v))
def minor (m : List Row) (p : List (ℕ × ℕ)) : List Row := let d := Std.TreeMap.ofList (p.map Prod.snd |>.zipIdx); (p.filterMap (fun x => m[x.1]?)).map (project d)
private lemma iadd (P : Prop) [Decidable P] (x y : ℂ) : (if P then x+y else 0) = (if P then x else 0) + (if P then y else 0) := by split <;> simp
private def restrictMap (d : Std.TreeMap ℕ ℕ) (s : Finset ℕ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun x a := ∑ j ∈ s, if d[j]? = some a then x j else 0
  map_add' x y := by ext a; change (∑ j ∈ s, if d[j]? = some a then x j + y j else _) = _; simp only [iadd,Finset.sum_add_distrib,Pi.add_apply]
  map_smul' c x := by ext a; change (∑ j ∈ s, if d[j]? = some a then c * x j else _) = c * _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; split <;> simp
private lemma vcons (p : ℕ × ℤ) (r : Row) (a : ℕ) : vec (p::r) a = (if p.1=a then (p.2:ℂ) else 0) + vec r a := by simp [vec,val,List.map_cons,List.sum_cons]
private lemma project_vec (d : Std.TreeMap ℕ ℕ) (s : Finset ℕ) (r : Row) (h : ∀ p ∈ r, p.1 ∈ s) : vec (project d r) = restrictMap d s (vec r) := by
  induction r with
  | nil => ext a; simp [project,vec,val,restrictMap]
  | cons q r ih =>
    obtain ⟨j,v⟩ := q
    have hj := h (j,v) (by simp)
    specialize ih (fun p hp => h p (by simp [hp]))
    funext a
    have hs : (∑ i ∈ s, if d[i]? = some a then (if j=i then (v:ℂ) else 0) else 0) = if d[j]? = some a then (v:ℂ) else 0 := by
      rw [Finset.sum_eq_single j]; simp; intro b _ hb; simp [Ne.symm hb]; simp [hj]
    change _ = ∑ i ∈ s, if d[i]? = some a then vec ((j,v)::r) i else 0
    simp only [vcons,iadd,Finset.sum_add_distrib]; rw [hs]; change _ = _ + restrictMap d s (vec r) a; rw [←ih]
    cases e : d[j]? with
    | none => simp [project,e]
    | some b => simp [project,e,vcons]
theorem minor_le (m : List Row) (p : List (ℕ × ℕ)) : Module.finrank ℂ (space (minor m p)) ≤ Module.finrank ℂ (space m) := by
  let d := Std.TreeMap.ofList (p.map Prod.snd |>.zipIdx)
  let s := (m.flatMap (fun r => r.map Prod.fst)).toFinset
  let f := restrictMap d s
  have : Module.Finite ℂ ((space m).map f) := Module.Finite.map _ _
  refine (Submodule.finrank_mono (t:=(space m).map f) (s:=space (minor m p)) ?_).trans (Submodule.finrank_map_le f _)
  apply Submodule.span_le.mpr; rintro _ ⟨r,hr,rfl⟩
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hq
  have hqm : q ∈ m := List.mem_of_getElem? hi
  refine ⟨vec q,Submodule.subset_span ⟨q,hqm,rfl⟩,?_⟩
  exact (project_vec d s q (by intro a ha; simp [s]; exact ⟨q,hqm,a.2,ha⟩)).symm
end E7Su8InstantonComplex.QcPacked.Drop
