import Lemmas.PackedCentralRed
open private triLI vcons from Lemmas.SparseElimination
namespace E7Spin12Sp1InstantonComplex.PackedFour.Cert
open Polynomial RankCert
def build (f : ℕ) : Table → List Code → Option Table
  | t,[] => some t
  | t,x::xs => (Cert.red t f x).bind (fun s => build f s xs)
lemma build_sound {f : ℕ} (ix : ℕ → ℕ) (rs : List Row) {t s : Table} (h : build f t (rs.map (code ix)) = some s) (ht : Tri t) : Tri s ∧ ∀ S, Cert.Fits S s ↔ Cert.Fits S t ∧ ∀ r ∈ rs, pv (poly ix r) ∈ S := by
  induction rs generalizing t with
  | nil => cases h; simp [ht]
  | cons r rs ih =>
    simp only [List.map_cons,build] at h; cases hh : Cert.red t f (code ix r) with
    | none => simp [hh] at h
    | some u => rw [hh] at h; obtain ⟨hu,hS⟩ := red_sound hh (repr ix r) ht; obtain ⟨hv,hT⟩ := ih h hu; refine ⟨hv,?_⟩; intro S; rw [hT,hS]; simp [and_assoc]
private lemma pull (ix : ℕ → ℕ) (hi : Function.Injective ix) (r : Row) (k : ℕ) : (poly ix r).coeff (ix k) = val r k := by
  induction r with
  | nil => simp [poly,val]
  | cons q r ih => obtain ⟨j,v⟩ := q; simp only [poly,coeff_add,coeff_monomial,vcons,ih]; simp [hi.eq_iff,eq_comm]
private lemma out (ix : ℕ → ℕ) (r : Row) {k : ℕ} (hk : k ∉ Set.range ix) : (poly ix r).coeff k = 0 := by
  induction r with
  | nil => simp [poly]
  | cons q r ih => obtain ⟨j,v⟩ := q; have hn : ix j ≠ k := fun e => hk ⟨_,e⟩; simp [poly,coeff_monomial,hn,ih]
def pspan (ix : ℕ → ℕ) (rs : List Row) := Submodule.span ℂ ((pv ∘ poly ix) '' {r | r ∈ rs})
lemma dim_eq (ix : ℕ → ℕ) (hi : Function.Injective ix) (rs : List Row) : Module.finrank ℂ (space rs) = Module.finrank ℂ (pspan ix rs) := by
  let T := pspan ix rs; let F := LinearMap.funLeft ℂ ℂ ix
  have he : T.map F = space rs := by
    change (Submodule.span _ _).map _ = Submodule.span _ _; rw [Submodule.map_span]; congr 1; rw [Set.image_image]; congr 1; funext r k; exact congrArg Int.cast (pull _ hi _ k)
  have hinj : Function.Injective (F.domRestrict T) := by
    intro a b hab; apply Subtype.ext; funext n; by_cases hn : n ∈ Set.range ix
    · obtain ⟨k,rfl⟩ := hn; exact congrFun hab k
    · let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : ℕ => ℂ) n).ker
      have hp : T ≤ P := by
        apply Submodule.span_le.mpr; rintro _ ⟨r,_,rfl⟩; change ((poly ix r).coeff n : ℂ) = 0; exact_mod_cast out ix r hn
      exact (hp a.2).trans (hp b.2).symm
  rw [←he,←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj hinj]
def rankCheck (f : ℕ) (cs : List Code) := (Cert.build f ∅ cs).map Std.TreeMap.size
lemma rankCheck_sound (ix : ℕ → ℕ) (hi : Function.Injective ix) (rs : List Row) {f n : ℕ} (hc : rankCheck f (rs.map (code ix)) = some n) : Module.finrank ℂ (space rs) = n := by
  unfold rankCheck at hc; cases h : Cert.build f ∅ (rs.map (code ix)) with
  | none => simp [h] at hc
  | some t =>
    simp only [h,Option.map_some,Option.some.injEq] at hc; subst n
    have H := build_sound ix rs h (by intro k x h; simp at h)
    let p : Fin t.keys.length → ℕ := t.keys.get
    let v : Fin t.keys.length → ℕ → ℤ := fun i j => (dec t[p i]!).coeff j
    have ht : t.keys.Pairwise (· < ·) := (Std.TreeMap.ordered_keys (t:=t)).imp fun e => Nat.compare_eq_lt.mp e
    have mem (i : Fin t.keys.length) : p i ∈ t := Std.TreeMap.mem_keys.mp (t.keys.get_mem i)
    have hp (i : Fin t.keys.length) := (H.1 (p i) _ (Std.TreeMap.getElem?_eq_some_getElem! (mem i))).2
    have li := triLI v p (fun i => (hp i).1) (fun i j hh => (hp j).2 _ (List.pairwise_iff_get.mp ht i j hh))
    let S := Submodule.span ℂ (Set.range (fun i => pv (dec t[p i]!)))
    have emp (R : Submodule ℂ CV) : Cert.Fits R ∅ := by intro k x h; simp at h
    have hs : Cert.Fits S t := by
      intro k x hx; refine ⟨(H.1 _ _ hx).1,?_⟩; have hm := (Std.TreeMap.getElem?_eq_some_iff.mp hx).choose
      obtain ⟨i,hi'⟩ := List.mem_iff_get.mp (Std.TreeMap.mem_keys.mpr hm); change p i=k at hi'; apply Submodule.subset_span; refine ⟨i,?_⟩; change pv (dec t[p i]!) = pv (dec x); rw [hi']; exact congrArg (pv ∘ dec) (Option.some.inj ((Std.TreeMap.getElem?_eq_some_getElem! hm).symm.trans hx))
    have hle : pspan ix rs ≤ S := Submodule.span_le.mpr (by rintro _ ⟨r,hr,rfl⟩; exact ((H.2 S).mp hs).2 r hr)
    have hfit : Cert.Fits (pspan ix rs) t := (H.2 _).mpr ⟨emp _,fun r hr => Submodule.subset_span ⟨r,hr,rfl⟩⟩
    have hge : S ≤ pspan ix rs := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (hfit (p i) _ (Std.TreeMap.getElem?_eq_some_getElem! (mem i))).2)
    rw [dim_eq ix hi,le_antisymm hle hge]; exact (finrank_span_eq_card li).trans (Fintype.card_fin _ |>.trans Std.TreeMap.length_keys)
end E7Spin12Sp1InstantonComplex.PackedFour.Cert
