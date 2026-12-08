import Lemmas.PackedCentralTrace
import Lemmas.PackedCentralSpace
open private triLI from Lemmas.SparseElimination
namespace E7Spin12Sp1InstantonComplex.PackedFour.Cert
open Polynomial RankCert
def walk : Table → List Code → List (List ℕ) → Option Table
  | t,[],[] => some t
  | t,x::xs,l::ls => (guided t l x).bind (fun s => walk s xs ls)
  | _,_,_ => none
lemma walk_sound (ix : ℕ → ℕ) (rs : List Row) {t s : Table} {ls} (h : walk t (rs.map (code ix)) ls = some s) (ht : Tri t) : Tri s ∧ ∀ S, Cert.Fits S s ↔ Cert.Fits S t ∧ ∀ r ∈ rs, pv (poly ix r) ∈ S := by
  induction rs generalizing t ls with
  | nil => cases ls with | nil => cases h; simp [ht] | cons => contradiction
  | cons r rs ih =>
    cases ls with
    | nil => contradiction
    | cons l ls => simp only [List.map_cons,walk] at h; cases hh : guided t l (code ix r) with
                   | none => simp [hh] at h
                   | some u => rw [hh] at h; obtain ⟨hu,hS⟩ := guided_sound hh (repr ix r) ht; obtain ⟨hv,hT⟩ := ih h hu; refine ⟨hv,?_⟩; intro S; rw [hT,hS]; simp [and_assoc]
def traceCheck (cs : List Code) (ls : List (List ℕ)) := (walk ∅ cs ls).map Std.TreeMap.size
lemma traceCheck_sound (ix : ℕ → ℕ) (hi : Function.Injective ix) (rs : List Row) {ls n} (hc : traceCheck (rs.map (code ix)) ls = some n) : Module.finrank ℂ (space rs) = n := by
  unfold traceCheck at hc; cases h : walk ∅ (rs.map (code ix)) ls with
  | none => simp [h] at hc
  | some t =>
    simp only [h,Option.map_some,Option.some.injEq] at hc; subst n
    have H := walk_sound ix rs h (by intro k x h; simp at h)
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
