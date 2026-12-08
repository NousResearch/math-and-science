import Lemmas.RelQuarticReps
import Lemmas.SplitEchelon
namespace F4Sp3Sp1InstantonComplex.RelQ
noncomputable section
private theorem anti {k} {A B : Submodule ℂ (CF (k+1))} (h : A ≤ B) (z : U → ℂ) : cRank B z ≤ cRank A z := by
  let w := cwedge (k:=k) z
  have h1 := (A.mkQ.comp w).finrank_range_add_finrank_ker
  have h2 := (B.mkQ.comp w).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at h1 h2
  have h3 := Submodule.finrank_mono (Submodule.comap_mono (f:=w) h)
  change Module.finrank ℂ (B.mkQ.comp w).range ≤ Module.finrank ℂ (A.mkQ.comp w).range
  omega
/-- A one-sided echelon cover, not necessarily a basis of the ideal, bounds the loss by the number of hit pivots. -/
theorem filtered_bound {n : ℕ} (d : U) (v : Fin n → IncTuple 4 → ℤ) (p : Fin n → IncTuple 4)
    (cover : C4a ≤ ZRows.spanC v) (diag : ∀ j, v j (p j) ≠ 0)
    (tri : ∀ j l : Fin n, j < l → v l (p j) = 0)
    (count : Fintype.card {j : Fin n // hasI d (p j)} ≤ 620) : 2305 ≤ cRank C4a (Pi.single d 1) := by
  classical
  let T := ZRows.spanC v
  let J := {j : Fin n // ¬hasI d (p j)}
  let m := Fintype.card J
  let e : Fin m ≃o J := Fintype.orderIsoFinOfCardEq J rfl
  let w (a : Fin m) (t : IncTuple 4) := if hasI d t then (0:ℤ) else v (e a).val t
  let q (a : Fin m) := p (e a).val
  have hi : LinearIndependent ℂ (fun a t => (w a t : ℂ)) := by
    apply zPivotLI _ q
    · intro a; simpa [w,q,(e a).property] using diag (e a).val
    · intro a b hab; have hh : (e a).val < (e b).val := e.strictMono hab
      simpa [w,q,(e a).property] using tri _ _ hh
  let D := T.map (erase d)
  have sub : ZRows.spanC w ≤ D := by
    apply Submodule.span_le.mpr; rintro _ ⟨a,rfl⟩
    refine ⟨(fun t => (v (e a).val t : ℂ)),Submodule.subset_span ⟨_,rfl⟩,?_⟩
    funext t; change (if hasI d t then (0:ℂ) else _) = (w a t : ℂ); by_cases h : hasI d t <;> simp [h,w]
  have hd : Module.finrank ℂ (ZRows.spanC w) ≤ Module.finrank ℂ D := Submodule.finrank_mono sub
  have hw : Module.finrank ℂ (ZRows.spanC w) = m := (finrank_span_eq_card hi).trans (Fintype.card_fin m)
  have ht : Module.finrank ℂ T ≤ n := (finrank_range_le_card (R:=ℂ) (fun j t => (v j t : ℂ))).trans_eq (Fintype.card_fin n)
  have hm : m = n - Fintype.card {j : Fin n // hasI d (p j)} := (Fintype.card_subtype_compl (fun j => hasI d (p j))).trans (by rw [Fintype.card_fin])
  have hh := hyperplane_rank T d
  change cRank T (Pi.single d 1) + Module.finrank ℂ T = Nat.choose 27 3 + Module.finrank ℂ D at hh
  norm_num [Nat.choose] at hh
  suffices hh' : 2305 ≤ cRank T (Pi.single d 1) from hh'.trans (anti cover _)
  omega
end
end F4Sp3Sp1InstantonComplex.RelQ
