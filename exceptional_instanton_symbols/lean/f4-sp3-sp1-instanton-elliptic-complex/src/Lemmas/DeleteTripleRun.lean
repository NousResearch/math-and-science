import Lemmas.DeleteTripleCodes
namespace F4Sp3Sp1InstantonComplex.DeleteRank
open FourElim
abbrev key (t : IncTuple 3) : ℕ := 784*(t.val 0).val+28*(t.val 1).val+(t.val 2).val
def valid (n : ℕ) := ∃ t : IncTuple 3, key t = n
private theorem is_valid (a b c : ℕ) (hab : a<b) (hbc : b<c) (hc : c<28) : valid (784*a+28*b+c) := by
  let x : Fin 28 := ⟨a,by omega⟩; let y : Fin 28 := ⟨b,by omega⟩; let z : Fin 28 := ⟨c,hc⟩
  exact ⟨⟨![x,y,z],Fin.strictMono_iff_lt_succ.mpr (by intro j; fin_cases j; exact hab; exact hbc)⟩,rfl⟩
private theorem bounds : ∀ (g : Fin 24) (p : ℕ × ℤ), p ∈ pairRow g → p.1/28 < p.1%28 := by
  intro g; have H : ∀ (g : Fin 24), (pairRow g).all (fun p => decide (p.1/28 < p.1%28)) = true := by decide +kernel
  intro p hp; exact of_decide_eq_true (List.all_eq_true.mp (H g) p hp)
private theorem supp (d : Fin 28) (p : DI) (n : ℕ) (hn : ¬valid n) : val (codes3 d.val p.1.val p.2) n = 0 := by
  apply List.sum_eq_zero; intro z hz; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
  change (if q.1=n then q.2 else 0) = 0
  apply ite_eq_right; intro h; apply hn; rw [←h]
  obtain ⟨s,hs,eq⟩ := List.mem_filterMap.mp hq; have hb := bounds p.2 s hs; have hm := Nat.mod_lt s.1 (by decide : 0<28)
  unfold put3 at eq; dsimp only at eq
  split at eq <;> try contradiction
  split at eq
  · cases eq; exact is_valid _ _ _ (by assumption) hb hm
  · split at eq <;> cases eq
    · exact is_valid _ _ _ (by omega) (by assumption) hm
    · exact is_valid _ _ _ hb (by omega) p.1.isLt
noncomputable def extend3 : CF 3 →ₗ[ℂ] (ℕ → ℂ) := by classical exact LinearMap.pi fun n => if h : valid n then LinearMap.proj h.choose else 0
abbrev srcZ (d : Fin 28) (p : DI) := fun n => val (codes3 d.val p.1.val p.2) n
private theorem er_span (d : Fin 28) : C3a.map (erase d) = ZRows.spanC (deletedZ d) := by
  rw [z_rows_spec.1,Submodule.map_span,←Set.range_comp]; congr 2; funext p t
  change (if ∃ j,t.val j=d then 0 else (zThree p t : ℂ)) = ((if ∃ j,t.val j=d then 0 else zThree p t : ℤ) : ℂ)
  split <;> simp
private theorem extend_spec (d : Fin 28) (p : DI) : extend3 (fun t => (deletedZ d p t : ℂ)) = fun n => (srcZ d p n : ℂ) := by
  classical
  ext n; by_cases h : valid n
  · simp only [extend3,LinearMap.pi_apply,dite_eq_left h,LinearMap.proj_apply]; rw [←codes3_spec]; exact congrArg (fun k => (srcZ d p k : ℂ)) h.choose_spec
  · simp [extend3,h,srcZ,supp d p n h]
def fullRows (d : Fin 28) := keys3.map (fun p => codes3 d.val p.1.val p.2)
def fullRank (d : Fin 28) := FourElim.run (fullRows d).length (fullRows d)
theorem deletion_run_eq (d : Fin 28) : Module.finrank ℂ (C3a.map (erase d)) = fullRank d := by
  have H : ZRows.Certificate (srcZ d) (fullRank d) := by
    apply FourElim.transfer (w:=FourElim.family (fullRows d)) _ _ (FourElim.run_sound _ _ rfl)
    · rintro ⟨i,g⟩; apply FourElim.generator (FourElim.family (fullRows d)) ⟨_,List.mem_map_of_mem (by simp [keys3] : (i,g) ∈ keys3)⟩
    · rintro ⟨s,hs⟩; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs; exact FourElim.generator (srcZ d) p
  have hr := sparse_echelon_sound H
  rw [er_span]
  have he : (ZRows.spanC (deletedZ d)).map extend3 = ZRows.spanC (srcZ d) := by
    rw [ZRows.spanC,Submodule.map_span,←Set.range_comp]; congr 2; funext p; exact extend_spec d p
  have hl := Submodule.finrank_map_le extend3 (ZRows.spanC (deletedZ d))
  rw [he,hr] at hl
  let pull : (ℕ → ℂ) →ₗ[ℂ] CF 3 := LinearMap.pi (fun t => LinearMap.proj (key t))
  have hh : (ZRows.spanC (srcZ d)).map pull = ZRows.spanC (deletedZ d) := by
    rw [ZRows.spanC,Submodule.map_span,←Set.range_comp]; congr 2; funext p t; exact congrArg (Int.cast : ℤ → ℂ) (codes3_spec d p t)
  have : Module.Finite ℂ (ZRows.spanC (srcZ d)) := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hu := Submodule.finrank_map_le pull (ZRows.spanC (srcZ d)); rw [hh,hr] at hu
  exact Nat.le_antisymm hu hl
end F4Sp3Sp1InstantonComplex.DeleteRank
