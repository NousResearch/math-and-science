import Lemmas.Q4CertSources
import Lemmas.Q4CertMatrix
namespace E6Sp4InstantonComplex
def q4Four (a b c d : Fin 42) (h : a<b ∧ b<c ∧ c<d := by decide) : IncTuple 4 := ⟨![a,b,c,d], Fin.strictMono_iff_lt_succ.mpr (by intro j; fin_cases j; exact h.1; exact h.2.1; exact h.2.2)⟩
theorem q4_raw_injective : Function.Injective q4Raw := by rintro ⟨t,g⟩ ⟨s,h⟩ hh; have e : (t.val 0,t.val 1,g) = (s.val 0,s.val 1,h) := hh; simp only [Prod.mk.injEq] at e; obtain ⟨e0,e1,rfl⟩ := e; congr 1; apply Subtype.ext; funext j; fin_cases j <;> assumption
theorem q4_deleted_source (p : Q4Ix) (hp : p.1.val 0 = 0) : q4Col true p = 0 := by
  funext t; by_cases h : ∃ j,t.val j=0
  · simp [q4Col,erase,h]
  · change (if ∃ j,t.val j=0 then 0 else cwedge (Pi.single (p.1.val 0) 1) _ t) = 0
    rw [ite_eq_right h,hp]; simp only [cwedge,LinearMap.coe_mk,AddHom.coe_mk]; apply Finset.sum_eq_zero; intro j _
    have he : t.val j ≠ 0 := fun hh => h ⟨j,hh⟩
    simp [he]
private theorem single (w : Q4Weight) (p : Q4Ix) (t : IncTuple 4) (hx : q4Find (q4Pack w) = [q4Raw p]) (hw : q4Source p = w) (hp : p.1.val 0 = 0) (hn : q4Z4 false (q4Raw p) t ≠ 0) : Module.finrank ℂ (q4Block false w) = 1 ∧ Module.finrank ℂ (q4Block true w) = 0 := by
  have sub (d : Bool) : q4Block d w = Submodule.span ℂ {q4Col d p} := by
    apply congrArg (Submodule.span ℂ); ext a; constructor
    · rintro ⟨q,hq,rfl⟩; have hm := q4_src_cover q w hq; rw [hx,List.mem_singleton] at hm; have e : q=p := q4_raw_injective hm; subst q; rfl
    · rintro rfl; exact ⟨p,hw,rfl⟩
  have he : q4Col false p ≠ 0 := by intro hh; have z := q4Z4_spec false p t; rw [hh] at z; change (q4Z4 false (q4Raw p) t : ℂ) = 0 at z; exact hn (by exact_mod_cast z)
  rw [sub false,sub true,q4_deleted_source p hp]; exact ⟨finrank_span_singleton he,by simp⟩
set_option maxRecDepth 8192
def q4Both (w : Q4Weight) := Module.finrank ℂ (q4Block false w) = 1 ∧ Module.finrank ℂ (q4Block true w) = 0
theorem q4_singleton_ranks : q4Both ![4,2,2,0] ∧ q4Both ![4,2,1,1] ∧ q4Both ![3,3,2,0] ∧ q4Both ![3,3,1,1] := by
  refine ⟨single _ (q4Unraw (0,1,0) (by decide)) (q4Four 0 1 2 5) ?_ ?_ rfl ?_,single _ (q4Unraw (0,16,0) (by decide)) (q4Four 0 1 6 16) ?_ ?_ rfl ?_,single _ (q4Unraw (0,1,2) (by decide)) (q4Four 0 1 2 37) ?_ ?_ rfl ?_,single _ (q4Unraw (0,16,2) (by decide)) (q4Four 0 1 16 38) ?_ ?_ rfl ?_⟩ <;> decide +kernel
end E6Sp4InstantonComplex
