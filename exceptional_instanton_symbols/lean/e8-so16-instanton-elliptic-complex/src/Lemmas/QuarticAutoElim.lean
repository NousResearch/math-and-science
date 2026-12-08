import Lemmas.QuarticSparseScan
import Lemmas.DeletedAssemblyPending
namespace E8So16InstantonComplex
open QuarticSparse Sparse
private def qauto : ℕ → List Cache → Option ℕ
 | 0,X => if X.all (fun a => a.row.isEmpty) then some 0 else none
 | t+1,X => match X.find? (fun p => !p.row.isEmpty) with
   | none => some 0
   | some p => match p.row.head? with
     | none => none
     | some (i,_) => if atKey p i = 0 then none else (qauto t ((X.map (killCache i p)).filter (fun x => !x.row.isEmpty))).map Nat.succ
private lemma projfilter (l : List Cache) : (l.filter (fun x => !x.row.isEmpty)).map Cache.row = (l.map Cache.row).filter (fun x => !x.isEmpty) := by rw [List.filter_map]; rfl
private lemma projkill (i p) (l : List Cache) : (l.map (killCache i p)).map Cache.row = (l.map Cache.row).map (kill i p.row) := by induction l <;> simp_all only [List.map_nil,List.map_cons,kill_ok]
private lemma qauto_ok (t) (X : List Cache) (r) (h : qauto t X = some r) : Module.finrank ℂ (space (X.map Cache.row)) = r := by
  induction t generalizing X r with
  | zero => apply replay_sound []; simpa [qauto,replay,List.all_map,Function.comp_def] using h
  | succ t ih =>
    rw [qauto] at h; split at h
    · rename_i he; have e := List.find?_eq_none.mp he; simp only [Option.some.injEq] at h; subst r
      apply replay_sound []; simp only [replay,List.all_map,Function.comp_def]; rw [ite_eq_left]; exact List.all_eq_true.mpr (by simpa using e)
    · rename_i p he; split at h
      · contradiction
      · rename_i i z ha; split at h
        · contradiction
        · rename_i hn; cases hv : qauto t ((X.map (killCache i p)).filter (fun x => !x.row.isEmpty)) with
          | none => simp [hv] at h
          | some v => simp [hv] at h; subst r
                      have hp := List.mem_of_find?_eq_some he
                      rw [at_ok] at hn
                      rw [kill_rank i p.row (X.map Cache.row) (List.mem_map_of_mem hp) hn]
                      have hh := ih _ _ hv
                      rw [projfilter,trim_space,projkill] at hh
                      exact congrArg (· + 1) hh

def quarticAuto (d w) (r : ℕ) := qauto r ((fastInput d w).map boxed)
theorem quartic_auto_rank (d w r) (h : quarticAuto d w r = some r) : qRank d w = r := by
  rw [qRank,rank_input,← fast_eq,mat_rank_space]
  have he : ∀ l : List (Row Size), (l.map boxed).map Cache.row = l := by intro l; induction l <;> simp_all [boxed]
  have hh := qauto_ok r ((fastInput d w).map boxed) r h
  rw [he] at hh; exact hh
set_option maxHeartbeats 4000000 in
example : quarticAuto true (deletedDecode8 6885952) 1 = some 1 := by decide +kernel
end E8So16InstantonComplex
