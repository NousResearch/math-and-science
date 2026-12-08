import Lemmas.RankExteriorRows
import Lemmas.RankExactTable
namespace E6Su6Sp1InstantonComplex.RankBridge
open RankExterior
def pack : {k : ℕ} → (Fin k → U) → ℕ
| 0, _ => 0
| _+1,t => (t 0).val + 40 * pack (Fin.tail t)
def key {k} (t : IncTuple k) := pack t.val
private theorem pack_inj (k : ℕ) : Function.Injective (@pack k) := by
  induction k with
  | zero => intro a b _; funext i; exact i.elim0
  | succ k ih =>
    intro a b h; change (a 0).val+40*pack (Fin.tail a)=(b 0).val+40*pack (Fin.tail b) at h
    have hl := (a 0).isLt; have hr := (b 0).isLt
    change (a 0).val<40 at hl; change (b 0).val<40 at hr
    have ha : a 0=b 0 := Fin.ext (by omega)
    have hb := ih (show pack (Fin.tail a)=pack (Fin.tail b) by omega)
    funext j; exact Fin.cases ha (congrFun hb) j
private lemma kinj (k) : Function.Injective (@key k) := fun _ _ h => Subtype.ext (pack_inj k h)
def encode {k} (r : Row (IncTuple k)) : RankCert.Row := r.map (fun p => (key p.1,p.2))
private lemma pull {k} (r : Row (IncTuple k)) (a : IncTuple k) : RankCert.val (encode r) (key a) = val r a := by simp [RankCert.val,encode,val,List.map_map,Function.comp_def,(kinj k).eq_iff]
private lemma outside {k} (r : Row (IncTuple k)) (n : ℕ) (hn : n ∉ Set.range (@key k)) : RankCert.val (encode r) n=0 := by
  unfold RankCert.val; apply List.sum_eq_zero; intro z hz; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; simp [show key q.1 ≠ n from fun e => hn ⟨_,e⟩]
/-- Replacing tuples by base-40 natural keys preserves finrank exactly. -/
theorem compressed {k} {I : Type*} (r : I → Row (IncTuple k)) (js : List I) (cover : ∀ i, i ∈ js) : Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i a => (val (r i) a : ℂ)))) = Module.finrank ℂ (RankCert.space (js.map (fun i => encode (r i)))) := by
  classical
  let rs := js.map (fun i => encode (r i))
  let S := RankCert.space rs
  let F := LinearMap.funLeft ℂ ℂ (@key k)
  have he : S.map F = Submodule.span ℂ (Set.range (fun i a => (val (r i) a : ℂ))) := by
    change (Submodule.span ℂ (RankCert.vec '' {q | q ∈ rs})).map F = _
    rw [Submodule.map_span]; congr 1; ext v; constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq; exact ⟨i,funext (fun a => congrArg (Int.cast : ℤ → ℂ) (pull _ a).symm)⟩
    · rintro ⟨i,rfl⟩; exact ⟨_,⟨_,List.mem_map_of_mem (cover i),rfl⟩,funext (fun a => congrArg (Int.cast : ℤ → ℂ) (pull _ a))⟩
  have hinj : Function.Injective (F.domRestrict S) := by
    intro a b hab; apply Subtype.ext; funext n
    by_cases hn : n ∈ Set.range (@key k)
    · obtain ⟨i,rfl⟩ := hn; exact congrFun hab i
    · let P := (LinearMap.proj (R:=ℂ) (φ:=fun _ : ℕ => ℂ) n).ker
      have hP : S ≤ P := by
        apply Submodule.span_le.mpr; rintro _ ⟨q,hq,rfl⟩; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
        change ((RankCert.val (encode (r i)) n : ℤ) : ℂ) = 0; simp [outside _ _ hn]
      exact (hP a.2).trans (hP b.2).symm
  rw [←he,←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj hinj]
def ids3 := (List.finRange 38).flatMap (fun g => (List.finRange 40).map (fun i => (i,g)))
def ids4 := (List.finRange 38).flatMap (fun g => (List.finRange 40).flatMap (fun j => (List.finRange 40).map (fun i => (i,j,g))))
def rows3 := ids3.map (fun p => encode (row3 p))
def rows4 := ids4.map (fun p => encode (row4 p))
theorem cubic_rank {f n : ℕ} (h : RankCert.rank? f rows3 = some n) : Module.finrank ℂ C3a = n := by
  have hh : C3a = Submodule.span ℂ (Set.range (fun p t => (val (row3 p) t : ℂ))) := by simp only [row3_spec,cubic_span]
  rw [hh]; exact (compressed row3 ids3 (by rintro ⟨i,g⟩; simp [ids3])).trans (RankCert.table_rank h)
theorem quartic_rank {f n : ℕ} (h : RankCert.rank? f rows4 = some n) : Module.finrank ℂ C4a = n := by
  rw [quartic_sparse_span]; exact (compressed row4 ids4 (by rintro ⟨i,j,g⟩; simp [ids4])).trans (RankCert.table_rank h)
end E6Su6Sp1InstantonComplex.RankBridge
