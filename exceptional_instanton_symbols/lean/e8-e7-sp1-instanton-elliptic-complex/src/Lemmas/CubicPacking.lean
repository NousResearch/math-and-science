import Lemmas.CubicDictionary
namespace E8E7Sp1InstantonComplex.CubicDictionary
def pack : {k : ℕ} → (Fin k → U) → ℕ
| 0, _ => 0
| _+1,t => (t 0).val + 112 * pack (Fin.tail t)
def key {k} (t : IncTuple k) := pack t.val
private theorem pack_inj (k : ℕ) : Function.Injective (@pack k) := by
  induction k with
  | zero => intro a b _; funext i; exact i.elim0
  | succ k ih =>
    intro a b h; change (a 0).val+112*pack (Fin.tail a)=(b 0).val+112*pack (Fin.tail b) at h
    have hl := (a 0).isLt; have hr := (b 0).isLt
    change (a 0).val<112 at hl; change (b 0).val<112 at hr
    have ha : a 0=b 0 := Fin.ext (by omega)
    have hb := ih (show pack (Fin.tail a)=pack (Fin.tail b) by omega)
    funext j; exact Fin.cases ha (congrFun hb) j
private lemma kinj (k) : Function.Injective (@key k) := fun _ _ h => Subtype.ext (pack_inj k h)
def encode {k} (r : ZRow (IncTuple k)) : Sparse.Row := r.map (fun p => (key p.1,p.2))
private lemma pull {k} (r : ZRow (IncTuple k)) (a : IncTuple k) : Sparse.val (encode r) (key a) = val r a := by simp [Sparse.val,encode,val,List.map_map,Function.comp_def,(kinj k).eq_iff]
private lemma outside {k} (r : ZRow (IncTuple k)) (n : ℕ) (hn : n ∉ Set.range (@key k)) : Sparse.val (encode r) n=0 := by
  unfold Sparse.val; apply List.sum_eq_zero; intro z hz; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; simp [show key q.1 ≠ n from fun e => hn ⟨_,e⟩]
lemma compressed {k} {I : Type*} (r : I → ZRow (IncTuple k)) (js : List I) (cover : ∀ i, i ∈ js) : Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i a => (val (r i) a : ℂ)))) = Module.finrank ℂ (Sparse.space (js.map (fun i => encode (r i)))) := by
  classical
  let rs := js.map (fun i => encode (r i))
  let S := Sparse.space rs
  let F := LinearMap.funLeft ℂ ℂ (@key k)
  have he : S.map F = Submodule.span ℂ (Set.range (fun i a => (val (r i) a : ℂ))) := by
    change (Submodule.span ℂ (Sparse.vec '' {q | q ∈ rs})).map F = _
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
        change ((Sparse.val (encode (r i)) n : ℤ) : ℂ) = 0; simp [outside _ _ hn]
      exact (hP a.2).trans (hP b.2).symm
  rw [←he,←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj hinj]
def sources (e : Bool) : List (P e) := (List.ofFn (fun a : U => List.ofFn (fun g : Fin (RankRows.nG e) => (a,g)))).flatten
lemma sources_cover (e : Bool) (p : P e) : p ∈ sources e := by
  rcases p with ⟨a,g⟩; exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨a,rfl⟩,List.mem_ofFn.mpr ⟨g,rfl⟩⟩
theorem idealDim_packed (e d : Bool) : idealDim e 3 d = Module.finrank ℂ (Sparse.space ((sources e).map (fun p => encode (raw e d p)))) := by
  rw [RankRows.cubic_rank,Matrix.rank_eq_finrank_span_cols]
  have h : (RankRows.cub e d).col = fun p t => (val (raw e d p) t : ℂ) := funext (col_spec e d)
  rw [h]; exact compressed _ _ (sources_cover e)
end E8E7Sp1InstantonComplex.CubicDictionary
