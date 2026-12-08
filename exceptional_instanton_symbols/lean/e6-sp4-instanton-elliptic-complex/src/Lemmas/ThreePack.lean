import Lemmas.ThreeEC
import Lemmas.ThreeRow
namespace E6Sp4InstantonComplex.ThreeRow
def pack : {k : ℕ} → (Fin k → U) → ℕ
| 0, _ => 0
| _+1,t => (t 0).val + 42 * pack (Fin.tail t)
def key {k} (t : IncTuple k) := pack t.val
private theorem pack_inj (k : ℕ) : Function.Injective (@pack k) := by
  induction k with
  | zero => intro a b _; funext i; exact i.elim0
  | succ k ih =>
    intro a b h; change (a 0).val+42*pack (Fin.tail a)=(b 0).val+42*pack (Fin.tail b) at h
    have hl := (a 0).isLt; have hr := (b 0).isLt
    change (a 0).val<42 at hl; change (b 0).val<42 at hr
    have ha : a 0=b 0 := Fin.ext (by omega)
    have hb := ih (show pack (Fin.tail a)=pack (Fin.tail b) by omega)
    funext j; exact Fin.cases ha (congrFun hb) j
private lemma kinj (k) : Function.Injective (@key k) := fun _ _ h => Subtype.ext (pack_inj k h)
def encode {k} (r : Row (IncTuple k)) : ThreeEC.Row := r.map (fun p => (key p.1,p.2))
private lemma pull {k} (r : Row (IncTuple k)) (a : IncTuple k) : ThreeEC.val (encode r) (key a) = val r a := by simp [ThreeEC.val,encode,val,List.map_map,Function.comp_def,(kinj k).eq_iff]
private lemma outside {k} (r : Row (IncTuple k)) (n : ℕ) (hn : n ∉ Set.range (@key k)) : ThreeEC.val (encode r) n=0 := by
  unfold ThreeEC.val; apply List.sum_eq_zero; intro z hz; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; simp [show key q.1 ≠ n from fun e => hn ⟨_,e⟩]
theorem compressed {k} {I : Type*} (r : I → Row (IncTuple k)) (js : List I) (cover : ∀ i, i ∈ js) : Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i a => (val (r i) a : ℂ)))) = Module.finrank ℂ (ThreeEC.space (js.map (fun i => encode (r i)))) := by
  classical
  let rs := js.map (fun i => encode (r i))
  let S := ThreeEC.space rs
  let F := LinearMap.funLeft ℂ ℂ (@key k)
  have he : S.map F = Submodule.span ℂ (Set.range (fun i a => (val (r i) a : ℂ))) := by
    change (Submodule.span ℂ (ThreeEC.vec '' {q | q ∈ rs})).map F = _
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
        change ((ThreeEC.val (encode (r i)) n : ℤ) : ℂ) = 0; simp [outside _ _ hn]
      exact (hP a.2).trans (hP b.2).symm
  rw [←he,←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj hinj]
def keep {k : ℕ} (t : IncTuple (k+1)) := decide (t.val 0 ≠ 0)
def clipped {k : ℕ} (r : Row (IncTuple (k+1))) := r.filter (fun p => keep p.1)
theorem clipped_val {k : ℕ} (r : Row (IncTuple (k+1))) (a : IncTuple (k+1)) : val (clipped r) a = if keep a then val r a else 0 := by
  induction r with
  | nil => simp [clipped,val]
  | cons p r ih => by_cases h : keep p.1 <;> by_cases ha : keep a <;> by_cases e : p.1=a <;> simp_all [clipped,val]
private theorem keep_iff {k} (t : IncTuple (k+1)) : keep t ↔ ¬∃ j, t.val j=0 := by
  simp only [keep,decide_eq_true_eq]; constructor
  · intro hn ⟨j,hj⟩; apply hn; apply le_antisymm _ (Fin.zero_le _); exact (t.2.monotone (Fin.zero_le j)).trans hj.le
  · intro hn e; exact hn ⟨0,e⟩
theorem erase_row {k} (r : Row (IncTuple (k+1))) : erase (fun t => (val r t : ℂ)) = fun t => (val (clipped r) t : ℂ) := by
  funext t; change (if ∃ j,t.val j=0 then 0 else _) = _; rw [clipped_val]; by_cases h : ∃ j,t.val j=0 <;> simp_all [keep_iff]
theorem key_zero {k} (t : IncTuple (k+1)) : (key t)%42=(t.val 0).val := by change ((t.val 0).val+42*pack (Fin.tail t.val))%42 = (t.val 0).val; have h: (t.val 0).val < 42 := (t.val 0).isLt; omega
def clipCode (r : ThreeEC.Row) := r.filter (fun p => p.1%42 != 0)
theorem clip_encode {k} (r : Row (IncTuple (k+1))) : clipCode (encode r) = encode (clipped r) := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    have he : (key p.1 % 42 != 0) = keep p.1 := by
      rw [key_zero]; apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne,keep,decide_eq_true_eq]; exact not_congr (Fin.ext_iff (a:=p.1.val 0) (b:=0)).symm
    by_cases h : keep p.1 <;> simp_all [clipCode,encode,clipped]
def ids := (List.finRange 36).flatMap (fun g => (List.finRange 42).map (fun i => (i,g)))
noncomputable def target (d : Bool) : Submodule ℂ (CF 3) := if d then C3a.map erase else C3a
def raw (d : Bool) (p : U × G) := if d then clipCode (encode (row3 p)) else encode (row3 p)
theorem rank_space (d : Bool) : Module.finrank ℂ (target d) = Module.finrank ℂ (ThreeEC.space (ids.map (raw d))) := by
  have hc : ∀ p : U × G, p ∈ ids := by rintro ⟨i,g⟩; simp [ids]
  cases d
  · change Module.finrank ℂ C3a = _; rw [cubic_span,compressed row3 ids hc]; rfl
  · change Module.finrank ℂ (C3a.map erase) = _
    rw [cubic_span,Submodule.map_span,←Set.range_comp]; have he : erase ∘ (fun p t => (val (row3 p) t : ℂ)) = fun p t => (val (clipped (row3 p)) t : ℂ) := funext (fun p => erase_row (k:=2) (row3 p))
    rw [he,compressed (fun p => clipped (row3 p)) ids hc]; apply congrArg (fun rs : List ThreeEC.Row => Module.finrank ℂ (ThreeEC.space rs)); apply List.map_congr_left; intro p _; exact (clip_encode _).symm
end E6Sp4InstantonComplex.ThreeRow
