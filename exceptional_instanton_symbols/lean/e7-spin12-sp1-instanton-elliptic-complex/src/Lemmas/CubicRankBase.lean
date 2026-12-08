import Lemmas.CubicTotal
import Lemmas.CubicPairs
namespace E7Spin12Sp1InstantonComplex.CubicCert
private theorem ht (d : Bool) (p : U × G) : liftRow d p = encode (if d then clipped (row3 p) else row3 p) := by cases d <;> simp only [liftRow,Bool.false_eq_true,ite_false,ite_true,fast3_of p (pairs_eq _),clip_encode]
private theorem chosen_mem (s : Bool) (p : U × G) : p ∈ chosen s ↔ s = false ∨ p.2.val < 66 := by rcases p with ⟨i,g⟩; cases s <;> simp [chosen,ids3]
private lemma rankCover {I : Type*} (d : Bool) (f : I → U × G) (js : List I) (cov : ∀ i, i ∈ js) (s : Bool) (hf : ∀ p, (p ∈ chosen s ↔ p ∈ Set.range f)) : Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i a => (val (if d then clipped (row3 (f i)) else row3 (f i)) a : ℂ)))) = Module.finrank ℂ (RankCert.space ((chosen s).map (liftRow d))) := by
  rw [compressed _ js cov]; apply congrArg (fun S : Submodule ℂ (ℕ → ℂ) => Module.finrank ℂ S); unfold RankCert.space; congr 2; ext r; constructor
  · intro h; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h; exact List.mem_map.mpr ⟨f i,(hf _).mpr ⟨i,rfl⟩,ht _ _⟩
  · intro h; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h; obtain ⟨i,rfl⟩ := (hf _).mp hp; exact List.mem_map.mpr ⟨i,cov i,(ht _ _).symm⟩
theorem spin_base : Module.finrank ℂ (csucc C2s) = Module.finrank ℂ (RankCert.space ((chosen true).map (liftRow false))) := by
  have hspan : csucc C2s = Submodule.span ℂ (Set.range (fun p t => (val (row3 (ixs p)) t : ℂ))) := by
    rw [C2s,succ_rows]; congr 2; funext p; rw [row3_spec]; exact zWedge_spec p.1 (z2 (ixs p).2)
  rw [hspan]; apply rankCover false ixs idspin (by rintro ⟨i,g⟩; simp [idspin]); intro p; rw [chosen_mem]; simp only [Bool.true_eq_false,false_or]; constructor
  · intro h; exact ⟨(p.1,⟨p.2.val,h⟩),rfl⟩
  · rintro ⟨⟨i,g⟩,rfl⟩; exact g.isLt
private lemma fullCover (p : U × G) : p ∈ chosen false ↔ p ∈ Set.range id := by simp [chosen_mem]
theorem full_base : Module.finrank ℂ C3a = Module.finrank ℂ (RankCert.space ((chosen false).map (liftRow false))) := by
  rw [cubic_span]; exact rankCover false id ids3 (by rintro ⟨i,g⟩; simp [ids3]) false fullCover
theorem del_base : Module.finrank ℂ (C3a.map (erase 0)) = Module.finrank ℂ (RankCert.space ((chosen false).map (liftRow true))) := by
  rw [cubic_span,Submodule.map_span,←Set.range_comp]; have he : (erase 0) ∘ (fun p t => (val (row3 p) t : ℂ)) = fun p t => (val (clipped (row3 p)) t : ℂ) := funext (fun p => erase_row (k:=2) (row3 p))
  rw [he]; exact rankCover true id ids3 (by rintro ⟨i,g⟩; simp [ids3]) false fullCover
end E7Spin12Sp1InstantonComplex.CubicCert
