import Lemmas.CubicPick
import Lemmas.CubicPairsCheck
namespace E7Su8InstantonComplex.CubicCert
noncomputable def target (d : Bool) : Submodule ℂ (CF 3) := if d then C3a.map (erase 0) else C3a
theorem rank_base (d : Bool) : Module.finrank ℂ (target d) = Module.finrank ℂ (LowRankCert.space (ids3.map (liftRow d))) := by
  have hc : ∀ p : U × G, p ∈ ids3 := by rintro ⟨i,g⟩; simp [ids3]
  cases d
  · change Module.finrank ℂ C3a = _; rw [cubic_span,compressed row3 ids3 hc]
    apply congrArg (fun rs : List LowRankCert.Row => Module.finrank ℂ (LowRankCert.space rs)); apply List.map_congr_left; intro p _; exact (fast3_of p (pairs_eq _)).symm
  · change Module.finrank ℂ (C3a.map (erase 0)) = _
    rw [cubic_span,Submodule.map_span,←Set.range_comp]; have he : (erase 0) ∘ (fun p t => (val (row3 p) t : ℂ)) = fun p t => (val (clipped (row3 p)) t : ℂ) := funext (fun p => erase_row (k:=2) (row3 p))
    rw [he,compressed (fun p => clipped (row3 p)) ids3 hc]
    apply congrArg (fun rs : List LowRankCert.Row => Module.finrank ℂ (LowRankCert.space rs)); apply List.map_congr_left; intro p _
    change encode (clipped (row3 p)) = clipCode (fast3 p); rw [fast3_of p (pairs_eq _),clip_encode]
private theorem byEight (P : Fin 8 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (b : Fin 8) : P b := by fin_cases b <;> assumption
def OK (d : Bool) (b : Fin 8) := LowRankCert.rank? 32 (fastBlock d b) = some (expected d b)
theorem finish (d : Bool) (h0 : OK d 0) (h1 : OK d 1) (h2 : OK d 2) (h3 : OK d 3) (h4 : OK d 4) (h5 : OK d 5) (h6 : OK d 6) (h7 : OK d 7) : Module.finrank ℂ (target d) = (tags.map (expected d)).sum := by
  apply (rank_base d).trans; apply from_blocks; intro b; rw [←fastBlock_eq]; exact byEight (OK d) h0 h1 h2 h3 h4 h5 h6 h7 b
end E7Su8InstantonComplex.CubicCert
