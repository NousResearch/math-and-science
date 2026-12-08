import Lemmas.CubicBlockRank
import Lemmas.CubicSupport
namespace E7Spin12Sp1InstantonComplex.CubicCert
theorem block_total (d s : Bool) : Module.finrank ℂ (RankCert.space ((chosen s).map (liftRow d))) = (tags.map (fun b => Module.finrank ℂ (RankCert.space (block d s b)))).sum := by
  rw [rows_union]; apply rank_blocks (t:=tag) (hl:=by decide)
  intro b r hr q hq; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have hb : tagP p = b := beq_iff_eq.mp (List.mem_filter.mp hp).2
  apply Eq.trans _ hb; apply support; cases d
  · exact hq
  · exact (List.mem_filter.mp hq).1
noncomputable def target (s d : Bool) : Submodule ℂ (CF 3) := let T := csucc (if s then C2s else C2a); if d then T.map (erase 0) else T
def expected (d s : Bool) (b : ℕ) := if s then 528 else if d then ([544,540,544,528,544,528,542,513] : List ℕ).getD b 0 else 544
theorem from_blocks (d s : Bool) (h : ∀ b : Fin 8, RankCert.rank? 200 (block d s b) = some (expected d s b)) : Module.finrank ℂ (RankCert.space ((chosen s).map (liftRow d))) = (tags.map (expected d s)).sum := by
  rw [block_total]; congr 1; apply List.map_congr_left; intro b hb
  exact RankCert.table_rank (h ⟨b,List.mem_range.mp hb⟩)
end E7Spin12Sp1InstantonComplex.CubicCert
