import Lemmas.Del730Literal
import Lemmas.StreamStage0
open Lean Elab Term Meta
namespace E8So16InstantonComplex.Del730
open Sparse E8So16InstantonComplex.Stream
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
abbrev KR := ℕ × Row 816
private def ds := let l := tree.items.filter (fun q => q.1%128 != 0); l.filter (fun q => q.2.length ≤ 4) ++ l.filter (fun q => q.2.length > 4)
private def selectRows : List KR → Table 816 → List KR → List KR | [],_,out => out.reverse | r::l,t,out => match step 817 t r.2 with | none => [] | some d => selectRows l d (if d.size > t.size then r::out else out)
elab "del730Witness" : term => do
  let rs := selectRows ds ∅ []
  let mut chunks := #[]
  for l in rs.toChunks 64 do
    let e ← mkAuxDefinitionFor (← Lean.Core.mkFreshUserName `del730W) (toExpr l) (compile := true)
    chunks := chunks.push e
  let typ ← inferType (toExpr ([] : List KR))
  mkAppM ``List.flatten #[← mkListLit typ chunks.toList]
def ws : List KR := del730Witness
def small := ws.map Prod.snd
def checkW (p : KR) := (p.1%128 != 0) && (tree.find p.1 == some p.2)
private lemma okW : ws.all checkW = true := by decide +kernel
lemma included : space small ≤ space cut := by
  apply space_le.mpr; intro v hv; obtain ⟨⟨k,v⟩,hp,rfl⟩ := List.mem_map.mp hv
  have h := List.all_eq_true.mp okW _ hp; simp only [checkW,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  apply mem_space; exact List.mem_map.mpr ⟨(k,v),List.mem_filter.mpr ⟨tree.found _ _ h.2,by simpa using h.1⟩,rfl⟩
elab "del730Basis " k:num : term => do
  let rs := rows (run (small.take k.getNat) ∅).get!
  let mut chunks := #[]
  for l in rs.toChunks 64 do
    chunks := chunks.push (← mkAuxDefinitionFor (← Lean.Core.mkFreshUserName `del730B) (toExpr l) (compile := true))
  let typ ← inferType (toExpr ([] : List (Row 816)))
  mkAppM ``List.flatten #[← mkListLit typ chunks.toList]
def b250 : List (Row 816) := del730Basis 250
lemma initial : space (small.take 250) = space b250 := block [] b250 small 0 250 (by decide +kernel) rfl rfl
end E8So16InstantonComplex.Del730
