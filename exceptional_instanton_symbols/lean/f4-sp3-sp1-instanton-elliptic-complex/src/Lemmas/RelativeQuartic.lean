import Lemmas.RelQuarticRowsB
import Lemmas.RelQuarticRowsC
import Lemmas.RelQuarticRowsE
import Lemmas.RelQuarticRowsF
import Lemmas.RelQuarticRowsG
import Lemmas.RelQuarticRowsH
import Lemmas.RelQuarticRowsI
import Lemmas.RelQuarticRowsJ
import Lemmas.RelQuarticRows232to240
import Lemmas.RelQuarticRowsM
import Lemmas.RelQuarticRowsN
import Lemmas.RelQuarticAssembly
namespace F4Sp3Sp1InstantonComplex
namespace RelQ
private theorem smallInterval (a : ℕ) (h : ∀ i : Fin 24, rPart (i.val+a) = true) : Interval a (a+24) := by
  intro n hn hb
  let j : Fin 24 := ⟨n-a,by omega⟩
  have he : j.val + a = n := by dsimp [j]; omega
  simpa only [he] using h j
private theorem allBlocks : Interval 0 284 := by
  have h : Interval 0 72 := joinPart (smallInterval 0 rowsA) (joinPart (smallInterval 24 rowsB) (smallInterval 48 rowsC))
  exact joinPart h (joinPart rowsD (joinPart rowsE (joinPart rowsF (joinPart rowsG (joinPart rowsH (joinPart rowsI (joinPart rowsJ (joinPart rows216to240 (joinPart rows240to264 rowsN)))))))))
theorem allQuarticRows (i : Fin 9072) : rowTest i = true := by
  have hi := i.isLt
  have part := allBlocks (i.val/32) (Nat.zero_le _) (by omega)
  have mem : i.val ∈ List.range' (i.val/32*32) 32 := by
    rw [List.mem_range'_1]; omega
  have got := List.all_eq_true.mp part i.val mem
  exact (Bool.or_eq_true_iff.mp got).resolve_left (by simpa using hi)
end RelQ
theorem quartic_relative_rank (i : Fin 28) : 2305 ≤ cRank C4a (Pi.single i 1) := RelQ.relative_of_rows RelQ.allQuarticRows i
end F4Sp3Sp1InstantonComplex
