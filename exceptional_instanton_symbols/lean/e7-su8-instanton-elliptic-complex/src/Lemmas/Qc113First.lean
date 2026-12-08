import Lemmas.RankChunks
import Lemmas.Qc113Data
namespace E7Su8InstantonComplex.LowRankCert
macro "rank_chunk " m:ident s:ident h:ident prev:ident n:num k:num : command => `(section
  def $s : Snapshot := eval% (((prefixState $m ($n+$k)).map frozen).getD .nil)
  theorem $h : (prefixState $m ($n+$k)).map frozen = some $s := advance (k:=$k) $prev (by decide +kernel)
  end)
end E7Su8InstantonComplex.LowRankCert
namespace E7Su8InstantonComplex.QcPacked.R113
open LowRankCert
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem start : (prefixState mat 0).map frozen = some .nil := first_snapshot mat
rank_chunk mat s20 h20 start 0 20
rank_chunk mat s40 h40 h20 20 20
rank_chunk mat s60 h60 h40 40 20
end E7Su8InstantonComplex.QcPacked.R113
