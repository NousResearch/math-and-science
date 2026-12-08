import Lemmas.SparseElimination
namespace E7Spin12Sp1InstantonComplex.RankCert
theorem table_rank {rs : List Row} {f n : ℕ} (hc : rank? f rs = some n) : Module.finrank ℂ (space rs) = n := table_rank_aux hc
end E7Spin12Sp1InstantonComplex.RankCert
