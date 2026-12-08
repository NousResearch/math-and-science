import Lemmas.CentralFull
namespace E8So16InstantonComplex
private lemma arith (x y z : ℕ) (h : x + y = z) (hy : y=35) (hz : z=2100) : x=2065 := by omega
theorem central_deleted : qRank true (deletedDecode8 4793490) = 2065 :=
  arith (qRank true (deletedDecode8 4793490)) (Module.finrank ℂ (Central.Sector 0)) (qRank false Central.W) Central.deletion_loss ((central_sector_values 0).trans (by decide +kernel : Central.pred 0 = 35)) central_full
end E8So16InstantonComplex
