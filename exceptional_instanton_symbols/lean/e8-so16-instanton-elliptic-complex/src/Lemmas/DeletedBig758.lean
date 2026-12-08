import Lemmas.D758RootA
import Lemmas.D758RootB
import Lemmas.D758RootC
import Lemmas.D758RootD
import Lemmas.D758RootE
import Lemmas.D758RootF
import Lemmas.D758RootG
import Lemmas.D758Transfer
import Lemmas.StreamStageCandidates
namespace E8So16InstantonComplex.D758
open QuarticSparse
private lemma useGroup {k n} (hg : group k n) (g : Gen) (ha : k ≤ g.val) (hb : g.val < k+n) : band g := by
  let j : Fin n := ⟨g.val-k,by omega⟩
  have he : Fin.ofNat 120 (k+j.val) = g := by apply Fin.ext; change (k+(g.val-k))%120 = g.val; rw [Nat.add_sub_of_le ha,Nat.mod_eq_of_lt g.isLt]
  exact he ▸ hg j
private lemma allBands (g : Gen) : band g := by
  have ht := g.isLt
  by_cases a : g.val < 8; exact useGroup group0 _ (by omega) (by omega)
  by_cases b : g.val < 36; exact useGroup group8 _ (by omega) (by omega)
  by_cases c : g.val < 50; exact useGroup group36 _ (by omega) (by omega)
  by_cases d : g.val < 64; exact useGroup group50 _ (by omega) (by omega)
  by_cases e : g.val < 71; exact useGroup group64 _ (by omega) (by omega)
  by_cases f : g.val < 78; exact useGroup group71 _ (by omega) (by omega)
  by_cases h : g.val < 85; exact useGroup group78 _ (by omega) (by omega)
  by_cases j : g.val < 92; exact useGroup group85 _ (by omega) (by omega)
  by_cases l : g.val < 99; exact useGroup group92 _ (by omega) (by omega)
  by_cases m : g.val < 106; exact useGroup group99 _ (by omega) (by omega)
  by_cases n : g.val < 113; exact useGroup group106 _ (by omega) (by omega)
  exact useGroup group113 _ (by omega) (by omega)
theorem loss_seven : qRank true w + 7 = qRank false w := le_antisymm loss_lower (compare allBands)
end E8So16InstantonComplex.D758
namespace E8So16InstantonComplex
theorem deleted_big758 : qRank true (deletedDecode8 6890641) = 758 := by
  have h := D758.loss_seven.trans (D758.transfer.trans Stream.full765)
  rw [show deletedDecode8 6890641 = D758.w by decide +kernel]; omega
end E8So16InstantonComplex
