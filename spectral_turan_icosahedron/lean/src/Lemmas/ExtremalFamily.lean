import Lemmas.CoarseCut
import Lemmas.LinearStage
import Lemmas.SharpEdits
import Lemmas.MomentLower
import Lemmas.Transversal
import Lemmas.TwoHubs
import Lemmas.Repair
import Lemmas.BalanceJoin

theorem icoExtremalFamily (G : IcoGraphs) (h : ∀ n, icoBest (G n)) : icoEv (fun n => icoRad (G n) ≤ icoRad (SpectralTuranIcosahedron.extremalIcosa n)) := by
  obtain ⟨c, hmax, hbal, hco⟩ := icoCoarseCut G h
  have hf := fun n => (h n).1
  obtain ⟨hl, hd, hv⟩ := icoLinearStage G c h hmax hbal hco
  have hs := icoSharpEdits G c hf hbal hl
  have hmo := icoMomentLower G c h hbal hl hv hs
  have hc := icoTransversal G c hf hbal hco
  have ht := icoTwoHubs G c hbal hl hd hc hmo
  obtain ⟨N, hN⟩ := icoRepair G c h hmax hbal hl hd hv ht
  exact ⟨max N 2, fun n hn => icoBalanceJoin (by omega) (G n) (hN n (by omega))⟩
