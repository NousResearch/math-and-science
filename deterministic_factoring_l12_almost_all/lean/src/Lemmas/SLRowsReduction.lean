import Lemmas.SLWidthReduction
import Lemmas.SLChecksWidth
import Lemmas.SLCurveBounds

namespace V7.SL.Machine
set_option maxRecDepth 8000

private theorem widthCaps (D N : ℕ) :
    let L := (D+8)*(N.size+1)
    let W := (3*(D+8))*(N.size+1)
    N.size≤L ∧ 2*L+3≤W ∧ 3≤L ∧ (cutoff D N).size≤L ∧ (N.size^6).size≤L := by
  dsimp only
  have hc := Init.cutoffWidth D N
  have hh := Init.size_power N.size 6
  have hs := Init.size_self_le N.size
  constructor
  · ring_nf; omega
  constructor
  · ring_nf; omega
  constructor
  · ring_nf; omega
  constructor <;> (ring_nf; omega)

/-- Keep the three preceding commands opaque when checking the final output write. -/
private theorem blockWrites (s p r : Trial.Cmd) (v : Trial.Mem) (W : ℕ) (f : Trial.fits W v)
    (hs : Trial.writes W s v) (hp : Trial.writes W p (s.eval v))
    (hr : Trial.writes W r (p.eval (s.eval v))) :
    Trial.writes W (Trial.block [s,p,r,.cond 48 (.lit 7 0) (.set .copy 7 49 49)]) v := by
  let z := r.eval (p.eval (s.eval v))
  have fs := (Trial.measurePrice s v W f hs).1
  have fp := (Trial.measurePrice p (s.eval v) W fs hp).1
  have fz : Trial.fits W z := (Trial.measurePrice r (p.eval (s.eval v)) W fp hr).1
  refine ⟨hs,hp,hr,?_,True.intro⟩
  change if z 48=0 then (Nat.size 0≤W) else (z 49).size≤W
  split
  · simp
  · exact fz 49

/-- Supply this invariant for the actual repeated scalar-kernel body. -/
theorem trialWidthFromRows (D N : ℕ) (hN:4≤N) (v:Trial.Mem)
    (h0:v 0=N) (h1:v 1=cutoff D N) (h2:v 2=N.size) (h3:v 3≤N.size^6)
    (h4:v 4≤N.size^6) (h5:v 5≤cutoff D N) (h6:v 6<N)
    (hf: Trial.fits ((3*(D+8))*(N.size+1)) v)
    (rows : let t := Trial.preCode.eval (Trial.start.eval v);
      Trial.writes ((3*(D+8))*(N.size+1)) (.rep 9 Trial.rowTick) t) :
    Trial.writes ((3*(D+8))*(N.size+1)) Trial.trialCode v := by
  clear h2 -- Register 2 is needed in the row proof, not in this reduction.
  let L := (D+8)*(N.size+1)
  let W := (3*(D+8))*(N.size+1)
  obtain ⟨hn, ww, hg, hc, hh⟩ := widthCaps D N
  have nh : 0<v 0 := by rw [h0]; exact Nat.lt_of_lt_of_le (by decide : 0<4) hN
  have hi : (v 0).size≤L := by rw [h0]; exact hn
  have hi1 : (v 1).size≤L := by rw [h1]; exact hc
  have s := Trial.startWidth v L W nh hi hi1 ((Nat.size_le_size h3).trans hh)
    ((Nat.size_le_size h4).trans hh) ((Nat.size_le_size h5).trans hc)
    ((Nat.size_le_size h6.le).trans hn) hg ww
  let w := Trial.start.eval v
  have wz : w 0 = v 0 := Trial.avoidsFrame (i := 0) Trial.start (by rfl) v
  have fw : Trial.fits W w := (Trial.measurePrice Trial.start v W hf s).1
  have hw : 2*(w 0).size+3≤W := by
    rw [wz]; exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hi) 3).trans ww
  have pc := Trial.checksWidth [14,15,16,17] w W fw (wz.symm ▸ nh) hw
  exact blockWrites Trial.start Trial.preCode (.rep 9 Trial.rowTick) v W hf s pc rows

end V7.SL.Machine
