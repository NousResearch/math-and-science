import Lemmas.SLWidthABI
namespace V7.SL.Trial.Width19
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
private def Pass (L W : ℕ) (p : Cmd) (v : Mem) := writes W p v ∧ Core L (p.eval v)
private lemma passSkip {L W : ℕ} {v : Mem} (h : Core L v) : Pass L W .skip v := ⟨True.intro, h⟩
private lemma passCond {L W : ℕ} {v : Mem} {p q : Cmd} (i : R) (hp : Pass L W p v) (hq : Pass L W q v) : Pass L W (.cond i p q) v := by
  by_cases hi : v i = 0
  · simpa only [Pass, writes, Stmt.eval, ite_eq_left hi] using hp
  · simpa only [Pass, writes, Stmt.eval, ite_eq_right hi] using hq
private lemma passSeq {L W : ℕ} {v : Mem} {p q : Cmd} (hp : writes W p v) (hq : Pass L W q (p.eval v)) : Pass L W (.seq p q) v := ⟨⟨hp, hq.1⟩, hq.2⟩
private lemma frameSize {L : ℕ} {v : Mem} (p : Cmd) (i : R) (hi : avoids i p = true) (h : (v i).size ≤ L) : (p.eval v i).size ≤ L := by rw [avoidsFrame p hi]; exact h
private lemma coreStep {L : ℕ} {v : Mem} (p : Cmd) (h : Core L v) (n : avoids 0 p = true) (a : avoids 4 p = true) (b : avoids 20 p = true) (x : (p.eval v 24).size ≤ L) (y : (p.eval v 25).size ≤ L) : Core L (p.eval v) :=
  ⟨(avoidsFrame p n v).symm ▸ h.pos, frameSize p 0 n h.n, frameSize p 4 a h.a, frameSize p 20 b h.b, x, y⟩
private lemma coreFrame {L : ℕ} {v : Mem} (p : Cmd) (h : Core L v) (n : avoids 0 p = true) (a : avoids 4 p = true) (b : avoids 20 p = true) (x : avoids 24 p = true) (y : avoids 25 p = true) : Core L (p.eval v) := coreStep p h n a b (frameSize p 24 x h.x) (frameSize p 25 y h.y)
private lemma inverseStage {L W : ℕ} {v : Mem} (p : Cmd) (h : Core L v) (hw : 2*L+3 ≤ W) (hf : avoids 0 p = true) (hp : writes W p v) : writes W (.seq p invCode) v ∧ (invCode.eval (p.eval v) 49).size ≤ L := by
  have hn := avoidsFrame p hf v
  have hpos : 0 < p.eval v 0 := hn.symm ▸ h.pos
  have hsize : (p.eval v 0).size ≤ L := hn.symm ▸ h.n
  exact ⟨⟨hp, invWidth _ _ hpos (by omega)⟩, (Nat.size_le_size (inverseResult _ hpos)).trans hsize⟩
private lemma dblArgWrites {L W : ℕ} {v : Mem} (h : Core L v) (hL : 3 ≤ L) (hw : 2*L+3 ≤ W) : writes W dblArg v := by
  have c2 : Nat.size 2 ≤ L := by change 2 ≤ L; omega
  have hLW : L ≤ W := by omega
  unfold dblArg
  simp +decide only [writes,block,List.foldr,Stmt.eval,Op.val,Function.update,↓reduceDIte,and_true,mm]
  exact ⟨c2.trans hLW,wideProd c2 h.y hw,modWidth h.pos (h.n.trans hLW) _⟩
private lemma chordArgWrites {L W : ℕ} {v : Mem} (h : Core L v) (h21 : (v 21).size ≤ L) (hw : 2*L+3 ≤ W) : writes W chordArg v := by
  have hLW : L ≤ W := by omega
  have hs := wideSum h21 h.n hw
  unfold chordArg ms
  simp +decide only [writes,block,List.foldr,Stmt.eval,Op.val,Function.update,↓reduceDIte,and_true]
  exact ⟨modWidth h.pos (h.n.trans hLW) _,hs,subWidth hs _,modWidth h.pos (h.n.trans hLW) _⟩
private lemma chordPass {L W : ℕ} {v : Mem} (h : Core L v) (h21 : (v 21).size ≤ L) (h22 : (v 22).size ≤ L) (hw : 2*L+3 ≤ W) : Pass L W chordGuard v := by
  let w := chordInv.eval v
  have inv := inverseStage chordArg h hw (by decide) (chordArgWrites h h21 hw)
  have w49 : (w 49).size ≤ L := inv.2
  have hc : Core L w := coreFrame chordInv h (by decide) (by decide) (by decide) (by decide) (by decide)
  have u21 := frameSize chordInv 21 (by decide) h21
  have u22 := frameSize chordInv 22 (by decide) h22
  refine passSeq (p:=chordInv) (q:=.cond 48 chordCode .skip) inv.1 (passCond 48 ?_ (passSkip hc))
  have res := chordResult w hc.pos
  exact ⟨chordWidth w L W hc.pos hc.n hc.a u21 u22 hc.x hc.y w49 hw, coreStep chordCode hc (by decide) (by decide) (by decide) ((Nat.size_le_size res.1.le).trans hc.n) ((Nat.size_le_size res.2.le).trans hc.n)⟩

theorem curveCert19 (L W : ℕ) (hL : 3 ≤ L) (hw : 2*L+3 ≤ W) : CurveCert L W := by
  intro v h h21 h22
  let w := dblInv.eval v
  have inv := inverseStage dblArg h hw (by decide) (dblArgWrites h hL hw)
  have w49 : (w 49).size ≤ L := inv.2
  have hc : Core L w := coreFrame dblInv h (by decide) (by decide) (by decide) (by decide) (by decide)
  refine passSeq (p:=dblInv) (q:=.cond 48 curveRest .skip) inv.1 (passCond 48 ?_ (passSkip hc))
  refine passSeq (p:=dblCode) (q:=.cond 23 .skip chordGuard) (dblWidth w L W hc.pos hc.n hc.a hc.b hc.x hc.y w49 (by omega) hw) ?_
  let t := dblCode.eval w
  have res := dblResult w hc.pos
  have ht : Core L t := coreStep dblCode hc (by decide) (by decide) (by decide) ((Nat.size_le_size res.1.le).trans hc.n) ((Nat.size_le_size res.2.le).trans hc.n)
  have t21 := frameSize dblCode 21 (by decide) (frameSize dblInv 21 (by decide) h21)
  have t22 := frameSize dblCode 22 (by decide) (frameSize dblInv 22 (by decide) h22)
  exact passCond 23 (passSkip ht) (chordPass ht t21 t22 hw)
end V7.SL.Trial.Width19
