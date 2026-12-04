import Lemmas.SLBinaryKernel
namespace V7.SL
open Block
variable {k : ℕ}
@[simp] theorem store_left {s : ℕ} (v : Fin k → ℕ) (i : Fin k) : store s v (i.castAdd s) = (v i).bits := Fin.append_left ..
@[simp] theorem store_right {s : ℕ} (v : Fin k → ℕ) (i : Fin s) : store s v (i.natAdd k) = [] := Fin.append_right ..
private theorem lr {s : ℕ} (i : Fin k) (j : Fin s) : i.castAdd s ≠ j.natAdd k := by
  intro e; have h := congrArg Fin.val e; change i.val = k+j.val at h; omega
theorem store_write {s : ℕ} (v : Fin k → ℕ) (i : Fin k) (z : ℕ) : wr (store s v) (i.castAdd s) z.bits = store s (Function.update v i z) := by
  funext j; refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · by_cases h : a = i
    · subst a; simp [wr]
    · have h' := (Fin.castAdd_injective k s).ne h
      simp [wr,Function.update_of_ne h',Function.update_of_ne h]
  · simp [wr,Function.update_of_ne (lr i b).symm]
private abbrev logReg (i : Fin k) := Fin.castAdd 12 i
private def bank (p : Kernel) (k : ℕ) : Fin p.n ↪ Fin (k+12) :=
  (Fin.castLEEmb (p.fit.trans (by decide : 8 ≤ 12))).trans (Fin.natAddEmb k)
private abbrev tmpReg (k : ℕ) := Fin.natAdd k (11 : Fin 12)
private theorem lt_ne (i : Fin k) : logReg i ≠ tmpReg k := lr i 11
private theorem lb_ne (p : Kernel) (i : Fin k) (j : Fin p.n) : logReg i ≠ bank p k j := lr i _
private theorem bt_ne (p : Kernel) (j : Fin p.n) : bank p k j ≠ tmpReg k := by
  intro e; have h := congrArg Fin.val e; change k+j.val = k+11 at h; have := p.fit; omega
private theorem emptyBank (v : Fin k → ℕ) (p : Kernel) (i : Fin p.n) : store 12 v (bank p k i) = [] := store_right ..
private theorem blankMix (v : Fin k → ℕ) (p : Kernel) : mix (bank p k) (store 12 v) (blanks p.n) = store 12 v := by
  funext j; by_cases h : ∃ i, bank p k i = j
  · obtain ⟨i,rfl⟩ := h; rw [mix_get,emptyBank]
  · simp [mix,h]
/-- Both sources are copied before the destination is touched. -/
def binCmd (o : Bin) (d x y : Fin k) : Cmd (k+12) :=
  let p := o.kernel; let f := bank p k; let t := tmpReg k
  (copy (logReg x) (f p.left) t).seq ((copy (logReg y) (f p.right) t).seq ((p.run.rename f).seq ((clear (logReg d)).seq (Division.move (f p.result) (logReg d) t))))

theorem binRunsQuad (o : Bin) (d x y : Fin k) (v : Fin k → ℕ) : Runs (binCmd o d x y) (store 12 v) (150*((v d).size+(v x).size+(v y).size+1)^2) (store 12 (Function.update v d (o.val (v x) (v y)))) := by
  let p := o.kernel
  let f := bank p k
  let t := tmpReg k
  let m := store 12 v
  let z := o.val (v x) (v y)
  have em (i : Fin p.n) : m (f i) = [] := emptyBank v p i
  have et : m t = [] := store_right ..
  have el (i : Fin k) : m (logReg i) = (v i).bits := store_left ..
  have lbf (i : Fin k) (j : Fin p.n) : logReg i ≠ f j := lb_ne p i j
  have btf (i : Fin p.n) : f i ≠ t := bt_ne p i
  have tlf (i : Fin k) : logReg i ≠ t := lt_ne i
  have lrf : f p.right ≠ f p.left := f.injective.ne p.sep.symm
  have A := copyRuns (logReg x) (f p.left) t (lbf x _) (tlf _) (btf _) m et
  rw [el,em,List.append_nil,Nat.size_eq_bits_len] at A
  let m1 := wr m (f p.left) (v x).bits
  have t1 : m1 t = [] := by simpa only [m1,wr,Function.update_of_ne (btf p.left).symm] using et
  have l1 : m1 (logReg y) = (v y).bits := by simpa only [m1,wr,Function.update_of_ne (lbf y p.left)] using el y
  have r1 : m1 (f p.right) = [] := by simpa only [m1,wr,Function.update_of_ne lrf] using em p.right
  have B := copyRuns (logReg y) (f p.right) t (lbf y _) (tlf _) (btf _) m1 t1
  rw [l1,r1,List.append_nil,Nat.size_eq_bits_len] at B
  have C := (localRuns o (v x) (v y)).embed f m
  change Runs _ (mix f m (p.input (v x) (v y))) _ (mix f m (p.output z)) at C
  have bz : mix f m (blanks p.n) = m := blankMix v p
  simp only [Kernel.input,Kernel.output,←mix_set,bz] at C
  let m2 := wr m (f p.result) z.bits
  have l2 : m2 (logReg d) = (v d).bits := by simpa only [m2,wr,Function.update_of_ne (lbf d p.result)] using el d
  have D := clearRuns (logReg d) m2
  rw [l2,Nat.size_eq_bits_len] at D
  let m3 := wr m2 (logReg d) []
  have t3 : m3 t = [] := by simpa only [m3,m2,wr,Function.update_of_ne (tlf d).symm,Function.update_of_ne (btf p.result).symm] using et
  have o3 : m3 (f p.result) = z.bits := by simp only [m3,m2,wr,Function.update_of_ne (lbf d p.result).symm,Function.update_self]
  have E := Division.moveRuns (f p.result) (logReg d) t (lbf d p.result).symm (btf _) (tlf _) m3 (by simp [m3,wr]) t3
  rw [o3,Nat.size_eq_bits_len] at E
  have clean : wr (wr m3 (f p.result) []) (logReg d) z.bits = wr m (logReg d) z.bits := by
    funext j; by_cases hd : j = logReg d
    · subst j; simp [wr]
    · by_cases ho : j = f p.result
      · subst j; simp only [wr,Function.update_of_ne hd,Function.update_self,em]
      · simp only [m3,m2,wr,Function.update_of_ne hd,Function.update_of_ne ho]
  rw [clean] at E
  change Runs _ _ _ (wr (store 12 v) (d.castAdd 12) z.bits) at E
  rw [store_write] at E
  have H := A.seq (B.seq (C.seq (D.seq E)))
  have hz : z.size ≤ (v x).size + (v y).size + 1 := o.valSize ..
  exact H.mono (by ring_nf; omega)

theorem binRuns (o : Bin) (d x y : Fin k) (v : Fin k → ℕ) : Runs (binCmd o d x y) (store 12 v) (500*((v d).size+(v x).size+(v y).size+1)^3) (store 12 (Function.update v d (o.val (v x) (v y)))) := by
  apply (binRunsQuad o d x y v).mono; ring_nf; omega
end V7.SL
