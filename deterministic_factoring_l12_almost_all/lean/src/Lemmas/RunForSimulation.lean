import Lemmas.StackTapeOutput

open V7 V7.StackTM

theorem AlmostAllDetFactorL12.staticCompile (P : V7.StackProg) : ∃ (M : AlmostAllDetFactorL12.MultiTapeTM) (K : ℕ), ∀ N s d, V7.stackOutputs P N s d → ∀ t : ℕ, K*(s+N.size+d.size+1) < t → M.outputsIn N d t := by
  refine ⟨compiled P,4,?_⟩
  intro N s d hout t ht
  obtain ⟨c,hsteps,hhalt,hout⟩ := hout
  have hstart : (inputConf P N.bits) = (⟨0,P.hq⟩,fun i => if i.val=0 then N.bits else []) := by
    apply Prod.ext
    · rfl
    · funext i; simp [inputConf,zeroW,Fin.ext_iff]
  rw [← hstart] at hsteps
  obtain ⟨H,hcore⟩ := coreRun P emptyLane (fun _ => 0) s _ c hsteps
  obtain ⟨v,hfinal,hstop,htape⟩ := outputRun P H c hhalt
  change c.2 (zeroW P) = d.bits at hout
  rw [hout] at hfinal htape
  have hall := join (join (inputRun P N.bits) hcore) hfinal
  have hreal := transport (.load : Phase P.k P.q) (table P) _ _ _ hall
  change advances (compiled P).stepCfg _ (compileCfg P (lSnap P [] N.bits)) (compileCfg P v) at hreal
  rw [← inputExact] at hreal
  have hst : (compiled P).stepCfg (compileCfg P v) = none := by
    rw [transport_step]; simp [go,table,hstop]
  have hN := (binaryCompat N).2.2
  have hd := (binaryCompat d).2.2
  have hr := haltFuel _ _ _ _ t hreal hst (by omega)
  unfold MultiTapeTM.outputsIn
  rw [hr]
  change binDecode (readBitsFrom v.io.T 0 (t+(binEncode N).length+1)) = d
  rw [htape,word_read 0 d.bits _ (by omega) _ (fun n => by simpa using word_at 0 d.bits n)]
  exact (binaryCompat d).2.1
