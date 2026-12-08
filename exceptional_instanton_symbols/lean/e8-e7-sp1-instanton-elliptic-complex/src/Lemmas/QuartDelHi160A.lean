import Lemmas.QuartDel32Forward
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
def depAt (w : Nat) (c : WCert) (i : Nat) := let r := (cr c)[i]!; Dep.test (MP.rows true w) r.head!.1 r
lemma splitF {w n p m : Nat} {c : WCert} (h1 : (List.range n).all (Large.test true w c.ids c.q n p) = true) (h2 : (cr c).length = m) (h3 : ∀ i : Fin m, depAt w c i.val = true) (h4 : (Dep.keep (cr c) (MP.rows true w).length).length = n) : valid true (w,n) := by
  apply ofF (c:=c) (p:=p)
  simp only [Bool.and_eq_true_iff,List.all_eq_true,beq_iff_eq] at h1 ⊢
  refine ⟨⟨h1,?_⟩,h4⟩
  intro r hr; obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp hr
  simpa only [depAt,getElem!_pos,hj,e] using h3 ⟨j,h2 ▸ hj⟩
def ws160 := 13553254217930
def cs160 : WCert := eval% mkF ws160 160 257
private theorem h0 : depAt ws160 cs160 0 = true := by decide +kernel
private theorem h1 : depAt ws160 cs160 1 = true := by decide +kernel
private theorem h2 : depAt ws160 cs160 2 = true := by decide +kernel
private theorem h3 : depAt ws160 cs160 3 = true := by decide +kernel
private theorem h4 : depAt ws160 cs160 4 = true := by decide +kernel
private theorem h5 : depAt ws160 cs160 5 = true := by decide +kernel
private theorem h6 : depAt ws160 cs160 6 = true := by decide +kernel
private theorem h7 : depAt ws160 cs160 7 = true := by decide +kernel
attribute [local irreducible] depAt
private theorem depAll (i : Fin 8) : depAt ws160 cs160 i = true := by fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
theorem high160a : valid true (13553254217930,160) := by
  apply splitF (m:=8) (c:=cs160) (p:=257) (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
  exact depAll
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
