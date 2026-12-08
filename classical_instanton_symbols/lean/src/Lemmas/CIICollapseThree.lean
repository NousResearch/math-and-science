import Lemmas.CIICollapseChunkB
import Lemmas.CIICollapseChunkC
import Lemmas.CIICollapseChunkD
import Lemmas.CIICollapseChunkE
import Lemmas.CIICollapseChunkF
import Lemmas.CIICollapseChunkG
import Lemmas.CIICollapseChunkH
namespace CartanClassicalInstantonSymbols
set_option maxRecDepth 10000
private lemma c3all : c3quads.all c3test = true := by
  have hb (i : Fin 32) : (c3blk i).all c3test = true := by
    let j : Fin 4 := ⟨i.val%4,Nat.mod_lt _ (by decide)⟩
    have he : i.val = j.val ∨ i.val=4+j.val ∨ i.val=8+j.val ∨ i.val=12+j.val ∨ i.val=16+j.val ∨ i.val=20+j.val ∨ i.val=24+j.val ∨ i.val=28+j.val := by dsimp [j]; omega
    rcases he with h|h|h|h|h|h|h|h <;> rw [h]
    · exact c3_chunk_a j
    · exact c3_chunk_b j
    · exact c3_chunk_c j
    · exact c3_chunk_d j
    · exact c3_chunk_e j
    · exact c3_chunk_f j
    · exact c3_chunk_g j
    · exact c3_chunk_h j
  have eq : c3quads = (List.finRange 32).flatMap (fun i => c3blk i.val) := by decide +kernel
  apply List.all_eq_true.mpr
  intro x hx
  rw [eq,List.mem_flatMap] at hx
  obtain ⟨i,_,hi⟩ := hx
  exact List.all_eq_true.mp (hb i) _ hi
private def quadOf (s : Fin 4 ↪o CiiCoord 3) : C3V := (s 0,s 1,s 2,s 3)
private lemma quadMem (s : Fin 4 ↪o CiiCoord 3) : quadOf s ∈ c3quads := by
  apply List.mem_flatMap.mpr; refine ⟨_,List.mem_finRange (s 0),List.mem_flatMap.mpr ⟨s 1,?_,List.mem_flatMap.mpr ⟨s 2,?_,List.mem_map.mpr ⟨s 3,?_,rfl⟩⟩⟩⟩ <;> simp [c3coords,s.strictMono (show (0:Fin 4)<1 by decide),s.strictMono (show (1:Fin 4)<2 by decide),s.strictMono (show (2:Fin 4)<3 by decide)]
private lemma tab3_eval (a b : Fin 4 ↪o CiiCoord 3) : ciiLinZ c3row (c3cert (quadOf a)) (quadOf b) = if b=a then 4 else 0 := by
  have t := List.all_eq_true.mp c3all _ (quadMem a)
  have z := List.all_eq_true.mp (show c3quads.all _ = true from t) _ (quadMem b)
  have h : quadOf b = quadOf a ↔ b=a := by
    constructor
    · intro he; ext i : 1; fin_cases i <;> first | exact congrArg Prod.fst he | exact congrArg (fun x : C3V => x.2.1) he | exact congrArg (fun x : C3V => x.2.2.1) he | exact congrArg (fun x : C3V => x.2.2.2) he
    · rintro rfl; rfl
  simpa only [beq_iff_eq,h] using z
theorem cii_collapse_three : I4 (K_CII1 3) = ⊤ := by
  apply cii_collapse_delta (ciiCoordE 3); intro a
  obtain ⟨w,hw,he⟩ := cii_linrow (I4 (K_CII1 3)) ciiFrame4 c3row (fun r => cii_row4 _ _ _) (c3cert (quadOf a))
  refine ⟨(1/4:ℝ) • w,(I4 _).smul_mem _ hw,?_⟩
  intro b
  have hv : (fun l => Pi.single ((ciiCoordE 3) (b l)) (1:ℝ)) = ciiFrame4 (quadOf b) := by funext l; fin_cases l <;> rfl
  rw [hv,smul_apply,he,tab3_eval]; split_ifs <;> norm_num
end CartanClassicalInstantonSymbols
