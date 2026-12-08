import Lemmas.CIICollapseRows
namespace CartanClassicalInstantonSymbols
def ciiLinZ {V : Type*} (row : ℕ → V → ℤ) (c : List (ℕ × ℤ)) (v : V) := (c.map (fun x => x.2 * row x.1 v)).sum
theorem cii_linrow {ι V : Type*} {k} (S : Submodule ℝ (Alt ι k)) (frame : V → Fin k → ι → ℝ) (row : ℕ → V → ℤ) (hr : ∀ i, ∃ w ∈ S, ∀ v, w (frame v) = (row i v : ℝ)) (c : List (ℕ × ℤ)) : ∃ w ∈ S, ∀ v, w (frame v) = (ciiLinZ row c v : ℝ) := by
  induction c with
  | nil => exact ⟨0,S.zero_mem,by simp [ciiLinZ]⟩
  | cons x l ih =>
    obtain ⟨z,hz,he⟩ := hr x.1; obtain ⟨w,hw,hf⟩ := ih
    exact ⟨(x.2:ℝ) • z + w,S.add_mem (S.smul_mem _ hz) hw,by intro v; simp [he,hf,ciiLinZ]⟩
private def triples : List (CiiTriple 2) := (List.finRange 8).flatMap fun a => (List.finRange 8).flatMap fun b => ((List.finRange 8).filter fun c => a<b && b<c).map fun c => (a,b,c)
private def tripleOf (s : Fin 3 ↪o CiiCoord 2) : CiiTriple 2 := (s 0,s 1,s 2)
private lemma tripleMem (s : Fin 3 ↪o CiiCoord 2) : tripleOf s ∈ triples := by
  apply List.mem_flatMap.mpr; refine ⟨_,List.mem_finRange (s 0),List.mem_flatMap.mpr ⟨_,List.mem_finRange (s 1),List.mem_map.mpr ⟨s 2,?_,rfl⟩⟩⟩
  simp [s.strictMono (show (0:Fin 3)<1 by decide),s.strictMono (show (1:Fin 3)<2 by decide)]
private def gen2 (r : ℕ) : CiiGen 2 := if r%9<6 then .diag (Fin.ofNat 2 (r%9/3)) (Fin.ofNat 3 r) else .left (Fin.ofNat 3 r)
private def row2 (r : ℕ) := ciiZ3 (q:=2) (Fin.ofNat 8 (r/9)) (gen2 r)
private def certs : List (List (ℕ × ℤ)) := [[(2,-2)],[(1,2)],[(36,1),(39,1),(42,1)],[(45,1),(48,1),(51,1)],[(41,1),(54,1),(60,1)],[(40,-1),(63,1),(69,1)],[(0,-2)],[(37,1),(40,1),(43,1)],[(41,-1),(46,1),(52,1)],[(48,1),(55,1),(61,1)],[(39,1),(64,1),(70,1)],[(38,1),(41,1),(44,1)],[(40,1),(47,1),(53,1)],[(39,-1),(56,1),(62,1)],[(48,1),(65,1),(71,1)],[(0,1),(3,1),(6,1)],[(1,1),(4,1),(7,1)],[(2,1),(5,1),(8,1)],[(2,1),(5,-1),(8,1)],[(1,-1),(4,1),(7,-1)],[(0,1),(3,-1),(6,1)],[(9,-2)],[(38,-1),(41,1),(44,1)],[(40,1),(47,-1),(53,1)],[(39,-1),(56,-1),(62,1)],[(48,1),(65,-1),(71,1)],[(37,1),(40,-1),(43,-1)],[(41,1),(46,1),(52,-1)],[(48,-1),(55,1),(61,-1)],[(39,-1),(64,1),(70,-1)],[(9,1),(12,1),(15,1)],[(2,-1),(13,1),(16,1)],[(1,1),(14,1),(17,1)],[(1,1),(14,-1),(17,1)],[(2,1),(13,1),(16,-1)],[(9,1),(12,-1),(15,1)],[(36,-1),(39,1),(42,1)],[(45,-1),(48,1),(51,1)],[(41,1),(54,-1),(60,1)],[(40,-1),(63,-1),(69,1)],[(2,1),(21,1),(24,1)],[(9,1),(22,1),(25,1)],[(0,-1),(23,1),(26,1)],[(0,-1),(23,-1),(26,1)],[(9,-1),(22,1),(25,-1)],[(2,1),(21,-1),(24,1)],[(1,-1),(30,1),(33,1)],[(0,1),(31,1),(34,1)],[(9,1),(32,1),(35,1)],[(9,1),(32,-1),(35,1)],[(0,-1),(31,1),(34,-1)],[(1,-1),(30,-1),(33,1)],[(41,-2)],[(40,2)],[(39,-2)],[(48,-2)]]
private def cert (v : CiiTriple 2) := certs.getD (triples.idxOf v) []
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
private lemma tab2 : triples.all (fun a => triples.all (fun b => ciiLinZ row2 (cert a) b == (if b=a then 2 else 0))) = true := by decide +kernel
private lemma tab2_eval (a b : Fin 3 ↪o CiiCoord 2) : ciiLinZ row2 (cert (tripleOf a)) (tripleOf b) = if b=a then 2 else 0 := by
  have z := List.all_eq_true.mp (List.all_eq_true.mp tab2 _ (tripleMem a)) _ (tripleMem b)
  have he : tripleOf b = tripleOf a ↔ b=a := by
    constructor
    · intro h; ext i : 1; fin_cases i <;> first | exact congrArg Prod.fst h | exact congrArg (fun x : CiiTriple 2 => x.2.1) h | exact congrArg (fun x : CiiTriple 2 => x.2.2) h
    · rintro rfl; rfl
  simpa only [beq_iff_eq,he] using z
theorem cii_collapse_two : I3 (K_CII1 2) = ⊤ := by
  apply cii_collapse_delta (ciiCoordE 2); intro a
  obtain ⟨w,hw,he⟩ := cii_linrow (I3 (K_CII1 2)) ciiFrame3 row2 (fun r => cii_row3 _ _) (cert (tripleOf a))
  refine ⟨(1/2:ℝ) • w,(I3 _).smul_mem _ hw,?_⟩
  intro b
  have hv : (fun l => Pi.single ((ciiCoordE 2) (b l)) (1:ℝ)) = ciiFrame3 (tripleOf b) := by funext l; fin_cases l <;> rfl
  rw [hv,smul_apply,he,tab2_eval]; split_ifs <;> norm_num
end CartanClassicalInstantonSymbols
