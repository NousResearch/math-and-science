import Lemmas.FrameTripleCode
namespace F4InstantonComplex.FrameCert
def tripleOK (v : IJK) := v.1 < v.2.1 ∧ v.2.1 < v.2.2
abbrev TripleCode := {v : IJK // tripleOK v}
def tripleEquiv : IncTuple 3 ≃ TripleCode where
  toFun p := ⟨code3 p,p.property (by decide : (0:Fin 3)<1),p.property (by decide : (1:Fin 3)<2)⟩
  invFun v := ⟨![v.val.1,v.val.2.1,v.val.2.2],Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; exact v.property.1; exact v.property.2)⟩
  left_inv p := by apply Subtype.ext; funext i; fin_cases i <;> rfl
  right_inv v := by apply Subtype.ext; rfl
private theorem triple_mem (v : IJK) : v ∈ tripleList ↔ tripleOK v := by
  rcases v with ⟨a,b,c⟩; simp [tripleList,List.mem_flatMap,pair_mem,List.mem_finRange,tripleOK]
private theorem triple_nodup : tripleList.Nodup := by
  unfold tripleList; apply List.nodup_flatMap.mpr; constructor
  · intro p _; apply List.Nodup.map (fun x y e => by injection e with _ e; injection e); apply List.Nodup.filter; exact List.nodup_finRange _
  · apply (show allPairs.Nodup by decide +kernel).pairwise_of_forall_ne; intro a _ b _ ne; apply List.disjoint_left.mpr; intro v hv hw; rcases List.mem_map.mp hv with ⟨i,_,rfl⟩; rcases List.mem_map.mp hw with ⟨j,_,e⟩; exact ne (congrArg (fun t : IJK => (t.1,t.2.1)) e.symm)
private instance : DecidablePred tripleOK := fun v => inferInstanceAs (Decidable (v.1<v.2.1 ∧ v.2.1<v.2.2))
theorem triple_sum (h : ℕ) (f : IJK → ℚ) : ((g3 h).map f).sum = ∑ p : IncTuple 3, if grade p = h then f (code3 p) else 0 := by
  have nd : (g3 h).Nodup := triple_nodup.filter _
  rw [← List.sum_toFinset f nd]
  have t : (g3 h).toFinset = (Finset.univ.filter tripleOK).filter (fun v => triGrade v=h) := by ext v; simp [g3,triple_mem]
  rw [t,Finset.sum_filter,Finset.sum_subtype (p:=tripleOK) _ (by simp) (fun v : IJK => if triGrade v=h then f v else 0)]
  rw [← tripleEquiv.sum_comp (fun v : TripleCode => if triGrade v.val=h then f v else 0)]
  simp only [tripleEquiv,Equiv.coe_fn_mk,grade_code3]
private theorem grade3_lt (p : IncTuple 3) : grade p < 32 := by rw [← grade_code3]; unfold triGrade code3; apply Nat.xor_lt_two_pow (n:=5); apply Nat.xor_lt_two_pow (n:=5) <;> unfold deg <;> split <;> omega; unfold deg; split <;> omega
private theorem trace_sumQ : (∑ p : IncTuple 3, (32 * ratFrame3 p p - ∑ q : IncTuple 3, ratFrame3 p q * ratFrame3 q p)) = ∑ h : Fin 32, blockTrace3 h.val := by
  symm
  let row (p : IncTuple 3) := 32*ratFrame3 p p - ∑ q, ratFrame3 p q * ratFrame3 q p
  let gr (p : IncTuple 3) : Fin 32 := ⟨grade p,grade3_lt p⟩
  calc
    _ = ∑ h : Fin 32, ∑ p ∈ Finset.univ.filter (fun p => gr p=h), row p := by
      apply Finset.sum_congr rfl; intro h _; rw [blockTrace3,triple_sum,Finset.sum_filter]; apply Finset.sum_congr rfl; intro p _
      by_cases e : grade p = h.val
      · have d : gr p = h := Fin.ext e; simp only [e,d,ite_true,co3_spec,triple_sum,row]; congr 1; apply Finset.sum_congr rfl; intro q _; by_cases eq : grade q=h.val
        · simp [eq]
        · simp [eq,rat3_cross p q (fun t => eq (t.symm.trans e))]
      · have d : gr p ≠ h := fun t => e (congrArg Fin.val t); simp [e,d]
    _ = _ := Finset.sum_fiberwise _ gr row
theorem trace3_blocks : LinearMap.trace ℝ (Form 3) ((32 : ℝ) • frame3 - frame3.comp frame3) = ((∑ h : Fin 32, blockTrace3 h.val : ℚ) : ℝ) := frame3_trace_rational.trans (congrArg (fun z : ℚ => (z:ℝ)) trace_sumQ)
end F4InstantonComplex.FrameCert
