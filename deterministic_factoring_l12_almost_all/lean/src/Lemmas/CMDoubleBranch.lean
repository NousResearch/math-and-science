import Lemmas.CuspSubtraction
open UpperHalfPlane Polynomial
namespace V7
/-- At a generic j two distinct fixed branches force divisibility by the square of the corresponding linear polynomial. -/
theorem cmDoubleBranch {p:ℕ} (hp:0<p) (F : R6[X]) (hF : FProduct p F) (z : ℍ) (h0 : jp z ≠ 0) (h1 : jp z ≠ 1728) (i j : Fin (p+1)) (hij : i ≠ j) (hi : jp (branch p i z)=jp z) (hj : jp (branch p j z)=jp z) : (X-C (jp z))^2 ∣ F.map rc := by
  classical
  let h (a : Fin (p+1)) (u : ℂ) := jp u - jp (branch p a u)
  have hv : (F.map rc).eval (jp z)=0 := by
    rw [eval_map,hF z z.im_pos]; exact Finset.prod_eq_zero (i:=i) (Finset.mem_univ _) (sub_eq_zero.mpr hi.symm)
  have hd (a : Fin (p+1)) : DifferentiableAt ℂ (h a) (z:ℂ) := by
    let v : ℍ := ⟨_,branch_upper hp a z⟩
    have hb : DifferentiableAt ℂ (branch p a) (z:ℂ) := by unfold branch; split <;> fun_prop
    exact (jp_hasDerivAt_eis z).differentiableAt.sub ((jp_hasDerivAt_eis v).differentiableAt.comp (f:=branch p a) (z:ℂ) hb)
  have hz : HasDerivAt (fun u => ∏ a, h a u) 0 (z:ℂ) := by
    apply (HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun a _ => (hd a).hasDerivAt)).congr_deriv
    apply Finset.sum_eq_zero; intro a _
    suffices H : (∏ b ∈ Finset.univ.erase a, h b z)=0 by rw [H,zero_smul]
    by_cases H : i=a
    · exact Finset.prod_eq_zero (i:=j) (Finset.mem_erase.mpr ⟨by grind,Finset.mem_univ _⟩) (sub_eq_zero.mpr hj.symm)
    · exact Finset.prod_eq_zero (i:=i) (Finset.mem_erase.mpr ⟨H,Finset.mem_univ _⟩) (sub_eq_zero.mpr hi.symm)
  have hZ : HasDerivAt (fun u => (F.map rc).eval (jp u)) 0 (z:ℂ) := by
    apply hz.congr_of_eventuallyEq
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with u hu
    rw [eval_map]; exact hF u hu
  have HC := ((F.map rc).hasDerivAt (jp z)).comp (z:ℂ) (jp_hasDerivAt_eis z).differentiableAt.hasDerivAt
  have H := HC.unique hZ
  have HD := (mul_eq_zero.mp H).resolve_right ((latticeCoordinate _ z.im_pos).2 h0 h1)
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show (F.map rc).IsRoot (jp z) from hv)
  have hq : Q.IsRoot (jp z) := by
    change Q.eval (jp z)=0
    simpa [hQ,derivative_mul] using HD
  obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr hq
  exact ⟨R,by rw [hQ,hR]; ring⟩
end V7
