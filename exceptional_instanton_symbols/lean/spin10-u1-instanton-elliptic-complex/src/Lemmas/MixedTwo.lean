import Lemmas.TupleAlternating
import Lemmas.RealComplexParts
import Lemmas.RealThreeColumns
import Lemmas.SplitRankMatrix
namespace Spin10InstantonComplex
noncomputable section
namespace MixedTwo
private def lo (a : Fin 32) : Fin 32 := ⟨a.val%16, by omega⟩
private def hi (a : Fin 32) : Fin 32 := ⟨a.val%16+16, by omega⟩
private def s (a : Fin 32) : ℤ := if a.val < 16 then 1 else -1
private def col (a : Fin 32) : CV := axis (lo a) + (Complex.I * (s a : ℂ)) • axis (hi a)
private def L : CV →ₗ[ℂ] CV := (Pi.basisFun ℂ (Fin 32)).constr ℂ col
private theorem L_axis (a : Fin 32) : L (axis a) = col a := by simpa only [L,axis,Pi.basisFun_apply] using (Pi.basisFun ℂ (Fin 32)).constr_basis ℂ col a
private theorem data32 : ∀ a : Fin 32, lo (lo a) = lo a ∧ lo (hi a) = lo a ∧ hi (lo a) = hi a ∧ hi (hi a) = hi a ∧ s (lo a) = 1 ∧ s (hi a) = -1 ∧ (a = lo a ∨ a = hi a) := by decide
private theorem surj : Function.Surjective L := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← (Pi.basisFun ℂ (Fin 32)).span_eq,Submodule.span_le]
  rintro _ ⟨a,rfl⟩; rw [Pi.basisFun_apply]; change axis a ∈ L.range
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := data32 a
  have low : L (axis (lo a)) = axis (lo a) + Complex.I • axis (hi a) := by simp [L_axis,col,h₁,h₃,h₅]
  have high : L (axis (hi a)) = axis (lo a) - Complex.I • axis (hi a) := by simp [L_axis,col,h₂,h₄,h₆,sub_eq_add_neg]
  rcases h₇ with e|e
  · refine ⟨(2:ℂ)⁻¹ • (axis (lo a)+axis (hi a)),?_⟩
    rw [map_smul,map_add,low,high]; conv_rhs => rw [e]
    module
  · refine ⟨(2*Complex.I)⁻¹ • (axis (lo a)-axis (hi a)),?_⟩
    rw [map_smul,map_sub,low,high]; conv_rhs => rw [e]
    have he (x y : CV) : (x+Complex.I•y) - (x-Complex.I•y) = (2*Complex.I) • y := by module
    rw [he,smul_smul,inv_mul_cancel₀ (by simp),one_smul]
private def G : CV ≃ₗ[ℂ] CV := LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.mpr surj,surj⟩
private theorem G_axis (a : Fin 32) : G (axis a) = col a := L_axis a
private theorem swapTwo (F : EAlt 2) (u v : CV) : F ![v,u] = -F ![u,v] := by
  have e : ![u,v] ∘ Equiv.swap (0:Fin 2) 1 = ![v,u] := by funext i; fin_cases i <;> simp
  rw [← e]; exact F.map_swap _ (by decide : (0:Fin 2) ≠ 1)
private theorem expandTwo (F : EAlt 2) (u v x y : CV) (a b : ℂ) : F ![u+a•v,x+b•y] = F ![u,x] + b*F ![u,y] + a*F ![v,x] + a*b*F ![v,y] := by
  have e (w : CV) : F ![w,x+b•y] = F ![w,x]+b*F ![w,y] := by
    rw [swapTwo F (x+b•y) w,F.map_vecCons_add,F.map_vecCons_smul,swapTwo F w x,swapTwo F w y]; simp [add_comm]
  rw [F.map_vecCons_add,F.map_vecCons_smul,e,e]; simp [smul_eq_mul]; ring
private def pair (r c : Fin 32) (h : r < c) : IncTuple 2 := ⟨![r,c],Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; exact h)⟩
private theorem upEval (w : CF 2) (r c : Fin 32) (h : r < c) : tupleAlt 2 w ![axis r,axis c] = w (pair r c h) := by
  convert tupleAlt_eval 2 w (pair r c h) using 2
  funext i; fin_cases i <;> rfl
private theorem evaluate (w : CF 2) (t : IncTuple 2) : tuplePull G 2 w t = tupleAlt 2 w ![G (axis (t.val 0)),G (axis (t.val 1))] := by
  rw [← tupleAlt_eval 2 (tuplePull G 2 w) t]; simp only [tuplePull,LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change tupleAlt 2 w (fun j => G (axis (t.val j))) = _
  congr 1; funext i; fin_cases i <;> rfl
private def emb : Form 2 →ₗ[ℝ] CF 2 where
  toFun u t := (u t : ℂ)
  map_add' := by intro a b; ext t; simp
  map_smul' := by intro r a; funext t; simp [Complex.real_smul]
private def spin (i j : Fin 10) (r c : Fin 32) : ℤ :=
  let g := applyGamma j (evenBit5 ⟨c.val%16,Nat.mod_lt _ (by decide)⟩)
  let h := applyGamma i g.1
  let p := mulPhase g.2.1 g.2.2 h.2.1 h.2.2
  if evenIdx16 h.1 = ⟨r.val%16,Nat.mod_lt _ (by decide)⟩ then
    if !p.1 then (if (r.val < 16) = (c.val < 16) then p.2 else 0)
    else if !(r.val < 16) && (c.val < 16) then p.2
    else if (r.val < 16) && !(c.val < 16) then -p.2 else 0 else 0
private def ent (g : SG) (r c : Fin 32) : ℤ := match g with
  | none => if r.val%16 = c.val%16 then (if !(r.val<16) && (c.val<16) then 1 else if (r.val<16) && !(c.val<16) then -1 else 0) else 0
  | some p => spin p.val.1 p.val.2 r c
private theorem entCast (g : SG) (t : IncTuple 2) : (ent g (t.val 0) (t.val 1) : ℝ) = realGen g t := by
  cases g with
  | none => change (_:ℝ) = kahlerEntry _ _; unfold ent kahlerEntry; push_cast; rfl
  | some p => change (spin _ _ _ _ : ℝ) = spin10Entry _ _ _ _; unfold spin spin10Entry; push_cast; rfl
private def ord (g : SG) (r c : Fin 32) : ℤ := if r<c then ent g r c else if c<r then -ent g c r else 0
private theorem ordCast (g : SG) (r c : Fin 32) : tupleAlt 2 (emb (realGen g)) ![axis r,axis c] = (ord g r c : ℂ) := by
  have ltval (a b : Fin 32) (h : a < b) : tupleAlt 2 (emb (realGen g)) ![axis a,axis b] = (ent g a b : ℂ) := by
    rw [upEval _ a b h]; change ((realGen g (pair a b h) : ℝ) : ℂ) = _
    rw [← entCast]; push_cast; rfl
  rcases lt_trichotomy r c with h|rfl|h
  · simpa [ord,h] using ltval r c h
  · rw [(tupleAlt 2 _).map_eq_zero_of_eq ![axis r,axis r] (i := 0) (j := 1) rfl (by decide)]; simp [ord]
  · rw [swapTwo _ (axis c) (axis r),ltval c r h]; simp [ord,h,not_lt.mpr h.le]
private def targ (g : SG) (r c : Fin 32) : ℤ := match g with
  | none => if c.val = r.val+16 then 1 else 0
  | some p =>
    let b := applyGamma p.val.2 (evenBit5 ⟨c.val%16,Nat.mod_lt _ (by decide)⟩)
    let d := applyGamma p.val.1 b.1
    if r.val<16 ∧ 16≤c.val ∧ r.val = (evenIdx16 d.1).val then b.2.2*d.2.2 else 0
private theorem targCast (g : SG) (t : IncTuple 2) : (targ g (t.val 0) (t.val 1) : ℂ) = splitColumn g t := by
  convert baseZ_cast g t using 2; cases g <;> rfl
private def phase (g : SG) : ℕ := g.elim 1 (fun p => p.val.1.val%2+p.val.2.val%2)
private def cr (g : SG) : ℤ := if phase g=0 then 2 else if phase g=2 then -2 else 0
private def ci (g : SG) : ℤ := if phase g=1 then 2 else 0
private def scalar (g : SG) : ℂ := (cr g : ℂ)+Complex.I*(ci g : ℂ)
private def okM (g : SG) (r c : Fin 32) : Bool := r ≥ c || ((ord g (lo r) (lo c) - s r * s c * ord g (hi r) (hi c) == cr g * targ g r c) && (s c*ord g (lo r) (hi c) + s r*ord g (hi r) (lo c) == ci g * targ g r c))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem certificate : ∀ g : SG, ∀ r c : Fin 32, okM g r c = true := by decide +kernel
private theorem scalar_ne (g : SG) : scalar g ≠ 0 := by
  have h : ∀ k : SG, cr k ≠ 0 ∨ ci k ≠ 0 := by decide
  intro e; have h₁ := congrArg Complex.re e; have h₂ := congrArg Complex.im e
  simp [scalar,Complex.mul_re,Complex.mul_im] at h₁ h₂; exact (h g).elim (fun n => n h₁) (fun n => n h₂)
private theorem gaussian (x y z w a b c d t : ℤ) (hr : x - a*b*w = c*t) (hi : b*y+a*z = d*t) : (x:ℂ) + (Complex.I*b)*y + (Complex.I*a)*z + (Complex.I*a)*(Complex.I*b)*w = ((c:ℂ)+Complex.I*d)*t := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> first | exact_mod_cast hr | exact_mod_cast hi
private theorem columns (g : SG) : tuplePull G 2 (emb (realGen g)) = scalar g • splitColumn g := by
  funext t; let r := t.val 0; let c := t.val 1
  have hlt : r < c := t.property (by decide : (0:Fin 2)<1)
  have h := certificate g r c
  simp [okM,not_le.mpr hlt] at h
  rw [evaluate]; simp only [G_axis,col,expandTwo,ordCast,Pi.smul_apply,smul_eq_mul,← targCast,scalar]
  exact gaussian _ _ _ _ _ _ _ _ _ h.1 h.2
private theorem fullRange : spin10u1Subspace = Submodule.span ℝ (Set.range realGen) := by
  have hs : spin10Subspace = Submodule.span ℝ (Set.range (realGen ∘ some)) := by
    unfold spin10Subspace; congr 1; ext w; constructor
    · rintro ⟨i,j,h,rfl⟩; exact ⟨⟨(i,j),h⟩,rfl⟩
    · rintro ⟨p,rfl⟩; exact ⟨_,_,p.property,rfl⟩
  rw [spin10u1Subspace,hs,← Submodule.span_union]; congr 1; ext w; constructor
  · rintro (⟨g,rfl⟩|rfl)
    · exact ⟨some g,rfl⟩
    · exact ⟨none,rfl⟩
  · rintro ⟨(_|g),rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨g,rfl⟩
private theorem fullExt : extendReal spin10u1Subspace = Submodule.span ℂ (Set.range (emb ∘ realGen)) := by
  rw [fullRange]
  let U := Submodule.span ℝ (Set.range realGen)
  let W := Submodule.span ℂ (Set.range (emb ∘ realGen))
  change extendReal U = W
  have hre : U ≤ (W.restrictScalars ℝ).comap emb := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩; exact Submodule.subset_span (Set.mem_range_self a)
  apply le_antisymm
  · intro w hw
    have e : w = emb (Rpart w) + Complex.I • emb (Ipart w) := by funext t; change w t = ((w t).re : ℂ) + Complex.I * ((w t).im : ℂ); rw [mul_comm,Complex.re_add_im]
    rw [e]; exact W.add_mem (hre hw.1) (W.smul_mem _ (hre hw.2))
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩; change liftPair (realGen a) 0 ∈ extendReal U
    exact ⟨by rw [Rpart_lift]; exact Submodule.subset_span (Set.mem_range_self a),by rw [Ipart_lift]; exact U.zero_mem⟩
end MixedTwo
open MixedTwo in
theorem mixedTwo_exists : ∃ g : CV ≃ₗ[ℂ] CV, (extendReal spin10u1Subspace).map (tuplePull g 2).toLinearMap = splitTwo := by
  refine ⟨G,?_⟩; rw [fullExt,Submodule.map_span,← Set.range_comp]
  change Submodule.span ℂ (Set.range (fun a => tuplePull G 2 (emb (realGen a)))) = _
  have hs : splitTwo = Submodule.span ℂ (Set.range splitColumn) := splitTail_span_columns 0
  rw [hs]; apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨a,rfl⟩; change tuplePull G 2 (emb (realGen a)) ∈ _; rw [columns]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
  · rintro _ ⟨a,rfl⟩; have ha := Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := fun a => tuplePull G 2 (emb (realGen a))) a)
    change tuplePull G 2 (emb (realGen a)) ∈ _ at ha; rw [columns] at ha
    simpa [smul_smul,scalar_ne a] using Submodule.smul_mem _ (scalar a)⁻¹ ha
end
end Spin10InstantonComplex
