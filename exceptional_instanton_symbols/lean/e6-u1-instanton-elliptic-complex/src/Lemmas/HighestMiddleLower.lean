import Lemmas.HighestMiddleTable
namespace E6InstantonComplex.HB.Mid
noncomputable section
def headV (x y : J) (hx : x ≠ 0) : Tr := ⟨![0,x.castAdd 27,y.natAdd 27], Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; change 0<x.val; have hh : x.val ≠ 0 := fun h => hx (Fin.ext h); omega; change x.val<27+y.val; omega)⟩
lemma ret_zero (j:Fin 7) (u:Row j true) (k:TFLabel) : zrow u.1 (0,k) = 0 := by
 have h (i:Fin 3) : u.1.1 i ≠ 0 := ne_of_gt (lt_of_lt_of_le (Fin.pos_iff_ne_zero.mpr (u.2.2 rfl)) (u.1.2.monotone (Fin.zero_le i)))
 simp [zrow,colZ,h]
lemma head_zero (x y : J) (hx : x ≠ 0) (k:TFLabel) : zrow (headV x y hx) (0,k) = (chartZM k x y : ℂ) := by
 have H : x.castAdd 27 ≠ 0 := fun e => hx (Fin.ext (congrArg (fun t:IX => t.val) e)); have H' : y.natAdd 27 ≠ 0 := by intro e; have h := congrArg Fin.val e; simp at h
 change ((colZ 0 k _:ℤ):ℂ) = _; unfold colZ; rw [Fin.sum_univ_three]; change ((1*(if (0:IX)=0 then (coeff _ (x.castAdd 27) (y.natAdd 27) - coeff _ (y.natAdd 27) (x.castAdd 27)) else 0)+(-1)*(if x.castAdd 27=0 then _ else 0)+1*(if y.natAdd 27=0 then _ else 0):ℤ):ℂ) = _; simp only [ite_eq_right H,ite_eq_right H',ite_true,coeff,Fin.addCases_left,Fin.addCases_right,sub_zero,add_zero,mul_zero,one_mul]
lemma lower_from {j : Fin 7} {n : Nat} (T : Fin n → Nat) (P : Fin n → Pick) (ht : ∀ i, X (T i) ≠ 0 ∧ wtH (T i) = (j.val:ℤ)-1) (hdiag : ∀ i l, test (T i) (P l) = if i=l then 8 else 0) : n ≤ rk (defect j) := by
 classical
 let H (i:Fin n) : Head j := ⟨⟨headV (X (T i)) (Y (T i)) (ht i).1, (ht i).2,by simp⟩,rfl⟩
 let v (i:Fin n) := (Rspace j true).mkQ (zrow (H i).1.1)
 let f (p:Pick) : RowVec →ₗ[ℂ] ℂ := (p.2.1:ℂ) • LinearMap.proj (0,K p.1) + (p.2.2.2:ℂ) • LinearMap.proj (0,K p.2.2.1)
 have f0 (p:Pick) : Rspace j true ≤ (f p).ker := by
   apply Submodule.span_le.mpr; rintro _ ⟨u,rfl⟩; change _ * zrow u.1 (0,_) + _ * zrow u.1 (0,_) = 0; rw [ret_zero,ret_zero]; ring
 let g (p:Pick) := (Rspace j true).liftQ (f p) (f0 p)
 have ev (i l : Fin n) : g (P l) (v i) = if i=l then 8 else 0 := by
   change (f (P l)) (zrow (headV _ _ (ht i).1)) = _; change _ * zrow _ (0,_) + _ * zrow _ (0,_) = _; rw [head_zero,head_zero]; have hd := congrArg (fun z:ℤ => (z:ℂ)) (hdiag i l); simpa only [test,Int.cast_add,Int.cast_mul,Int.cast_ite,Int.cast_ofNat,Int.cast_zero] using hd
 have hi : LinearIndependent ℂ v := by
   apply Fintype.linearIndependent_iff.mpr; intro c hc l; have e := congrArg (g (P l)) hc; simp only [map_sum,map_smul,map_zero,ev,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at e; simpa using e
 have hle : Submodule.span ℂ (Set.range v) ≤ defect j := by apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩; exact Submodule.subset_span ⟨H i,rfl⟩
 have hh := Submodule.finrank_mono hle; rwa [finrank_span_eq_card hi,Fintype.card_fin] at hh
theorem lower (j : Fin 7) (h : j=2 ∨ j=3) : expected j ≤ rk (defect j) := by rcases h with rfl|rfl; exact lower_from twoT twoP two_ht two_diag; exact lower_from threeT threeP three_ht pivot_cert
end
end E6InstantonComplex.HB.Mid
