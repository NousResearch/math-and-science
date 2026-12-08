import Lemmas.FourSyzygyRows
namespace F4Sp3Sp1InstantonComplex.FourSyz
open C3Sparse ZRows
abbrev U := Fin 28
def D (a b : U) : ℤ := if a=b then 1 else 0
lemma Dmul (a b : U) (x : ℤ) : (if a=b then x else 0) = D a b*x := by simp [D,ite_mul]
noncomputable def sel (i : U) (x y z : U) (g : Fin 24) : ℤ := D x i*fastSplitEntry g y z - D y i*fastSplitEntry g x z + D z i*fastSplitEntry g x y
lemma s3 (j : U) (g : Fin 24) (t : IncTuple 3) : zThree (j,g) t = sel j (t.val 0) (t.val 1) (t.val 2) g := by rw [zThree_apply]; simp only [Dmul,sel]
lemma s4 (i j : U) (g : Fin 24) (t : IncTuple 4) : zFour (i,j,g) t = D (t.val 0) i * sel j (t.val 1) (t.val 2) (t.val 3) g - D (t.val 1) i * sel j (t.val 0) (t.val 2) (t.val 3) g + D (t.val 2) i * sel j (t.val 0) (t.val 1) (t.val 3) g - D (t.val 3) i * sel j (t.val 0) (t.val 1) (t.val 2) g := by
 unfold zFour zWedge; rw [Fin.sum_univ_four]; simp only [s3,Dmul]; change D _ _*((-1:ℤ)^0*_) + D _ _*((-1:ℤ)^1*_) + D _ _*((-1:ℤ)^2*_) + D _ _*((-1:ℤ)^3*_) = _; simp only [pow_zero,one_mul,pow_one,neg_one_mul,neg_one_sq,show (-1:ℤ)^3= -1 by decide,mul_neg,sub_eq_add_neg]; rfl
lemma anti (i j : U) (g : Fin 24) (t : IncTuple 4) : zFour (i,j,g) t = -zFour (j,i,g) t := by simp only [s4,sel]; ring
def enc (i j : U) := j.val*(j.val-1)/2+i.val
def pp (k : ℕ) : U × U := let j := (1+(8*k+1).sqrt)/2; (Fin.ofNat 28 (k-j*(j-1)/2),Fin.ofNat 28 j)
private lemma pe : ∀ i j : U, i<j → pp (enc i j)=(i,j) ∧ enc i j<378 := by decide +kernel
def code (i j : U) (g : Fin 24) := 24*enc i j+g.val
def vw (n : ℕ) := let p := pp (n/24); row4 p.1 p.2 (Fin.ofNat 24 n)
def fw (n : ℕ) (t : IncTuple 4) : ℂ := val (vw n) (key4 (t.val 0) (t.val 1) (t.val 2) (t.val 3))
lemma fw_code (i j : U) (g : Fin 24) (h : i<j) (t : IncTuple 4) : fw (code i j g) t = (zFour (i,j,g) t : ℂ) := by
 have E : Fin.ofNat 24 (24*enc i j+g.val) = g := by apply Fin.ext; change (24*enc i j+g.val)%24=g.val; omega
 simp only [fw,vw,code,E,Nat.mul_add_div (by decide : 0<24),Nat.div_eq_of_lt g.isLt,add_zero,(pe i j h).1,rows_spec]
theorem all_mem {S : Submodule ℂ (CF 4)} (h : ∀ n<9072, fw n∈S) : C4a ≤ S := by
 rw [z_rows_spec.2]; apply Submodule.span_le.mpr; rintro _ ⟨⟨i,j,g⟩,rfl⟩
 change (fun t => (zFour (i,j,g) t : ℂ)) ∈ S
 have f (i j : U) (e : i<j) : (fun t => (zFour (i,j,g) t : ℂ)) ∈ S := by
  have := (pe i j e).2; have H := h (code i j g) (by unfold code; have := g.isLt; omega); exact (funext (fw_code i j g e)) ▸ H
 rcases lt_trichotomy i j with e|rfl|e
 · exact f i j e
 · have H : (fun t => (zFour (i,i,g) t : ℂ)) = (0:CF 4) := by funext t; have := anti i i g t; simp [show zFour (i,i,g) t=0 by omega]
   rw [H]; exact S.zero_mem
 · have H : (fun t => (zFour (i,j,g) t : ℂ)) = -(fun t => (zFour (j,i,g) t : ℂ)) := by funext t; simp only [Pi.neg_apply,←Int.cast_neg,anti i j g t]
   rw [H]; exact S.neg_mem (f j i e)
end F4Sp3Sp1InstantonComplex.FourSyz
