import Lemmas.HighestMiddleLower
import Lemmas.HighestLowPairs
namespace E6InstantonComplex.HB.Mid
abbrev ZList := List (Nat × Int)
def gen : TFLabel → Nat | .inl n => n.val | .inr n => 52+n.val
def axes (t:Nat) : IX × IX × IX := (Fin.ofNat 54 (t/2916),Fin.ofNat 54 (t/54),Fin.ofNat 54 t)
def enc (u:Tr) := ((u.1 0).val*54+(u.1 1).val)*54+(u.1 2).val
def dec (t:Nat) : Tr := let (a,b,c) := axes t; if h : a<b ∧ b<c then ⟨![a,b,c],Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; exact h.1; exact h.2)⟩ else ⟨![0,1,2],by decide⟩
lemma dec_enc (u:Tr) : dec (enc u) = u := by
 have he : axes (enc u) = (u.1 0,u.1 1,u.1 2) := by
   apply Prod.ext
   · apply Fin.ext; change ((enc u)/2916)%54 = (u.1 0).val; unfold enc; omega
   · apply Prod.ext
     · apply Fin.ext; change ((enc u)/54)%54 = (u.1 1).val; unfold enc; omega
     · apply Fin.ext; change (enc u)%54 = (u.1 2).val; unfold enc; omega
 unfold dec; rw [he]; dsimp only; rw [dite_eq_left ⟨u.2 (by decide : (0:Fin 3)<1),u.2 (by decide : (1:Fin 3)<2)⟩]; apply Subtype.ext; funext i; fin_cases i <;> rfl
def pvec (a b : IX) : Low.ZList := Fin.addCases (m:=27) (n:=27) (fun x => Fin.addCases (m:=27) (n:=27) (fun _ => []) (fun y => Low.cached x y) b) (fun _ => []) a
lemma pc (a b : IX) (k:TFLabel) : RCSparse.coeff (pvec a b) k = coeff (chartZM k) a b := by induction a using (Fin.addCases (m:=27) (n:=27)) <;> induction b using (Fin.addCases (m:=27) (n:=27)) <;> simp only [pvec,coeff,Fin.addCases_left,Fin.addCases_right,RCSparse.coeff_nil,Low.value]
lemma rev (a b : IX) (h:a<b) (k:TFLabel) : coeff (chartZM k) b a = 0 := by induction a using (Fin.addCases (m:=27) (n:=27)) <;> induction b using (Fin.addCases (m:=27) (n:=27)) <;> simp only [coeff,Fin.addCases_left,Fin.addCases_right]; simp only [Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd] at h; omega
def withAx (a:IX) (r:Low.ZList) : RCSparse.Row GradeIdealIndex := r.map fun p => ((a,p.1),p.2)
lemma ca (a:IX) (r:Low.ZList) (k:GradeIdealIndex) : RCSparse.coeff (withAx a r) k = if a=k.1 then RCSparse.coeff r k.2 else 0 := by
 rcases k with ⟨b,k⟩; induction r with | nil => simp [withAx] | cons p r ih => simp only [withAx,List.map_cons,RCSparse.coeff_cons,Prod.mk.injEq] at *; rw [ih]; split_ifs <;> simp_all
def tri (u:Tr) := withAx (u.1 0) (pvec (u.1 1) (u.1 2)) ++ RCSparse.scaleRow (-1) (withAx (u.1 1) (pvec (u.1 0) (u.1 2))) ++ withAx (u.1 2) (pvec (u.1 0) (u.1 1))
theorem tri_ok (u:Tr) (b:GradeIdealIndex) : RCSparse.coeff (tri u) b = colZ b.1 b.2 u := by
 have pp (t:IncTuple 2) : pairZ b.2 t = coeff (chartZM b.2) (t.1 0) (t.1 1) := by unfold pairZ; rw [rev (t.1 0) (t.1 1) (t.2 (by decide : (0:Fin 2)<1)) b.2,sub_zero]
 simp only [tri,RCSparse.coeff_append,RCSparse.coeff_scale,ca,pc,colZ,Fin.sum_univ_three,pp]; change _ = 1*(if u.1 0=b.1 then coeff _ (u.1 1) (u.1 2) else 0) + (-1)*(if u.1 1=b.1 then coeff _ (u.1 0) (u.1 2) else 0) + 1*(if u.1 2=b.1 then coeff _ (u.1 0) (u.1 1) else 0); simp only [one_mul]
end E6InstantonComplex.HB.Mid
