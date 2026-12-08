import Lemmas.HighestLowPairs
import Lemmas.HighestLowReflection
namespace E6InstantonComplex.HB.Low
abbrev LRow := RCSparse.Row GradeIdealIndex
def pf (a b : IX) : ZList := Fin.addCases (m:=27) (n:=27) (fun x => Fin.addCases (m:=27) (n:=27) (fun _ => []) (fun y => cached x y) b) (fun _ => []) a
def pr (a b : IX) : ZList := pf a b ++ RCSparse.scaleRow (-1) (pf b a)
lemma pf_ok (a b : IX) (k : TFLabel) : RCSparse.coeff (pf a b) k = coeff (chartZM k) a b := by
 induction a using (Fin.addCases (m:=27) (n:=27)) <;> induction b using (Fin.addCases (m:=27) (n:=27)) <;> simp only [pf,coeff,Fin.addCases_left,Fin.addCases_right,RCSparse.coeff_nil,value]
def axR (a : IX) (r : ZList) : LRow := r.map fun p => ((a,p.1),p.2)
lemma ax_ok (a : IX) (r : ZList) (c : GradeIdealIndex) : RCSparse.coeff (axR a r) c = if a=c.1 then RCSparse.coeff r c.2 else 0 := by
 rcases c with ⟨b,k⟩
 induction r with
 | nil => simp [axR]
 | cons p r ih => simp only [axR,List.map_cons,RCSparse.coeff_cons,Prod.mk.injEq] at *; rw [ih]; split_ifs <;> simp_all
def row (u : Tr) : LRow := axR (u.1 0) (pr (u.1 1) (u.1 2)) ++ RCSparse.scaleRow (-1) (axR (u.1 1) (pr (u.1 0) (u.1 2))) ++ axR (u.1 2) (pr (u.1 0) (u.1 1))
lemma row_ok (u : Tr) (c : GradeIdealIndex) : RCSparse.coeff (row u) c = colZ c.1 c.2 u := by
 unfold colZ; rw [Fin.sum_univ_three]
 change _ = 1*(if u.1 0=c.1 then coeff _ (u.1 1) (u.1 2)-coeff _ (u.1 2) (u.1 1) else 0) + (-1)*(if u.1 1=c.1 then coeff _ (u.1 0) (u.1 2)-coeff _ (u.1 2) (u.1 0) else 0) + 1*(if u.1 2=c.1 then coeff _ (u.1 0) (u.1 1)-coeff _ (u.1 1) (u.1 0) else 0)
 simp only [row,pr,RCSparse.coeff_append,RCSparse.coeff_scale,ax_ok,pf_ok,neg_one_mul,one_mul,sub_eq_add_neg]
def comb (w : List (Tr × ℤ)) : LRow := RCSparse.bindRow w row
lemma comb_ok (w : List (Tr × ℤ)) (c : GradeIdealIndex) : RCSparse.coeff (comb w) c = (w.map (fun p => p.2 * colZ c.1 c.2 p.1)).sum := by
 induction w with
 | nil => rfl
 | cons p w ih => change RCSparse.coeff (RCSparse.scaleRow p.2 (row p.1) ++ comb w) c = _; simp [ih,row_ok]
def zeros (r : LRow) := r.all (fun p => RCSparse.coeff r p.1 == 0)
private lemma allz (r : LRow) (h : zeros r = true) (c : GradeIdealIndex) : RCSparse.coeff r c = 0 := by
 by_cases e : ∃ p ∈ r, p.1=c
 · obtain ⟨p,hp,rfl⟩ := e; exact beq_iff_eq.mp (List.all_eq_true.mp h p hp)
 · unfold RCSparse.coeff; apply List.sum_eq_zero; intro z hz; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz; rw [if_neg (fun eq => e ⟨p,hp,eq⟩)]
def check (u : Tr) (w : List (Tr × ℤ)) := w.all (fun p => decide (wt p.1 = wt u ∧ p.1.1 0 ≠ 0)) && zeros (row u ++ RCSparse.scaleRow (-1) (comb w))
theorem sound (j : Fin 7) (u : Tr) (hu : wt u = (j.val:ℤ)-1) (w : List (Tr × ℤ)) (h : check u w = true) : zrow u ∈ Rspace j true := by
 obtain ⟨hk,he⟩ := Bool.and_eq_true_iff.mp h
 apply toSpan j u w
 · intro p hp; have hh := of_decide_eq_true (List.all_eq_true.mp hk p hp); exact ⟨hh.1.trans hu,hh.2⟩
 · intro c; have H := allz _ he c; simp only [RCSparse.coeff_append,RCSparse.coeff_scale,row_ok,comb_ok,neg_one_mul] at H; omega
end E6InstantonComplex.HB.Low
