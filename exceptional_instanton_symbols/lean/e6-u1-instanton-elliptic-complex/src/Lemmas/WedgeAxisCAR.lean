import Lemmas.Frozen
namespace E6InstantonComplex
noncomputable section
namespace AxisCAR
abbrev I := Fin 54
def s1 (a : I) : IncTuple 1 := ⟨![a], Fin.strictMono_iff_lt_succ.mpr (fun k => Fin.elim0 k)⟩
def s2 (a b : I) (h : a < b) : IncTuple 2 := ⟨![a,b], Fin.strictMono_iff_lt_succ.mpr (fun k => by fin_cases k; exact h)⟩
def s3 (a b c : I) (h : a < b) (h' : b < c) : IncTuple 3 := ⟨![a,b,c], Fin.strictMono_iff_lt_succ.mpr (fun k => by fin_cases k; exact h; exact h')⟩
abbrev E {k} (t : IncTuple k) : Form k := EuclideanSpace.single t 1
@[simp] theorem E_apply {k} (s t : IncTuple k) : E s t = (if t=s then 1 else 0) := by classical simp [E, EuclideanSpace.single]
@[simp] theorem e_apply (a b : I) : eVec a b = if b=a then 1 else 0 := by simp [eVec]
@[simp] theorem tuple1_eq {t : IncTuple 1} {a : I} : t=s1 a ↔ t.1 0=a := by constructor; rintro rfl; rfl; intro h; apply Subtype.ext; funext j; fin_cases j; exact h
@[simp] theorem tuple2_eq {t : IncTuple 2} {a b : I} {h : a<b} : t=s2 a b h ↔ t.1 0=a ∧ t.1 1=b := by constructor; rintro rfl; exact ⟨rfl,rfl⟩; rintro ⟨h0,h1⟩; apply Subtype.ext; funext j; fin_cases j; exact h0; exact h1
@[simp] theorem tuple3_eq {t : IncTuple 3} {a b c : I} {h : a<b} {h' : b<c} : t=s3 a b c h h' ↔ t.1 0=a ∧ t.1 1=b ∧ t.1 2=c := by constructor; rintro rfl; exact ⟨rfl,rfl,rfl⟩; rintro ⟨h0,h1,h2⟩; apply Subtype.ext; funext j; fin_cases j; exact h0; exact h1; exact h2
lemma w2 (x : V) (v : Form 1) (t : IncTuple 2) : wedge1 x v t = x (t.1 0)*v (s1 (t.1 1)) - x (t.1 1)*v (s1 (t.1 0)) := by
  have h0 : (⟨t.1 ∘ Fin.succ, t.2.comp Fin.strictMono_succ⟩ : IncTuple 1) = _ := (@tuple1_eq _ (t.1 1)).2 rfl
  have h1 : (⟨t.1 ∘ (1 : Fin 2).succAbove, t.2.comp (Fin.strictMono_succAbove _)⟩ : IncTuple 1) = _ := (@tuple1_eq _ (t.1 0)).2 rfl
  simp [wedge1, Fin.sum_univ_two, h0,h1, sub_eq_add_neg]
lemma w3 (x : V) (v : Form 2) (t : IncTuple 3) : wedge1 x v t = x (t.1 0)*v (s2 (t.1 1) (t.1 2) (t.2 (by decide))) - x (t.1 1)*v (s2 (t.1 0) (t.1 2) (t.2 (by decide))) + x (t.1 2)*v (s2 (t.1 0) (t.1 1) (t.2 (by decide))) := by
  have h0 : (⟨t.1 ∘ Fin.succ, t.2.comp Fin.strictMono_succ⟩ : IncTuple 2) = s2 (t.1 1) (t.1 2) (t.2 (by decide)) := tuple2_eq.mpr ⟨rfl,rfl⟩
  have h1 : (⟨t.1 ∘ (1:Fin 3).succAbove,t.2.comp (Fin.strictMono_succAbove _)⟩ : IncTuple 2) = s2 (t.1 0) (t.1 2) (t.2 (by decide)) := tuple2_eq.mpr ⟨rfl,rfl⟩
  have h2 : (⟨t.1 ∘ (2:Fin 3).succAbove,t.2.comp (Fin.strictMono_succAbove _)⟩ : IncTuple 2) = s2 (t.1 0) (t.1 1) (t.2 (by decide)) := tuple2_eq.mpr ⟨rfl,rfl⟩
  simp [wedge1, Fin.sum_univ_three, h0,h1,h2,sub_eq_add_neg]
end AxisCAR
end
end E6InstantonComplex
