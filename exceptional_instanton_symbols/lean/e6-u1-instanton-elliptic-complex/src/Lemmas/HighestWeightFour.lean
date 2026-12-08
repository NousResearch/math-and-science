import Lemmas.HighestFourTable
namespace E6InstantonComplex.HB.Four
noncomputable section
abbrev yy (b:Fin 10) : J := ⟨1+b.val,by omega⟩
abbrev z : IX := (0:J).castAdd 27
def vrow (i:X) : RowVec := fun c => if c.1=0 then (ref i c.2 : ℂ) else 0
def triple (i:X) (b:Fin 10) : Tr := ⟨![z,(x i).castAdd 27,(yy b).natAdd 27],Fin.strictMono_iff_lt_succ.mpr (by intro t; fin_cases t <;> first | (change 0<11+i.val; omega) | (change 11+i.val < 27+(1+b.val); omega))⟩
lemma wt3 (i:X) (b:Fin 10) : wt (triple i b)=3 := by unfold wt; change highestWeight z + (highestWeight ((x i).castAdd 27) + highestWeight ((yy b).natAdd 27)) = 3; simp only [highestWeight,z,x,yy,Fin.val_castAdd,Fin.val_natAdd,Fin.val_zero]; split_ifs <;> omega
private lemma pair_coeff (k:TFLabel) (a b:J) : coeff (chartZM k) (a.castAdd 27) (b.natAdd 27) = chartZM k a b ∧ coeff (chartZM k) (b.natAdd 27) (a.castAdd 27) = 0 ∧ coeff (chartZM k) (a.castAdd 27) (b.castAdd 27) = 0 := by simp only [coeff,Fin.addCases_left,Fin.addCases_right,and_self]
lemma triplerow (i:X) (b:Fin 10) (c:GradeIdealIndex) : zrow (triple i b) c = if c.1=0 then (chartZM c.2 (x i) (yy b):ℂ) else 0 := by
 have p0 : pairZ c.2 (drop (triple i b) 0) = chartZM c.2 (x i) (yy b) := by change coeff _ ((x i).castAdd 27) ((yy b).natAdd 27) - coeff _ ((yy b).natAdd 27) ((x i).castAdd 27) = _; rw [(pair_coeff ..).1,(pair_coeff ..).2.1,sub_zero]
 have p1 : pairZ c.2 (drop (triple i b) 1) = 0 := by change coeff _ z ((yy b).natAdd 27) - coeff _ ((yy b).natAdd 27) z = 0; rw [(pair_coeff ..).1,(pair_coeff ..).2.1,sub_zero]; exact off0 b c.2
 have p2 : pairZ c.2 (drop (triple i b) 2) = 0 := by change coeff _ z ((x i).castAdd 27) - coeff _ ((x i).castAdd 27) z = 0; rw [(pair_coeff ..).2.2,(pair_coeff ..).2.2,sub_self]
 change (colZ _ _ _:ℂ) = _; unfold colZ; rw [Fin.sum_univ_three,p0,p1,p2]; simp only [ite_self,mul_zero,add_zero,Fin.val_zero,pow_zero,one_mul]; rw [show (triple i b).1 0=0 from rfl]; by_cases h : c.1=0 <;> simp [h,eq_comm]
private lemma zeropure (u:Tr) (h:u.1 2 < 27) : zrow u = 0 := by
 have C (k:TFLabel) (a b:IX) (ha:a.val<27) (hb:b.val<27) : coeff (chartZM k) a b = 0 := by
   have l : a=Fin.castAdd 27 (⟨a.val,ha⟩:J) := Fin.ext rfl; have r : b=Fin.castAdd 27 (⟨b.val,hb⟩:J) := Fin.ext rfl; rw [l,r]; exact (pair_coeff ..).2.2
 have hu (i:Fin 3) : (u.1 i).val<27 := lt_of_le_of_lt (u.2.monotone (Fin.le_last i)) h
 funext c; change ((colZ c.1 c.2 u:ℤ):ℂ)=0; have he : colZ c.1 c.2 u=0 := by
   unfold colZ; apply Finset.sum_eq_zero; intro i _; have q : pairZ c.2 (drop u i)=0 := by
     unfold pairZ; rw [C c.2 ((drop u i).1 0) ((drop u i).1 1) (hu (i.succAbove 0)) (hu (i.succAbove 1)),C c.2 ((drop u i).1 1) ((drop u i).1 0) (hu (i.succAbove 1)) (hu (i.succAbove 0)),sub_self]
   simp [q]
 rw [he,Int.cast_zero]
private lemma shape : ∀ a b:IX, 0<a → a<b → 27≤b.val → highestWeight a + highestWeight b=1 → (11≤a.val ∧ a.val<27 ∧ 28≤b.val ∧ b.val<38) := by decide
theorem row_class (u:Head 4) : zrow u.1.1 = 0 ∨ ∃ n:X, zrow u.1.1 = vrow n ∨ zrow u.1.1 = -(vrow n) := by
 let t := u.1.1
 have h0 : t.1 0=0 := u.2
 by_cases hp : (t.1 2).val<27
 · exact Or.inl (zeropure t hp)
 have w := u.1.2.1; change highestWeight (t.1 0)+(highestWeight (t.1 1)+highestWeight (t.1 2))=3 at w; rw [h0,(highestWeight_top 0).2 rfl] at w
 have ha := t.2 (by decide : (0:Fin 3)<1); rw [h0] at ha
 obtain ⟨ha',ha'',hb',hb''⟩ := shape _ _ ha (t.2 (by decide : (1:Fin 3)<2)) (by omega) (by omega)
 let i : X := ⟨(t.1 1).val-11,by omega⟩; let b : Fin 10 := ⟨(t.1 2).val-28,by omega⟩
 have ht : t = triple i b := by
   apply Subtype.ext; funext n; fin_cases n
   · exact h0
   · apply Fin.ext; change (t.1 1).val = 11+((t.1 1).val-11); omega
   · apply Fin.ext; change (t.1 2).val = 27+(1+((t.1 2).val-28)); omega
 change zrow t = 0 ∨ ∃ n:X, zrow t = vrow n ∨ zrow t = -(vrow n); rw [ht]; rcases classify i b with H|⟨n,H|H⟩
 · left; funext c; rw [triplerow,H]; simp
 · right; refine ⟨n,Or.inl ?_⟩; funext c; rw [triplerow,H]; rfl
 · right; refine ⟨n,Or.inr ?_⟩; funext c; rw [triplerow,H]; by_cases hh : c.1=0 <;> simp [vrow,hh]
end
end E6InstantonComplex.HB.Four
