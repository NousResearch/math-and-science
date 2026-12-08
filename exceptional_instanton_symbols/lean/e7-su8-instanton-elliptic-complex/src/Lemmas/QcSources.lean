import Lemmas.QcProfile
namespace E7Su8InstantonComplex
abbrev QcRaw := Fin 70 × Fin 70 × Fin 63
def qcPack (w : QcWeight) : ℤ := ∑ u, 5^u.val*w u
lemma qcPack_add (w v : QcWeight) : qcPack (w+v) = qcPack w + qcPack v := by simp [qcPack,mul_add,Finset.sum_add_distrib]
def qcVTab := (List.finRange 70).map (fun i => (i,qcPack (qcVar i)))
def qcGTab := (List.finRange 63).map (fun g => (g,qcPack (qcGen g)))
def qcFind (w : ℤ) (vt : List (Fin 70 × ℤ)) (gt : List (Fin 63 × ℤ)) := gt.flatMap fun (g,c) =>
  vt.flatMap fun (i,a) => if a+c < w ∧ w ≤ a+c+97656 then vt.filterMap (fun (j,b) => if i<j ∧ a+b+c=w then some ((i,j,g) : QcRaw) else none) else []
set_option maxRecDepth 8192
private lemma bounds : ∀ j : Fin 70, 0 < qcPack (qcVar j) ∧ qcPack (qcVar j) ≤ 97656 := by decide +kernel
def qcRaw (p : QcIx) : QcRaw := (p.1.val 0,p.1.val 1,p.2)
theorem qc_raw_injective : Function.Injective qcRaw := by rintro ⟨t,g⟩ ⟨s,h⟩ hh; have e : (t.val 0,t.val 1,g) = (s.val 0,s.val 1,h) := hh; simp only [Prod.mk.injEq] at e; obtain ⟨e0,e1,rfl⟩ := e; congr 1; apply Subtype.ext; funext j; fin_cases j <;> assumption
theorem qc_sources_cover (p : QcIx) (w : QcWeight) (h : qcSource p = w) : qcRaw p ∈ qcFind (qcPack w) qcVTab qcGTab := by
  let i := p.1.val 0; let j := p.1.val 1; let g := p.2; let a := qcPack (qcVar i); let b := qcPack (qcVar j); let c := qcPack (qcGen g)
  have hw : a+b+c=qcPack w := by subst w; simp only [qcSource,qcPack_add]; rfl
  have ij : i < j := p.1.property (by decide : (0 : Fin 2)<1)
  have hg : (g,c) ∈ qcGTab := List.mem_map.mpr ⟨g,List.mem_finRange _,rfl⟩
  have hi : (i,a) ∈ qcVTab := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have hj : (j,b) ∈ qcVTab := List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  have hb : 0 < b ∧ b ≤ 97656 := bounds j
  have hlt : a+c<qcPack w ∧ qcPack w ≤ a+c+97656 := by omega
  apply List.mem_flatMap.mpr; refine ⟨_,hg,?_⟩; apply List.mem_flatMap.mpr; refine ⟨_,hi,?_⟩; dsimp only; rw [ite_eq_left hlt]; apply List.mem_filterMap.mpr; exact ⟨_,hj,by simp [ij,hw]; rfl⟩
end E7Su8InstantonComplex
