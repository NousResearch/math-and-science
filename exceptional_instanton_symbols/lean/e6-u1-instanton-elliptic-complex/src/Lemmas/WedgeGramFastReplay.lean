import Lemmas.WedgeGramReplay
namespace E6InstantonComplex
set_option maxRecDepth 8000
def wgCode : TFLabel → Fin 79
  | .inl n => ⟨n.val,by omega⟩
  | .inr n => ⟨52+n.val,by omega⟩
private lemma decoded : ∀ k : TFLabel, tfLabelAt (wgCode k).val = k := by decide +kernel
def wgTables : Vector (WGArray 54) 79 := Vector.ofFn fun k => wgPack (wgEntry (tfLabelAt k.val))
def wgCrossFast (i j : Fin 54) (k l : TFLabel) : ℤ :=
  let a := (wgTables.get (wgCode k)).get i
  let b := (wgTables.get (wgCode l)).get j
  (List.ofFn fun r : Fin 54 => tfWeight r * a.get r * b.get r).sum
lemma wgCrossFast_eq (i j : Fin 54) (k l : TFLabel) : wgCrossFast i j k l = wgCross i j k l := by simp only [wgCrossFast,wgTables,wgPack,wgCross,List.sum_ofFn,Vector.get_ofFn,decoded]
def wgFastEntry (u v : WGLabel) : ℤ := (if u=v then 3456 else 0) - tfWeight v.1 * ((tfInvRow u.2).map (fun c => c.2 * wgCrossFast u.1 v.1 v.2 c.1)).sum
lemma wgFastEntry_eq (u v : WGLabel) : wgFastEntry u v = wgMatrixInt u v := by simp only [wgFastEntry,wgCrossFast_eq,wgMatrixInt,Matrix.of_apply,wgDualCross]
def wgFastLiteral (g : WGGrade) : WGArray (wgItems g).length := let L := (wgItems g).toArray; wgPack fun i j => wgFastEntry (L[i.val]'(by simp [L])) (L[j.val]'(by simp [L]))
lemma wgFastLiteral_eq (g : WGGrade) : wgFastLiteral g = wgLiteral g := by unfold wgFastLiteral wgLiteral; apply congrArg wgPack; funext i j; simp [wgFastEntry_eq]
def wgFastReplay (g : WGGrade) := wgAllZero (wgArrP (wgFastLiteral g))
theorem wgFastReplay_sound (g : WGGrade) (h : wgFastReplay g = true) : wgIP (wgBlock g) = 0 := wgReplay_sound g (by simpa only [wgFastReplay,wgReplay,wgFastLiteral_eq] using h)
end E6InstantonComplex
