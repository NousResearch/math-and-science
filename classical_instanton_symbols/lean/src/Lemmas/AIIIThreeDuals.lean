import Lemmas.AIIIThreeCycles
namespace CartanClassicalInstantonSymbols
private def UU : Fin 3 → ℂ := ![Complex.I,0,0]
private def VV : Fin 5 → Fin 3 → ℂ := ![![0,1,0],![0,1,0],![0,Complex.I,0],![0,Complex.I,0],![0,1,1]]
private def WW : Fin 5 → Fin 3 → ℂ := ![![0,0,1],![0,0,Complex.I],![0,0,1],![0,0,Complex.I],![0,Complex.I,-Complex.I]]
private def pairTable : Fin 5 → Fin 5 → ℝ := ![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,-1,-1,0,1]]
private theorem evalW {ι : Type*} [Fintype ι] (ξ : ι → ℝ) (f : Alt ι 2) (a b c : ι → ℝ) : wedge1 ξ f ![a,b,c] = dotProduct ξ a * f ![b,c] - dotProduct ξ b * f ![a,c] + dotProduct ξ c * f ![a,b] := by
  rw [wedge_insert_apply, Fin.sum_univ_three]
  have e0 : (![a,b,c] ∘ (0:Fin 3).succAbove) = ![b,c] := by funext i; fin_cases i <;> rfl
  have e1 : (![a,b,c] ∘ (1:Fin 3).succAbove) = ![a,c] := by funext i; fin_cases i <;> rfl
  have e2 : (![a,b,c] ∘ (2:Fin 3).succAbove) = ![a,b] := by funext i; fin_cases i <;> rfl
  rw [e0,e1,e2]; norm_num; ring
private theorem killI3 {ι : Type*} [Fintype ι] (K : Submodule ℝ (Alt ι 2)) (a b c : ι → ℝ) (hp : ∀ w ∈ K, w ![a,b] = 0 ∧ w ![a,c] = 0 ∧ w ![b,c] = 0) (w : Alt ι 3) (hw : w ∈ I3 K) : w ![a,b,c] = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨ξ,κ,hκ,rfl⟩ := hw
    obtain ⟨h1,h2,h3⟩ := hp κ hκ
    simp [evalW,h1,h2,h3]
  | zero => rfl
  | add _ _ _ _ h1 h2 => simp [h1,h2]
  | smul _ _ _ h => simp [h]
set_option maxHeartbeats 8000000 in
theorem aiii_three_independent {q : ℕ} (j k l : Fin q) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (c : Fin 5 → ℝ) (h : (∑ i, c i • aiiiF3 j i) ∈ (I3 (K_AIII 3 q) ⊔ LinearMap.range (wedge1 (aiiiCoord (0:Fin 3) j 0)))) : c = 0 := by
  classical
  let e (x : Fin q) := (Pi.single x 1 : Fin q → ℝ)
  let d := e j + e k + e l
  let f := e j - e k
  let g := e j + e k - 2 • e l
  have hd : dotProduct d f = 0 ∧ dotProduct d g = 0 ∧ dotProduct f g = 0 := by
    norm_num [d,f,g,e, add_dotProduct,sub_dotProduct,single_dotProduct,hjk,hjl,hkl, Ne.symm hjk]
  have hcol : d j = 1 ∧ f j = 1 ∧ g j = 1 := by simp [d,f,g,e,hjk,hjl]
  have hu (i : Fin 5) : (dotProduct (fun r => star (VV i r)) UU = 0) ∧ (dotProduct (fun r => star (WW i r)) UU = 0) ∧ (dotProduct (fun r => star (WW i r)) (VV i) = 0) := by
    fin_cases i <;> norm_num [dotProduct,Fin.sum_univ_three,VV,WW,UU]
  let X := aiiiFrame UU d
  let Y (i) := aiiiFrame (VV i) f
  let Z (i) := aiiiFrame (WW i) g
  let ξ := aiiiCoord (0:Fin 3) j 0
  have hker (i : Fin 5) : dotProduct ξ X = 0 ∧ dotProduct ξ (Y i) = 0 ∧ dotProduct ξ (Z i) = 0 := by
    fin_cases i <;> simp [ξ, X,Y,Z,aiiiCoord,single_dotProduct,aiiiFrame,UU,VV,WW]
  have hk (i : Fin 5) (w : Alt _ 2) (hw : w ∈ K_AIII 3 q) : w ![X,Y i] = 0 ∧ w ![X,Z i] = 0 ∧ w ![Y i,Z i] = 0 :=
    ⟨aiiiFrame_zero _ _ _ _ (hu i).1 hd.1 _ hw, aiiiFrame_zero _ _ _ _ (hu i).2.1 hd.2.1 _ hw, aiiiFrame_zero _ _ _ _ (hu i).2.2 hd.2.2 _ hw⟩
  have hp (i n : Fin 5) : aiiiF3 j n ![X,Y i,Z i] = pairTable i n := by
    fin_cases i <;> fin_cases n <;> norm_num [aiiiF3, pairTable, wedge_triple_apply, aiiiCoord,single_dotProduct, X,Y,Z,aiiiFrame,UU,VV,WW,hcol.1,hcol.2.1,hcol.2.2]
  obtain ⟨w, hw, _, ⟨α,rfl⟩, he⟩ := Submodule.mem_sup.mp h
  have eqs (i : Fin 5) : ∑ n, c n * pairTable i n = 0 := by
    have H := DFunLike.congr_fun he ![X,Y i,Z i]
    have hz := killI3 _ _ _ _ (hk i) w hw
    have hz' : wedge1 ξ α ![X,Y i,Z i] = 0 := by rw [evalW, (hker i).1,(hker i).2.1,(hker i).2.2]; ring
    change w ![X,Y i,Z i] + wedge1 ξ α ![X,Y i,Z i] = _ at H
    simpa [sum_apply,hp,hz,hz'] using H.symm
  have h0 := eqs 0; have h1 := eqs 1; have h2 := eqs 2; have h3 := eqs 3; have h4 := eqs 4
  simp [Fin.sum_univ_five,pairTable] at h0 h1 h2 h3 h4
  funext i
  have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases hi with rfl|rfl|rfl|rfl|rfl <;> change _ = (0:ℝ) <;> linarith
end CartanClassicalInstantonSymbols
