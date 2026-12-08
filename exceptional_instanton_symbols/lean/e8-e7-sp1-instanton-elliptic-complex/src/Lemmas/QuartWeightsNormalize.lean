import Lemmas.QuartWeightsSource
namespace E8E7Sp1InstantonComplex.QuartWeights
open QuartSym Replay
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def pairReps : List Nat := [4402484355336,4469121292618,4473416259786,4539918983436,4539919114504,4610855213254,6597346861320,6601507610888,6668144548170,6672439515338,6738942235020,6738942238988,6738942370056,6809878468806,8800530866440,8867167803722,8871462770890,8937965494540,8937965625608,9008901724358]
def genReps : List Nat := [4610855213254,6809878468806,9008901724358,6672439515338,6738942370056]
def xs (x : Nat) := lows x ++ [dig x 8]
def validInput (x : Nat) (rs : List Nat) := ((xs x).all (fun d => d.val ≤ 12)) && (lc (xs x) == x) && rs.contains (lc (so (lows x) ++ [dig x 8]))
def chartOK (rs : List Nat) (x : Nat) := (xs x).all (fun d => d.val ≤ 12) = true ∧ lc (xs x) = x ∧ ∃ c ∈ rs, (lows x).Perm (lows c) ∧ dig c 8 = dig x 8
private theorem rep_enc : ∀ c ∈ genReps ++ pairReps, lc (xs c) = c := by decide +kernel
lemma input_ok (x : Nat) (rs : List Nat) (hr : rs=genReps ∨ rs=pairReps) (h : validInput x rs = true) : chartOK rs x := by
  simp only [validInput,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  let c := lc (so (lows x) ++ [dig x 8]); have hc : c ∈ rs := h.2
  have he := rep_enc c (by rcases hr with rfl|rfl; exact List.mem_append_left _ hc; exact List.mem_append_right _ hc)
  have hf : so (lows x) ++ [dig x 8] = xs c := by
    apply key_inj; simp [so,lows]; simp [xs,lows]; rw [key_lc _ (by simp [so,lows]),key_lc _ (by simp [xs,lows]),he]
  have hh := List.append_inj hf (by simp [so,lows]); exact ⟨h.1.1,h.1.2,c,hc,(List.perm_insertionSort _ _).symm.trans (.of_eq hh.1),by simpa using hh.2.symm⟩
def combinationsOK (p g : Nat) := (orders 8 (lows g)).all (fun v => let t := dig p 8 + dig g 8; let u := so ((lows p).zipWith (·+·) v); cellCodes.contains (lc (u++[t])))
private theorem cell_enc : ∀ c ∈ cellCodes, lc (xs c)=c := by decide +kernel
lemma sum_covered (d : Bool) (x y : Nat) (hx : chartOK pairReps x) (hy : chartOK genReps y) (hc : ∀ p ∈ pairReps, ∀ g ∈ genReps, combinationsOK p g=true) : x+y ∈ (cells d).flatMap cellKeys := by
  obtain ⟨xb,xe,p,hp,hxp,hxt⟩ := hx; obtain ⟨yb,ye,g,hg,hyg,hyt⟩ := hy
  obtain ⟨v,hv,hs⟩ := zip_perm hxp (lows y) (by simp [lows])
  have hov := (orders_spec 8 _ v (by simp [lows])).mpr (hv.symm.trans hyg)
  let t := dig p 8 + dig g 8; let u := so ((lows p).zipWith (·+·) v); let c := lc (u++[t])
  have hm : c ∈ cellCodes := List.contains_iff_mem.mp (List.all_eq_true.mp (hc p hp g hg) v hov)
  have vl : v.length=8 := by rw [←hv.length_eq]; simp [lows]
  have ul : u.length=8 := by simp [u,so,lows,vl]
  have hl : u++[t] = xs c := by apply key_inj; simp [ul]; simp [xs,lows]; rw [key_lc _ (by simp [ul]),key_lc _ (by simp [xs,lows]),cell_enc c hm]
  have hsplit := List.append_inj hl (by simp [ul,lows]); have ht : dig c 8=t := by simpa using hsplit.2.symm
  have hz := lift_cover d hm (hs.trans ((List.perm_insertionSort _ _).symm.trans (.of_eq hsplit.1))) ht
  change key ((lows x).zipWith (·+·) (lows y) ++ [t]) ∈ _ at hz
  have tt : t = dig x 8 + dig y 8 := congrArg₂ (·+·) hxt hyt
  rw [tt,key_lc _ (by simp [lows]),←zip_tail _ _ _ _ (by simp [lows])] at hz
  have ha := lc_add (xs x) (xs y) (by simp [xs,lows]) (by simpa using List.all_eq_true.mp xb) (by simpa using List.all_eq_true.mp yb)
  change lc ((xs x).zipWith (·+·) (xs y)) ∈ _ at hz; rwa [ha,xe,ye] at hz
end E8E7Sp1InstantonComplex.QuartWeights
