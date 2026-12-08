import Lemmas.QuarticOrbits
namespace E7Spin12Sp1InstantonComplex
private def qUniq (l : List (List ℤ)) := (Std.TreeSet.ofList l).toList
private lemma qUniq_mem (l : List (List ℤ)) (a : List ℤ) : a ∈ qUniq l ↔ a ∈ l := by simp [qUniq,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList]
private lemma qUniq_nd (l : List (List ℤ)) : (qUniq l).Nodup := Std.TreeSet.distinct_toList.imp (fun h e => h (by simp [e]))
def qcWeights : List (List ℤ) := qUniq ((List.finRange 64).flatMap fun i => ((List.finRange 64).filter (i < ·)).flatMap fun j => (List.finRange 69).map fun g => List.ofFn fun u => vecWt i u + vecWt j u + genWt g u)
private def tup (i j : Fin 64) (h : i < j) : IncTuple 2 := ⟨![i,j], Fin.strictMono_iff_lt_succ.mpr (by intro x; fin_cases x; exact h)⟩
theorem qc_mem_weights (x : List ℤ) : x ∈ qcWeights ↔ ∃ w ∈ ws, List.ofFn w = x := by
  simp only [qcWeights,qUniq_mem,List.mem_flatMap,List.mem_finRange,List.mem_filter,decide_eq_true_eq,true_and,List.mem_map,ws,Finset.mem_image,Finset.mem_univ]
  constructor
  · rintro ⟨i,j,hij,g,hg⟩; exact ⟨_,⟨(tup i j hij,g),rfl⟩,hg⟩
  · rintro ⟨_,⟨⟨s,g⟩,rfl⟩,rfl⟩; exact ⟨s.val 0,s.val 1,s.property (show (0:Fin 2)<1 by decide),g,rfl⟩
private lemma qc_sort {α : Type} [LinearOrder α] (l : List α) : l.mergeSort (fun a b => decide (a ≤ b)) = l.insertionSort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise' (r:=(· ≤ ·)) _ (List.pairwise_insertionSort ..) ((List.mergeSort_perm ..).trans (List.perm_insertionSort ..).symm)
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort (le:=fun (a b : α) => decide (a ≤ b)) (by intro a b c h h'; exact decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true h'))) (by intro a b; simpa using le_total a b) l
def qcListKey (d : Bool) (x : List ℤ) : List ℤ :=
  let w := repWt d x; let xs := (List.finRange 6).map (fun i => w i.castSucc); let z := w 6
  if d then xs.insertionSort (· ≤ ·) ++ [z] else
    let a := ((xs.map Int.natAbs).insertionSort (· ≤ ·)).map Int.ofNat
    [paritySign ((xs.filter (· < 0)).length) * a.headD 0] ++ a.drop 1 ++ [|z|]
private lemma rep_ofFn (d : Bool) (w : Weight) : repWt d (List.ofFn w) = w := by ext i; fin_cases i <;> rfl
theorem qc_key_ofFn (d : Bool) (w : Weight) : qcListKey d (List.ofFn w) = qKey d w := by simp only [qcListKey,qKey,rep_ofFn,qc_sort]
private lemma fiber {α β : Type} [DecidableEq β] (s : Finset α) (g : α → β) (r : β → ℕ) : (∑ k ∈ s.image g, (s.filter (fun x => g x=k)).card * r k) = ∑ x ∈ s, r (g x) := by simpa using Finset.sum_fiberwise_of_maps_to' (s:=s) (t:=s.image g) (g:=g) (fun w hw => Finset.mem_image_of_mem g hw) r
attribute [local irreducible] ws srcWt qKey qBlock
theorem qc_total_weights (d : Bool) (r : List ℤ → ℕ) (h : ∀ k ∈ ws.image (qKey d), Module.finrank ℂ (qBlock d (repWt d k)) = r k) : orbitTotal d = (qcWeights.map (fun x => r (qcListKey d x))).sum := by
  trans ∑ w ∈ ws, r (qKey d w)
  · unfold orbitTotal; rw [← fiber ws (qKey d) r]; apply Finset.sum_congr rfl; intro k hk; apply congrArg; apply h; convert hk using 1
  · have hws : qcWeights.toFinset = ws.image List.ofFn := by ext x; simp [qc_mem_weights]
    rw [← List.sum_toFinset _ (show qcWeights.Nodup from qUniq_nd _),hws,Finset.sum_image (fun _ _ _ _ h => List.ofFn_injective h)]; apply Finset.sum_congr rfl; intro x _; exact congrArg r (qc_key_ofFn d x).symm
end E7Spin12Sp1InstantonComplex
