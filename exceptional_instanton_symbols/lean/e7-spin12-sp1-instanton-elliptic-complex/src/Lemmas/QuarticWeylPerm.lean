import Lemmas.QuarticWeylSwap
import Lemmas.QuarticWeylFlip
namespace E7Spin12Sp1InstantonComplex.QuarticWeyl
noncomputable abbrev rk (d : Bool) (w : Weight) := Module.finrank ℂ (qBlock d w)
def fromList (l : List ℤ) (z : ℤ) : Weight := fun j => (l ++ [z]).getD j.val 0
private theorem adj (d : Bool) (pre post : List ℤ) (x y z : ℤ) (hlen : (pre ++ x::y::post).length = 6) : rk d (fromList (pre ++ x::y::post) z) = rk d (fromList (pre ++ y::x::post) z) := by
  have hn : pre.length < 5 := by simp at hlen; omega
  let q : Fin 5 := ⟨pre.length,hn⟩
  have he : fromList (pre ++ x::y::post) z = swapA q (fromList (pre ++ y::x::post) z) := by
    funext j
    have hlam (l : List ℤ) : fromList (pre ++ l) z j = (pre ++ (l ++ [z])).getD j.val 0 := by simp [fromList,List.append_assoc]
    change (fromList (pre ++ x::y::post) z j) = (fromList (pre ++ y::x::post) z (swapC q j))
    let a : Fin 7 := ⟨pre.length,by omega⟩; let b : Fin 7 := ⟨pre.length+1,by omega⟩
    change _ = fromList _ z (Equiv.swap a b j)
    rcases lt_trichotomy j.val pre.length with h|h|h
    · have h1 : j ≠ a := fun e => by have := congrArg Fin.val e; change j.val = pre.length at this; omega
      have h2 : j ≠ b := fun e => by have := congrArg Fin.val e; change j.val = pre.length+1 at this; omega
      simp only [Equiv.swap_apply_of_ne_of_ne h1 h2,hlam,List.getD_append _ _ _ _ h]
    · have hj : j=a := Fin.ext h; subst j
      simp [Equiv.swap_apply_left,fromList,List.append_assoc,List.getD_eq_getElem?_getD,a,b]
    · by_cases hb : j.val = pre.length+1
      · have hj : j=b := Fin.ext hb; subst j
        simp [Equiv.swap_apply_right,fromList,List.append_assoc,List.getD_eq_getElem?_getD,a,b]
      · have h1 : j ≠ a := fun e => by have := congrArg Fin.val e; change j.val = pre.length at this; omega
        have h2 : j ≠ b := fun e => by have := congrArg Fin.val e; change j.val = pre.length+1 at this; omega
        have hk : j.val-pre.length = (j.val-pre.length-2)+2 := by omega
        simp only [Equiv.swap_apply_of_ne_of_ne h1 h2,hlam,List.getD_eq_getElem?_getD,List.getElem?_append,ite_eq_right (by omega : ¬ j.val < pre.length),List.cons_append]
        rw [hk]; rfl
  rw [he]; exact swap_rank d q _
theorem list_perm_rank (d : Bool) (z : ℤ) {l l' : List ℤ} (h : l.Perm l') (pre : List ℤ) (hl : (pre++l).length=6) : rk d (fromList (pre++l) z) = rk d (fromList (pre++l') z) := by
  induction h generalizing pre with
  | nil => rfl
  | cons a _ h => simpa [List.append_assoc] using h (pre++[a]) (by simpa using hl)
  | swap a b t => exact adj d pre t b a z hl
  | trans p q hp hq => exact (hp pre hl).trans (hq pre (by simpa [List.length_append,←p.length_eq] using hl))
def letters (w : Weight) := (List.finRange 6).map (fun i => w i.castSucc)
theorem rebuild (w : Weight) : fromList (letters w) (w 6) = w := by
  funext u; fin_cases u <;> rfl
theorem deleted_key_rank (w : Weight) : rk true (repWt true (qKey true w)) = rk true w := by
  have hk : qKey true w = (letters w).mergeSort ++ [w 6] := by simp only [qKey,letters,ite_true]
  rw [hk]
  calc _ = rk true (fromList (letters w) (w 6)) := list_perm_rank true _ (List.mergeSort_perm (letters w) _) [] (by simp [letters])
       _ = _ := congrArg (rk true) (rebuild w)
end E7Spin12Sp1InstantonComplex.QuarticWeyl
