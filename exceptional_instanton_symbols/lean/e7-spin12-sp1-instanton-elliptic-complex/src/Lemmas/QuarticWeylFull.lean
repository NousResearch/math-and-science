import Lemmas.QuarticWeylPerm
namespace E7Spin12Sp1InstantonComplex.QuarticWeyl
private def sg (x : ℤ) : ℤ := if x<0 then -1 else 1
private theorem sg_abs (x : ℤ) : sg x * |x| = x := by by_cases h : x<0; simp [sg,h,abs_of_neg h]; simp [sg,h,abs_of_nonneg (le_of_not_gt h)]
private theorem parity_succ (n : ℕ) : paritySign (n+1) = -paritySign n := by unfold paritySign; split_ifs <;> omega
private theorem signs (l : List ℤ) : paritySign ((l.filter (·<0)).length) = (l.map sg).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : a<0 <;> simp [h,sg,parity_succ,ih]
private def act (q : Fin 6) (w : Weight) : Weight := fun u => if u.val=0 then sg (w q.castSucc) * w u else if u.val=q.val then |w u| else w u
private theorem normalize_one (q : Fin 6) (hq : q.val ≠ 0) (w : Weight) : rk false w = rk false (act q w) := by
  have hq' : q ≠ 0 := fun h => hq (congrArg Fin.val h)
  by_cases h : w q.castSucc < 0
  · have he : act q w = flipA q w := by
      funext u; by_cases h2 : u.val=q.val
      · have hu : u=q.castSucc := Fin.ext h2; subst u; simp [act,flipA,flipNeg,hq,hq',abs_of_neg h]
      · by_cases h1 : u=0
        · subst u; simp [act,sg,h,flipA,flipNeg,hq,hq']
        · have hv : u.val ≠ 0 := fun e => h1 (Fin.ext e); simp [act,sg,h,flipA,flipNeg,hq,hq',h1,h2,hv]
    rw [he]; exact (flip_rank q w).symm
  · have he : act q w = w := by
      funext u; by_cases h2 : u.val=q.val
      · have hu : u=q.castSucc := Fin.ext h2; subst u; simp [act,hq,abs_of_nonneg (le_of_not_gt h)]
      · by_cases h1 : u.val=0 <;> simp [act,sg,h,h1,h2]
    rw [he]
private def sheet (w : Weight) : Weight := fun u => if u.val=6 then |w u| else w u
private theorem normalize_sheet (w : Weight) : rk false w = rk false (sheet w) := by
  by_cases h : w 6 < 0
  · have he : sheet w = flipA 0 w := by
      funext u; by_cases hu : u=6
      · subst u; simp [sheet,flipA,flipNeg,abs_of_neg h]
      · have hv : u.val ≠ 6 := fun hh => hu (Fin.ext hh); simp [sheet,flipA,flipNeg,hv]
    rw [he]; exact (flip_rank 0 w).symm
  · have he : sheet w = w := by
      funext u; by_cases hu : u=6
      · subst u; simp [sheet,abs_of_nonneg (le_of_not_gt h)]
      · have hv : u.val ≠ 6 := fun hh => hu (Fin.ext hh); simp [sheet,hv]
    rw [he]
private def norm (l : List ℤ) : List ℤ := [paritySign ((l.filter (·<0)).length) * (l.map abs).headD 0] ++ (l.map abs).drop 1
private theorem six (a b c d e f z : ℤ) : rk false (fromList [a,b,c,d,e,f] z) = rk false (fromList (norm [a,b,c,d,e,f]) |z|) := by
  let w := fromList [a,b,c,d,e,f] z
  have H := (normalize_one 1 (by decide) w).trans ((normalize_one 2 (by decide) _).trans ((normalize_one 3 (by decide) _).trans ((normalize_one 4 (by decide) _).trans ((normalize_one 5 (by decide) _).trans (normalize_sheet _)))))
  refine H.trans (congrArg (rk false) ?_)
  funext u; fin_cases u <;> simp [sheet,act,w,fromList,norm,signs,mul_assoc,List.getD_eq_getElem?_getD]
  linear_combination -(sg b * sg c * sg d * sg e * sg f) * sg_abs a
private theorem normalize (l : List ℤ) (hl : l.length=6) (z : ℤ) : rk false (fromList l z) = rk false (fromList (norm l) |z|) := by
  rcases l with _|⟨a,l⟩ <;> try simp_all
  rcases l with _|⟨b,l⟩ <;> try simp_all
  rcases l with _|⟨c,l⟩ <;> try simp_all
  rcases l with _|⟨d,l⟩ <;> try simp_all
  rcases l with _|⟨e,l⟩ <;> try simp_all
  rcases l with _|⟨f,l⟩ <;> try simp_all
  subst l; exact six _ _ _ _ _ _ _
theorem full_key_rank (w : Weight) : rk false (repWt false (qKey false w)) = rk false w := by
  let l := letters w
  let r : ℤ → ℤ → Bool := fun a b => decide (a.natAbs ≤ b.natAbs)
  let t := l.mergeSort r
  have hp : t.Perm l := List.mergeSort_perm l r
  have hl : l.length=6 := by simp [l,letters]
  have ht : t.length=6 := hp.length_eq.trans hl
  have hm : t.map Int.natAbs = (l.map Int.natAbs).mergeSort := List.map_mergeSort (by intros; rfl)
  have hab : t.map abs = (l.map Int.natAbs).mergeSort.map Int.ofNat := by
    rw [←hm,List.map_map]; apply List.map_congr_left; intro a _; exact (Int.natCast_natAbs a).symm
  have hsg := (hp.filter (fun x => decide (x<0))).length_eq
  have key : qKey false w = norm t ++ [|w 6|] := by simp only [qKey, Bool.false_eq_true,ite_false,norm,hab,hsg]; rfl
  rw [key]; calc _ = rk false (fromList t (w 6)) := (normalize t ht _).symm
                 _ = rk false (fromList l (w 6)) := list_perm_rank false _ hp [] (by simpa using ht)
                 _ = _ := congrArg (rk false) (rebuild w)
end E7Spin12Sp1InstantonComplex.QuarticWeyl
