import Lemmas.D764Bands
open Lean Elab Term Meta
namespace E8So16InstantonComplex.D764
open Sparse QuarticSparse RelLoss BigDel
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
def dual (a : ℤ) : List Eqn → D
| [] => ∅
| (i,b,y)::s => let d := add (-a) y (dual (B*a) s); d.insert i.val (a*b + look d i)
def digit (e : Eqn) (k : Fin Size) : ℤ := (if k=e.1 then e.2.1 else 0) - val e.2.2 k
lemma dual_ok (a s k) : look (dual a s) k = a*kr B (s.map (fun e => digit e k)) := by
  induction s generalizing a with
  | nil => simp [dual,look,kr]
  | cons e s ih =>
    obtain ⟨i,b,y⟩ := e
    change ( _ : D).getD k.val 0 = _
    simp only [dual,Std.TreeMap.getD_insert,compare_eq_iff_eq,← Fin.ext_iff,List.map_cons,kr]
    change (if i=k then a*b + look (add (-a) y (dual (B*a) s)) i else look (add (-a) y (dual (B*a) s)) k) = a * (((if k=i then b else 0) - val y k) + B*_)
    by_cases h : i=k
    · subst i; simp only [ite_true,look_add,ih]; ring
    · simp [h,Ne.symm h,look_add,ih]; ring
lemma dot_add (f g : Fin Size → ℤ) (a : ℤ) (s : X) : dot (fun i => f i + a*g i) s = dot f s + a*dot g s := by induction s with | nil => simp [dot] | cons p s ih => cases p; simp only [dot,ih]; ring
lemma dot_zero (s : X) : dot (fun _ => 0) s = 0 := by induction s with | nil => rfl | cons p s ih => cases p; simp [dot,ih]
lemma dig_dot (x : X) (e : Eqn) : dot (digit e) x = err (val x) e := by
  induction x with
  | nil => simp [err,val,dot,dot_zero]
  | cons p x ih =>
    obtain ⟨j,b⟩ := p; rw [dot,ih]
    let u : Fin Size → ℤ := fun i => if i=j then 1 else 0
    have he : val ((j,b)::x) = fun k => val x k + b*u k := by funext k; by_cases h : k=j <;> simp [val,u,h,add_comm]
    have sing (y : X) : dot u y = val y j := by
      induction y with
      | nil => rfl
      | cons q y iy => obtain ⟨i,c⟩ := q; rw [dot,val,iy]; by_cases h : i=j
                       · subst i; simp [u]
                       · simp [u,h,Ne.symm h]
    rw [he,err_lin]; simp only [err,digit,sing]; by_cases h : j=e.1
    · simp [u,h]; ring
    · simp [u,h,Ne.symm h]; ring
lemma col_eq (s : List Eqn) (x : X) : dot (fun k => kr B (s.map (fun e => digit e k))) x = kr B (s.map fun e => err (val x) e) := by
  induction s with
  | nil => simp [kr,dot_zero]
  | cons e s ih => change dot (fun k => digit e k + B*_) x = _; rw [dot_add,ih,dig_dot]; rfl
elab "d764Tags" : term => return toExpr ((dual 1 E).toList)
def tags : List (ℕ × ℤ) := d764Tags
def T : D := Std.TreeMap.ofList tags
private theorem tag_ok : T.toList = (dual 1 E).toList := by decide +kernel
lemma LT (i : Fin Size) : look T i = kr B (E.map (fun e => digit e i)) := by
  have he (v : ℤ) : T[i.val]? = some v ↔ (dual 1 E)[i.val]? = some v := by rw [← Std.TreeMap.mem_toList_iff_getElem?_eq_some,tag_ok,Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  have el : T[i.val]? = (dual 1 E)[i.val]? := by cases h : T[i.val]? with
                                                 | some v => exact ((he v).mp h).symm
                                                 | none => cases hf : (dual 1 E)[i.val]? with
                                                           | none => rfl
                                                           | some v => have := (he v).mpr hf; rw [h] at this; contradiction
  simpa only [one_mul] using (show look T i = look (dual 1 E) i from by simp [look,Std.TreeMap.getD_eq_getD_getElem?,el]).trans (dual_ok 1 E i)
def checkCol (x : X) : Bool := decide (lnorm x ≤ 128) && x.all (fun z => keep z.1 || free.contains z.1 || (E.map Prod.fst).contains z.1) && (dot (look T) x == 0)
lemma valid_col (x : X) (h : checkCol x) : valid free E x := by
  have hb : ∀ e ∈ E, |e.2.1| + lnorm e.2.2 ≤ 256 := by decide +kernel
  obtain ⟨⟨hx,hc⟩,hd⟩ := show (_ ∧ _) ∧ _ from by simpa only [checkCol,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using h
  rw [funext LT,col_eq] at hd
  apply Bool.and_eq_true_iff.mpr; refine ⟨hc,List.all_eq_true.mpr ?_⟩; intro e he
  have bd : ∀ y ∈ E.map (fun e => err (val x) e), -B < y ∧ y < B := by
    intro y hy; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    have nonneg : 0 ≤ lnorm x := (abs_nonneg _).trans (val_bd x 0)
    have b := (err_bd x p).trans ((mul_le_mul_of_nonneg_right (hb p hp) nonneg).trans (mul_le_mul_of_nonneg_left hx (by decide)))
    exact abs_lt.mp (lt_of_le_of_lt b (by decide))
  have hz := kr_zero (B:=B) (by decide) _ bd hd (err (val x) e) (List.mem_map_of_mem he)
  apply beq_iff_eq.mpr; exact sub_eq_zero.mp (by simpa only [err,dot_val] using hz)
end E8So16InstantonComplex.D764
