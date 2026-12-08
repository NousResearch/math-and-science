import Lemmas.D764Equations
import Lemmas.BigDelRadix
namespace E8So16InstantonComplex.D764
open Sparse QuarticSparse RelLoss BigDel
abbrev X := Row Size
abbrev D := Std.TreeMap ℕ ℤ
abbrev B : ℤ := 65536
def look (d : D) (i : Fin Size) : ℤ := d.getD i.val 0
def add (a : ℤ) : X → D → D
| [],d => d
| (i,v)::xs,d => let t := add a xs d; t.insert i.val (a*v + look t i)
def packD (a : ℤ) : List X → D
| [] => ∅
| x::l => add a x (packD (B*a) l)
def word (l : List X) (i : Fin Size) := kr B (l.map fun x => val x i)
lemma look_add (a x d i) : look (add a x d) i = a * val x i + look d i := by
  induction x with
  | nil => simp [add,val]
  | cons p xs ih =>
    obtain ⟨j,v⟩ := p; simp only [add,look,Std.TreeMap.getD_insert,compare_eq_iff_eq,← Fin.ext_iff,val]; unfold look at ih
    by_cases hj : i=j
    · subst j; simp only [ite_true,ih]; ring
    · simp [hj,Ne.symm hj,ih]
lemma look_pack (a l i) : look (packD a l) i = a * word l i := by
  induction l generalizing a with
  | nil => simp [packD,look,word,kr]
  | cons x l ih => rw [packD,look_add,ih]; simp only [word,List.map_cons,kr]; ring

def dot (f : Fin Size → ℤ) : List RelLoss.Term → ℤ
| [] => 0
| (i,b)::l => b*f i + dot f l
def err (f : Fin Size → ℤ) (e : Eqn) := e.2.1*f e.1 - dot f e.2.2
lemma err_lin (f g : Fin Size → ℤ) (a : ℤ) (e : Eqn) : err (fun i => f i + a*g i) e = err f e + a*err g e := by
  have dd (s : X) : dot (fun i => f i + a*g i) s = dot f s + a*dot g s := by induction s with | nil => simp [dot] | cons p s ih => cases p; simp only [dot,ih]; ring
  simp only [err,dd]; ring
lemma err_word (l : List X) (e : Eqn) : err (word l) e = kr B (l.map (fun x => err (val x) e)) := by
  induction l with
  | nil => have dd (s : X) : dot (word []) s = 0 := by induction s with | nil => rfl | cons p s ih => cases p; simp [dot,word,kr,ih]
           simp [err,dd,word,kr]
  | cons x l ih => change err (fun i => val x i + B*word l i) e = err (val x) e + B*_; rw [err_lin,ih]
def lnorm : X → ℤ | [] => 0 | (_,b)::s => |b| + lnorm s
lemma val_bd (x : X) (i : Fin Size) : |val x i| ≤ lnorm x := by
  induction x with
  | nil => simp [val,lnorm]
  | cons p s ih => obtain ⟨j,b⟩ := p; rw [val,lnorm]; apply (abs_add_le ..).trans; split
                   · exact add_le_add le_rfl ih
                   · simp only [abs_zero,zero_add]; linarith [abs_nonneg b]
lemma dot_bd (f : Fin Size → ℤ) (k : ℤ) (hf : ∀ i, |f i| ≤ k) (s : X) : |dot f s| ≤ lnorm s * k := by
  induction s with
  | nil => simp [dot,lnorm]
  | cons p s ih => obtain ⟨j,b⟩ := p; rw [dot,lnorm,add_mul]; exact (abs_add_le ..).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _)) ih)
lemma err_bd (x : X) (e : Eqn) : |err (val x) e| ≤ (|e.2.1| + lnorm e.2.2)*lnorm x := by
  rw [err,add_mul]; exact (abs_sub ..).trans (add_le_add (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (val_bd ..) (abs_nonneg _)) (dot_bd _ _ (val_bd x) _))
def free : List RelLoss.Id := [198205440]
def checkGroup (xs : List X) : Bool := let d := packD 1 xs; xs.all (fun x => decide (lnorm x ≤ 128) && x.all (fun z => keep z.1 || free.contains z.1 || (E.map Prod.fst).contains z.1)) && E.all (fun e => err (look d) e == 0)
lemma dot_val (x : X) (s : X) : dot (val x) s = combine x s := by induction s with | nil => rfl | cons p s ih => cases p; simp only [dot,combine,ih]
lemma sound (xs : List X) (hg : checkGroup xs) : ∀ x ∈ xs, valid free E x = true := by
  have hb : ∀ e ∈ E, |e.2.1| + lnorm e.2.2 ≤ 256 := by decide +kernel
  intro x hx
  obtain ⟨hp,he⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨_,hc⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hp x hx)
  apply Bool.and_eq_true_iff.mpr; refine ⟨hc,List.all_eq_true.mpr ?_⟩
  intro e hm
  have h0 := beq_iff_eq.mp (List.all_eq_true.mp he e hm)
  have el : look (packD 1 xs) = word xs := by funext i; simp [look_pack]
  change err (look (packD 1 xs)) e = 0 at h0; rw [el,err_word] at h0
  have bd : ∀ y ∈ xs.map (fun t => err (val t) e), -B < y ∧ y < B := by
    intro y hy; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    have ht' := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hp t ht)).1
    have nonneg : 0 ≤ lnorm t := (abs_nonneg _).trans (val_bd t 0)
    have b := (err_bd t e).trans ((mul_le_mul_of_nonneg_right (hb e hm) nonneg).trans (mul_le_mul_of_nonneg_left ht' (by decide)))
    exact abs_lt.mp (lt_of_le_of_lt b (by decide))
  have hz := kr_zero (B:=B) (by decide) _ bd h0 (err (val x) e) (List.mem_map_of_mem hx)
  apply beq_iff_eq.mpr; exact sub_eq_zero.mp (by simpa only [err,dot_val] using hz)
end E8So16InstantonComplex.D764
