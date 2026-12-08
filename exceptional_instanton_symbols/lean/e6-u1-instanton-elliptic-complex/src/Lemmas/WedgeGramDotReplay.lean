import Lemmas.WedgeGramSignatures
namespace E6InstantonComplex.WGPacked.Q
open Lean Elab Term
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false
def dot (a b : Sig) := (a.zipWith (fun x y => x.1*y.2) b).sum
def coord (k : TFLabel) (i : Fin 54) := (digits[(wgCode k).val]! >>> (8*i.val))%256
elab "wgdots" : term => return Lean.toExpr (samples.map (fun x => samples.map (dot x)))
def dots : Array (Array ℤ) := wgdots
def lookup (a b : Nat) := (dots[a]!)[b]!
def xe (u v : WGLabel) : ℤ := (if u=v then 3456 else 0) - lookup (coord v.2 u.1) (coord u.2 v.1)
private theorem coordBounds : ∀ k i, coord k i < 35 := by intro k; cases k with | inl n => fin_cases n <;> decide +kernel | inr n => fin_cases n <;> decide +kernel
private theorem dotsOK : ∀ a b : Fin 35, lookup a.val b.val = dot samples[a.val]! samples[b.val]! := by decide +kernel
private theorem cDot (u v : WGLabel) : lookup (coord v.2 u.1) (coord u.2 v.1) = dot (sig v.2 u.1) (sig u.2 v.1) := dotsOK ⟨_,coordBounds ..⟩ ⟨_,coordBounds ..⟩
private theorem sw (l : List TFCoeff) (t : List (Fin 54)) (i j : Fin 54) (k : TFLabel) :
 (t.map (fun r => tfWeight r * fast k i r * (tfWeight j * (l.map (fun c => c.2 * fast c.1 j r)).sum))).sum = tfWeight j * (l.map (fun c => c.2 * (t.map (fun r => tfWeight r * fast k i r * fast c.1 j r)).sum)).sum := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,List.sum_map_add,ih]
    congr 1
    rw [←List.sum_map_mul_left,←List.sum_map_mul_left]
    apply congrArg List.sum; apply List.map_congr_left; intro r _; ring
private instance : Std.Associative (fun a b : WGGrade => a ^^^ b) := ⟨Fin.xor_assoc (show 64=2^6 by decide)⟩
private instance : Std.Commutative (fun a b : WGGrade => a ^^^ b) := ⟨Fin.xor_comm⟩
private lemma swG (a b c d : WGGrade) (h : a ^^^ b = c ^^^ d) : a ^^^ d = c ^^^ b := by
  have t (x y z : WGGrade) : (x ^^^ y) ^^^ (y ^^^ z) = x ^^^ z := by calc
    _ = (x ^^^ z) ^^^ (y ^^^ y) := by ac_rfl
    _ = _ := by rw [Fin.xor_self,Fin.xor_zero]
  calc
    _ = (a ^^^ b) ^^^ (b ^^^ d) := (t _ _ _).symm
    _ = (c ^^^ d) ^^^ (d ^^^ b) := by rw [h,Fin.xor_comm b d]
    _ = _ := t _ _ _
private theorem xe_eq (u v : WGLabel) (h : wgGrade u = wgGrade v) : xe u v = fe u v := by
  rw [xe,fe,cDot,sig_ok,sig_ok]; congr 1
  unfold spec dot; rw [←swG _ _ _ _ h,List.zipWith_map,List.zipWith_self]; exact sw ..
private theorem grades : ∀ g, (items g).all (fun u => wgGrade u == g) = true := by decide +kernel
def matrix (g : WGGrade) := let L := items g; L.map (fun u => L.map (xe u))
lemma matrix_eq (g : WGGrade) : matrix g = fr g := by
  apply List.map_congr_left; intro u hu; apply List.map_congr_left; intro v hv; apply xe_eq
  have H := List.all_eq_true.mp (grades g)
  exact (beq_iff_eq.mp (H u hu)).trans (beq_iff_eq.mp (H v hv)).symm
def test (M : List (List ℤ)) := let x := (List.range M.length).map (fun i => (2^100:ℤ)^i); let y := step M 1 0 (step M 6 (5*3456) (step M 27 (29*3456) (step M 3 (5*3456) x))); decide (M.length≤128) && M.all (fun r => r.all (fun a => decide (a.natAbs≤8192))) && y.all (· == 0)
theorem sound (g : WGGrade) (h : test (matrix g) = true) : wgIP (wgBlock g) = 0 := by apply smallSound; rw [matrix_eq] at h; exact h
end E6InstantonComplex.WGPacked.Q
