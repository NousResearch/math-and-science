import Lemmas.RotationRawModel
namespace F4InstantonComplex.RotCert
def wt (r : Row) (k : ℤ) := r.map fun (n,v) => (n,k*v)
def bindR (r : Row) (f : ℕ → Row) := r.flatMap fun (n,k) => wt (f n) k
def biR (r t : Row) := bindR r fun n => bindR t (prod n)
def rot (u : ℕ) (z : ℤ) (n : ℕ) : Row :=
  let p := cyc (sl u); let r := cyc p; let a := 1-z*z; let b := 2*z; let d := 1+z*z
  if n=p then [(p,a*a),(r,b*b),(u,-(a*b))] else if n=r then [(r,a*a),(p,b*b),(u,a*b)] else if n=u then [(u,a*a-b*b),(p,2*a*b),(r,-(2*a*b))] else if 3 ≤ n ∧ sl n ≠ sl u then (n,d*a)::wt (prod u n) ((if sl n=p then 1 else -1)*d*b) else [(n,d*d)]
def ins (p : ℕ × ℤ) : Row → Row
| [] => [p]
| x::xs => if x.1=p.1 then (p.1,x.2+p.2)::xs else x::ins p xs
def norm (r : Row) := r.foldr ins []
def fast (r : Row) := (norm r).all fun p => p.2 == 0
def test (u z n m : ℕ) := let R := rot u z; fast (wt (bindR (prod n m) R) ((1+(z:ℤ)*z)^2) ++ wt (biR (R n) (R m)) (-1))
private theorem ev_ins (p : ℕ × ℤ) (r : Row) : ev (ins p r) = (p.2:ℝ) • ac (raw p.1) + ev r := by
  obtain ⟨n,k⟩ := p; induction r with
  | nil => simp [ins,ev]
  | cons p r ih =>
    obtain ⟨m,l⟩ := p
    by_cases h : m=n
    · subst m; simp [ins,ev,add_smul]; abel
    · simp [ins,ev,h,ih]; abel
private theorem ev_norm (r : Row) : ev (norm r) = ev r := by
  induction r with
  | nil => rfl
  | cons p r ih => rcases p with ⟨n,k⟩; change ev (ins (n,k) (norm r)) = _; rw [ev_ins,ih]; rfl
private theorem zerows (t : Row) (h : t.all (fun p => p.2 == 0) = true) : ev t = 0 := by
  induction t with
  | nil => rfl
  | cons p t ih => rcases p with ⟨n,k⟩; simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h; simp [ev,h.1,ih h.2]
theorem fast_sound (r : Row) (h : fast r = true) : ev r = 0 := by rw [← ev_norm]; exact zerows _ h
end F4InstantonComplex.RotCert
