import Lemmas.PackedDigitsOps
namespace E7Su8InstantonComplex.LowRankCert.Packed
abbrev D := ℤ × ℤ
abbrev T := Std.TreeMap ℕ D
def bits := 48
def B : ℕ := 2^bits
structure Op where
  k : ℕ
  a : ℤ
  b : ℤ
  deriving Inhabited, Lean.ToExpr, Repr
structure Plan where
  ops : List Op
  pivot : Option ℕ
  deriving Inhabited, Lean.ToExpr, Repr
def combine (o : Op) (d p : D) : D := (o.a*d.1 + o.b*p.1,|o.a| * d.2 + |o.b| * p.2)
def redp (t : T) : List Op → D → Option D
| [],d => some d
| o::os,d => if o.a=0 then none else (t[o.k]?).bind (fun p => redp t os (combine o d p))
def insertP (t : T) (k : Option ℕ) (d : D) : Option T := if d.2 < B then match k with
| none => if d.1=0 then some t else none
| some j => if t[j]?.isNone ∧ d.1 % ((B:ℤ)^j) = 0 ∧ d.1 % ((B:ℤ)^(j+1)) ≠ 0 then some (t.insert j d) else none
else none
def run (t : T) : List (D × Plan) → Option T
| [] => some t
| (d,c)::xs => (redp t c.ops d).bind fun e => (insertP t c.pivot e).bind fun u => run u xs
def tag (r : Row) : D := (enc B r,wt r)
def Reps (t : T) (v : ℕ → Row) := ∀ k d, t[k]? = some d → tag (v k) = d ∧ wt (v k) < B ∧ (B:ℤ)^k ∣ enc B (v k) ∧ ¬(B:ℤ)^(k+1) ∣ enc B (v k)
def FitsP (S : Submodule ℂ (ℕ → ℂ)) (t : T) (v : ℕ → Row) := ∀ k d, t[k]? = some d → vec (v k) ∈ S
lemma redp_spec {t : T} (v : ℕ → Row) (hv : Reps t v) (os : List Op) (r : Row) {d : D} (h : redp t os (tag r) = some d) : ∃ s, tag s = d ∧ ∀ S, FitsP S t v → (vec s ∈ S ↔ vec r ∈ S) := by
  induction os generalizing r with
  | nil => exact ⟨r,Option.some.inj h,fun _ _ => Iff.rfl⟩
  | cons o os ih =>
    rw [redp] at h
    by_cases ha : o.a = 0
    · simp [ha] at h
    · simp only [ha,ite_false] at h
      cases ht : t[o.k]? with
      | none => simp [ht] at h
      | some p =>
        simp only [ht,Option.bind_some] at h
        have he := (hv o.k p ht).1
        have hl : tag (lin o.a r o.b (v o.k)) = combine o (tag r) p := by
          rw [← he]; simp [tag,combine,enc_lin,wt_lin]
        obtain ⟨s,hs,hh⟩ := ih (lin o.a r o.b (v o.k)) (by rw [hl]; exact h)
        refine ⟨s,hs,?_⟩; intro S hf; rw [hh S hf,vec_lin,S.add_mem_iff_left (S.smul_mem _ (hf o.k p ht)),S.smul_mem_iff (by exact_mod_cast ha : (o.a:ℂ) ≠ 0)]
end E7Su8InstantonComplex.LowRankCert.Packed
