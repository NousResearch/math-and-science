import Lemmas.Model
namespace E8E7Sp1InstantonComplex.Literal
set_option maxHeartbeats 1500000
def ix (t d : Bool) (p : Fin 28) : Fin 112 := ⟨(if t then 56 else 0) + (if d then 28 else 0) + p.val, by split <;> split <;> omega⟩
def ix56 (d : Bool) (p : Fin 28) : Fin 56 := ⟨(if d then 28 else 0) + p.val, by split <;> omega⟩
theorem mod_ix : ∀ t d p, (ix t d p).val % 56 = (ix56 d p).val := by decide +kernel
theorem div_ix : ∀ t d p, (ix t d p).val / 56 = (if t then 1 else 0) := by decide +kernel
theorem copy_ix : ∀ d p, (⟨(ix56 d p).val, by omega⟩ : Fin 112) = ix false d p := by decide +kernel
theorem part_ix : ∀ d p, partner112 (ix56 d p) = (ix true (!d) p, if d then -1 else 1) := by decide +kernel
theorem small_ix : ∀ t d p, ((ix t d p).val < 56) ↔ t = false := by decide +kernel
theorem small_ix56 : ∀ d p, ((ix56 d p).val < 28) ↔ d = false := by decide +kernel
theorem mod_ix56 : ∀ d p, (ix56 d p).val % 28 = p.val := by decide +kernel
theorem eq_ix56 : ∀ d e p q, ((ix56 d p).val = (ix56 e q).val) ↔ d=e ∧ p=q := by decide +kernel
def sc (k : ℤ) (z : ℤ × ℤ) : ℤ × ℤ := (k*z.1,-k*z.2)
theorem e7_reality (g : Fin 133) (d e : Bool) (p q : Fin 28) : e7Entry56 g (ix56 (!d) p) (ix56 (!e) q) = sc (if d=e then 1 else -1) (e7Entry56 g (ix56 d p) (ix56 e q)) := by
  cases d <;> cases e <;> simp [e7Entry56, small_ix56, mod_ix56, eq_ix56, sc] <;> split_ifs <;> simp_all <;> try ring
theorem matrix_reality (g : Fin 136) (t d u e : Bool) (p q : Fin 28) : e7sp1Complex g (ix (!t) (!d) p) (ix (!u) (!e) q) = sc (if (t==d)=(u==e) then 1 else -1) (e7sp1Complex g (ix t d p) (ix u e q)) := by
  by_cases hg : g.val < 133
  · have h := e7_reality ⟨g.val,hg⟩ d e p q
    simp only [e7sp1Complex, dite_eq_left hg, mod_ix, div_ix]
    cases t <;> cases u <;> cases d <;> cases e <;> simp_all [sc]
  · cases t <;> cases u <;> cases d <;> cases e <;> simp [e7sp1Complex, hg, mod_ix, div_ix, bne_iff_ne, eq_ix56, sc] <;> split_ifs <;> simp_all
end E8E7Sp1InstantonComplex.Literal
