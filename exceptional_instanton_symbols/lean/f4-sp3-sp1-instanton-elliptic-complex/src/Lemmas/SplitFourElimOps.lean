import Lemmas.SplitFourSparseWedge
namespace F4Sp3Sp1InstantonComplex.FourElim
open ZRows
abbrev Mem {A J : Type*} (w : J → A → ℤ) (x : A → ℤ) := ∃ (d : ℤ) (l : List (J × ℤ)), d ≠ 0 ∧ ∀ a, d * x a = (l.map (fun p => p.2 * w p.1 a)).sum
theorem generator {A I : Type*} (v : I → A → ℤ) (i : I) : Mem v (v i) := ⟨1,[(i,1)],one_ne_zero,by simp⟩
theorem mzero {A I : Type*} (v : I → A → ℤ) : Mem v (fun _ => 0) := ⟨1,[],one_ne_zero,by simp⟩
private theorem sum_scale {A I : Type*} (v : I → A → ℤ) (l : List (I × ℤ)) (d : ℤ) (a : A) : ((scale d l).map (fun p => p.2 * v p.1 a)).sum = d * (l.map (fun p => p.2 * v p.1 a)).sum := by
  simp [scale,List.map_map,Function.comp_def,mul_assoc,List.sum_map_mul_left]
theorem mlin {A I : Type*} {v : I → A → ℤ} {x y : A → ℤ} (hx : Mem v x) (hy : Mem v y) (a b : ℤ) : Mem v (fun t => a*x t+b*y t) := by
  obtain ⟨d,l,hd,hl⟩ := hx; obtain ⟨e,m,he,hm⟩ := hy
  refine ⟨d*e,scale (e*a) l ++ scale (d*b) m,mul_ne_zero hd he,fun t => ?_⟩
  simp only [List.map_append,List.sum_append,sum_scale,←hl,←hm]; ring
theorem mdiv {A I : Type*} {v : I → A → ℤ} {x : A → ℤ} {d : ℤ} (hd : d ≠ 0) (h : Mem v (fun t => d*x t)) : Mem v x := by
  obtain ⟨b,l,hb,hl⟩ := h; exact ⟨b*d,l,mul_ne_zero hb hd,fun t => by simpa only [mul_assoc] using hl t⟩
private theorem msum {A I J : Type*} {v : I → A → ℤ} {w : J → A → ℤ} (h : Combinations v w) (l : List (I × ℤ)) : Mem w (fun t => (l.map (fun p => p.2 * v p.1 t)).sum) := by
  induction l with
  | nil => exact mzero _
  | cons p l ih => simpa only [List.map_cons,List.sum_cons,one_mul] using mlin (h p.1) ih p.2 1
theorem trans {A I J : Type*} {v : I → A → ℤ} {w : J → A → ℤ} {x} (hx : Mem v x) (h : Combinations v w) : Mem w x := by
  obtain ⟨d,l,hd,hl⟩ := hx; apply mdiv hd; rw [funext hl]; exact msum h l
theorem at_zero {A I : Type*} {v : I → A → ℤ} {x} (hx : Mem v x) (a : A) (ha : ∀ i, v i a = 0) : x a = 0 := by
  obtain ⟨d,l,hd,hl⟩ := hx; exact (mul_eq_zero.mp (by simpa [ha] using hl a)).resolve_left hd
/-- Extend an echelon certificate by an arbitrary pivot, using its fraction-free residual rows. -/
theorem pivot_step {I J A : Type*} {v : I → A → ℤ} {u : A → ℤ} {p : A} (hu : Mem v u) (hp : u p ≠ 0) {j : J → I} (cover : ∀ i, v i = u ∨ (∃ b, j b = i)) {d : J → ℤ} (hd : ∀ b, d b ≠ 0) {r : J → A → ℤ} (hr : ∀ b t, d b * r b t = u p * v (j b) t - v (j b) p * u t) {n : ℕ} (H : Certificate r n) : Certificate v (n+1) := by
  obtain ⟨w,q,hq,ht,hrw,hwr⟩ := H
  let w' : Fin (n+1) → A → ℤ := Fin.cons u w
  let q' : Fin (n+1) → A := Fin.cons p q
  have hw (i : Fin n) : Mem w' (w i) := by simpa [w'] using generator w' i.succ
  have hu' : Mem w' u := by simpa [w'] using generator w' 0
  have hrv : Combinations r v := by
    intro b; apply mdiv (hd b)
    convert mlin (generator v (j b)) hu (u p) (-(v (j b) p)) using 1
    funext t; rw [hr]; ring
  refine ⟨w',q',?_,?_,?_,?_⟩
  · intro i; refine Fin.cases ?_ (fun k => ?_) i
    · simpa [w',q'] using hp
    · simpa [w',q'] using hq k
  · intro i; refine Fin.cases ?_ (fun k => ?_) i
    · intro l; refine Fin.cases ?_ (fun s => ?_) l
      · simp
      · intro _; simp only [w',q',Fin.cons_succ,Fin.cons_zero]; apply at_zero (hwr s); intro b
        have e := hr b p; rw [mul_comm (u p),sub_self] at e; exact (mul_eq_zero.mp e).resolve_left (hd b)
    · intro l; refine Fin.cases ?_ (fun s => ?_) l
      · simp
      · intro h; simpa [w',q'] using ht k s (Fin.succ_lt_succ_iff.mp h)
  · intro i; rcases cover i with h|⟨b,rfl⟩
    · rw [h]; exact hu'
    · have h₁ := trans (hrw b) hw
      apply mdiv hp
      convert mlin h₁ hu' (d b) (v (j b) p) using 1
      funext t; rw [hr]; ring
  · intro i; refine Fin.cases ?_ (fun k => ?_) i
    · exact hu
    · exact trans (hwr k) hrv
end F4Sp3Sp1InstantonComplex.FourElim
