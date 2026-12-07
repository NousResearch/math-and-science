import Lemmas.SWRayleigh
open SpectralWegner3Sqrt2 SimpleGraph
open scoped Classical
namespace SWShapeArm
noncomputable def q : ℝ := 1/Real.sqrt 2
noncomputable def R : ℝ := 3*q
theorem facts : 0<q ∧ q<1 ∧ q*q=1/2 ∧ 0<R := by
  have t := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have p : 0<q := by dsimp [q]; positivity
  refine ⟨p,?_,?_,by dsimp [R]; positivity⟩
  · dsimp [q]; apply (div_lt_one (by positivity)).mpr; nlinarith [Real.sqrt_nonneg 2]
  · dsimp [q]; field_simp; nlinarith
noncomputable def row {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j : Fin n, if G.Adj i j then x j else 0
noncomputable def add {n : ℕ} (x : Fin n → ℝ) (w : Fin n) (b : ℝ) (i : Fin n) : ℝ := x i + if i=w then b else 0
private theorem rowAdd {n} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (w : Fin n) (b : ℝ) (i : Fin n) : row G (add x w b) i = row G x i + (if G.Adj i w then b else 0) := by
  have t (j : Fin n) : (if G.Adj i j then add x w b j else 0) = (if G.Adj i j then x j else 0) + (if j=w then (if G.Adj i w then b else 0) else 0) := by
    by_cases hj : j=w <;> by_cases he : G.Adj i j <;> simp_all [add]
  simp only [row,t,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
private theorem neighbor {n} {G : SimpleGraph (Fin n)} {x : Fin n → ℝ} (hx : ∀ i, 0≤x i) {u v : Fin n} (e : G.Adj u v) : x v ≤ row G x u := by
  simpa only [ite_eq_left e,row] using (Finset.single_le_sum (s:=Finset.univ) (f:=fun i => if G.Adj u i then x i else 0) (fun i _ => by split <;> simp [hx]) (Finset.mem_univ v))
def Ticket {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (u : Fin n) : Prop := (∀ i, 0 ≤ x i) ∧ 0<x u ∧ (∀ i, i≠u → R*x i ≤ row G x i) ∧ 2*q*x u ≤ row G x u
theorem push {n} {G : SimpleGraph (Fin n)} {u w : Fin n} {x : Fin n → ℝ} (ht : Ticket G x u) (e : G.Adj u w) (hz : x w = 0) : Ticket G (add x w (q*x u)) w := by
  obtain ⟨hn,hp,ha,hb⟩ := ht
  obtain ⟨qp,_,qs,_⟩ := facts
  have p : 0<q*x u := mul_pos qp hp
  refine ⟨fun i => by dsimp [add]; split <;> linarith [hn i], by simp [add,hz,p], ?_, ?_⟩
  · intro i hi
    rw [rowAdd]; simp only [add, ite_eq_right hi,add_zero]
    by_cases h : i=u
    · subst i; rw [ite_eq_left e]; dsimp [R]; linarith
    · have h' := ha i h; split <;> linarith
  · rw [rowAdd]; simp only [ite_eq_right (show ¬ G.Adj w w from G.irrefl),add_zero,add,hz,ite_true,zero_add]
    have he := neighbor hn e.symm
    nlinarith only [he,congrArg (fun z : ℝ => z*x u) qs]
theorem fork {n} {G : SimpleGraph (Fin n)} {u v w : Fin n} {x : Fin n → ℝ} (ht : Ticket G x u) (e : G.Adj u v) (f : G.Adj u w) (hvw : v≠w) (hv : x v=0) (hw : x w=0) : ¬ SpectralRadiusLe G (3 / Real.sqrt 2) := by
  obtain ⟨hn,hp,ha,hb⟩ := ht
  obtain ⟨qp,_,qs,Rp⟩ := facts
  let b := x u/R
  have bp : 0<b := div_pos hp Rp
  have eqb : R*b = x u := by dsimp [b]; field_simp
  have better : q*x u < b+b := by
    have H : R*(q*x u) < R*(b+b) := by dsimp [R] at *; nlinarith only [eqb,congrArg (fun z : ℝ => z*x u) qs,hp]
    exact (mul_lt_mul_iff_right₀ Rp).mp H
  let y := add (add x v b) w b
  have yn (i) : 0≤y i := by dsimp [y,add]; split <;> split <;> linarith [hn i]
  have rlo (i) : row G x i ≤ row G y i := by dsimp [y]; rw [rowAdd,rowAdd]; split <;> split <;> linarith
  have yu : y u = x u := by simp [y,add,e.ne,f.ne]
  have strict : R*y u < row G y u := by rw [yu]; dsimp [y]; rw [rowAdd,rowAdd,ite_eq_left e,ite_eq_left f]; dsimp [R]; linarith
  have hr : 3 / Real.sqrt 2 = R := by dsimp [R,q]; ring
  rw [hr]; apply swRayleighStrict G R y yn _ ⟨u,by rw [yu]; exact hp,strict⟩
  intro i
  by_cases hu : i=u
  · subst i; exact strict.le
  by_cases hiv : i=v
  · subst i; have hy : y v=b := by simp [y,add,hvw,hv];
    rw [hy,eqb]; exact (neighbor hn e.symm).trans (rlo v)
  by_cases hiw : i=w
  · subst i; have hy : y w=b := by simp [y,add,Ne.symm hvw,hw];
    rw [hy,eqb]; exact (neighbor hn f.symm).trans (rlo w)
  have hy : y i=x i := by simp [y,add,hiv,hiw]
  rw [hy]; exact (ha i hu).trans (rlo i)
end SWShapeArm

theorem swShapeArmPropagation {n} {G : SimpleGraph (Fin n)} {u : Fin n} {x : Fin n → ℝ} (ht : SWShapeArm.Ticket G x u) : (∀ w, G.Adj u w → x w=0 → SWShapeArm.Ticket G (SWShapeArm.add x w (SWShapeArm.q*x u)) w) ∧ (∀ v w, G.Adj u v → G.Adj u w → v ≠ w → x v=0 → x w=0 → ¬ SpectralWegner3Sqrt2.SpectralRadiusLe G (3/Real.sqrt 2)) := ⟨fun _ => SWShapeArm.push ht,fun _ _ => SWShapeArm.fork ht⟩
