import Lemmas.FrameNibbleTable
namespace F4InstantonComplex.FrameCert
def iz (p q : IJ) : ℤ := if ijGrade p=ijGrade q then izi p q else 0
theorem iz_spec (p q : IJ) (hp : p.1<p.2) (hq : q.1<q.2) : coeff p q = (iz p q : ℚ) := by
  let r := pairCodeEquiv.symm ⟨p,hp⟩; let s := pairCodeEquiv.symm ⟨q,hq⟩
  have rp : code r = p := rfl; have sq : code s = q := rfl
  by_cases e : ijGrade p=ijGrade q
  · let h : Fin 32 := ⟨ijGrade p, by apply Nat.xor_lt_two_pow (n:=5) <;> unfold deg <;> split <;> omega⟩
    have hp' : p ∈ gb h.val := (gb_mem ..).mpr ⟨hp,rfl⟩
    have hq' : q ∈ gb h.val := (gb_mem ..).mpr ⟨hq,e.symm⟩
    rw [iz,if_pos e]; exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (lookup_all h) p hp') q hq')
  · have ne : grade r ≠ grade s := by rwa [← code_grade,← code_grade,rp,sq]
    rw [iz,if_neg e,← rp,← sq,code_coeff,rat_cross _ _ ne]; simp

def iz3 (p q : IJK) : ℤ :=
  let (i,j,k) := p; let (a,b,c) := q
  (if i=a then iz (j,k) (b,c) else 0) -(if j=a then iz (i,k) (b,c) else 0) +(if k=a then iz (i,j) (b,c) else 0)
  -(if i=b then iz (j,k) (a,c) else 0) +(if j=b then iz (i,k) (a,c) else 0) -(if k=b then iz (i,j) (a,c) else 0)
  +(if i=c then iz (j,k) (a,b) else 0) -(if j=c then iz (i,k) (a,b) else 0) +(if k=c then iz (i,j) (a,b) else 0)
private theorem iz3_raw (p q : IJK) (hp : tripleOK p) (hq : tripleOK q) : co3 p q = (iz3 p q : ℚ) := by
  rcases p with ⟨i,j,k⟩; rcases q with ⟨a,b,c⟩; rcases hp with ⟨ij,jk⟩; rcases hq with ⟨ab,bc⟩
  have t (P : Prop) [Decidable P] (u v : IJ) (x : u.1<u.2) (y : v.1<v.2) : (if P then coeff u v else 0) = ((if P then iz u v else 0 : ℤ) : ℚ) := by by_cases e : P <;> simp [e,iz_spec u v x y]
  simp only [iz3,co3,Int.cast_add,Int.cast_sub]
  rw [t _ _ _ jk bc,t _ _ _ (ij.trans jk) bc,t _ _ _ ij bc,t _ _ _ jk (ab.trans bc),t _ _ _ (ij.trans jk) (ab.trans bc),t _ _ _ ij (ab.trans bc),t _ _ _ jk ab,t _ _ _ (ij.trans jk) ab,t _ _ _ ij ab]
def zblock (h : ℕ) : ℤ := let l := g3 h; (l.map fun p => 32 * iz3 p p - (l.map fun q => iz3 p q * iz3 q p).sum).sum
private theorem castsum {α} (l : List α) (f : α → ℤ) : (((l.map f).sum : ℤ) : ℚ) = (l.map fun a => (f a : ℚ)).sum := (List.sum_map_hom l f (Int.castRingHom ℚ)).symm
private theorem good {h p} (e : p ∈ g3 h) : tripleOK p := by
  rcases p with ⟨a,b,c⟩; simp [g3,tripleList,List.mem_flatMap,List.mem_finRange,pair_mem,tripleOK] at e ⊢; tauto
theorem zblock_eq (h : ℕ) : blockTrace3 h = (zblock h : ℚ) := by
  simp only [blockTrace3,zblock,castsum,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  apply congrArg List.sum; apply List.map_congr_left; intro p hp; rw [iz3_raw p p (good hp) (good hp)]; congr 1; apply congrArg List.sum; apply List.map_congr_left; intro q hq; rw [iz3_raw p q (good hp) (good hq),iz3_raw q p (good hq) (good hp)]
end F4InstantonComplex.FrameCert
