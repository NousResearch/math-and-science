import Lemmas.SWBase
private theorem floorarcs {N P g i j x y : ℤ} (hN : 0 ≤ N) (hp : 0 < P) (hg : g*P ≤ N) (ij : i < j) (ji : j < i+P) (lx : x*P ≤ i*N) (ux : i*N < (x+1)*P) (ly : y*P ≤ j*N) (uy : j*N < (y+1)*P) : g ≤ y-x ∧ g ≤ N-(y-x) ∧ (2*j+1 ≤ 2*i+P → 2*(y-x) ≤ N-g+1) ∧ (2*i+P+1 ≤ 2*j → 2*(N-(y-x)) ≤ N-g+1) := by
  have p1 := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) hN
  have p2 := mul_le_mul_of_nonneg_right (show j+1 ≤ i+P by omega) hN
  constructor
  · by_contra! h; have h' := mul_le_mul_of_nonneg_right (show y-x+1 ≤ g by omega) hp.le; nlinarith only [p1,lx,uy,h',hg]
  constructor
  · by_contra! h; have h' := mul_le_mul_of_nonneg_right (show N-(y-x)+1 ≤ g by omega) hp.le; nlinarith only [p2,ly,ux,h',hg]
  constructor
  · intro h; by_contra! HH
    have H := mul_le_mul_of_nonneg_right h hN
    have V := mul_le_mul_of_nonneg_right (show N-g+2 ≤ 2*(y-x) by omega) hp.le
    nlinarith only [H,V,ly,ux,hg]
  · intro h; by_contra! HH
    have H := mul_le_mul_of_nonneg_right h hN
    have V := mul_le_mul_of_nonneg_right (show N-g+2 ≤ 2*(N-(y-x)) by omega) hp.le
    nlinarith only [H,V,lx,uy,hg]

theorem swCombSites {N P g : ℕ} (hp : 0 < P) (hg : g*P ≤ N) (hg1 : 0 < g) : ∃ f : Fin P ↪ Fin N, (∀ i, (f i).val = i.val*N/P) ∧ (∀ i j, i ≠ j → g ≤ swCirc N (f i).val (f j).val) ∧ (P%2=1 → ∀ i j, 2 * swCirc N (f i).val (f j).val ≤ N-g+1) := by
  have hn : 0<N := lt_of_lt_of_le (Nat.mul_pos hg1 hp) hg
  let f (i : Fin P) : Fin N := ⟨i.val*N/P, (Nat.div_lt_iff_lt_mul hp).2 (by simpa [mul_comm] using Nat.mul_lt_mul_of_pos_right i.isLt hn)⟩
  have lx (i : Fin P) : ((f i).val:ℤ)*P ≤ (i.val:ℤ)*N := by exact_mod_cast Nat.div_mul_le_self (i.val*N) P
  have ux (i : Fin P) : (i.val:ℤ)*N < ((f i).val+1:ℤ)*P := by exact_mod_cast (show i.val*N < ((f i).val+1)*P by simpa [f,mul_comm P] using Nat.lt_mul_div_succ (i.val*N) hp)
  have H (i j : Fin P) (hne : i.val < j.val) : g ≤ swCirc N (f i).val (f j).val ∧ (P%2=1 → 2*swCirc N (f i).val (f j).val ≤ N-g+1) := by
    have hji := j.isLt
    obtain ⟨lo,lo',up,up'⟩ := floorarcs (N:=(N:ℤ)) (P:=(P:ℤ)) (g:=(g:ℤ)) (i:=(i.val:ℤ)) (j:=(j.val:ℤ)) (by positivity) (by exact_mod_cast hp) (by exact_mod_cast hg) (by omega) (by omega) (lx i) (ux i) (lx j) (ux j)
    unfold swCirc
    constructor
    · omega
    · intro hodd
      by_cases hh : 2*(j.val:ℤ)+1 ≤ 2*(i.val:ℤ)+P
      · have := up hh; omega
      · have := up' (by omega); omega
  have H' (i j : Fin P) (hne : i ≠ j) : g ≤ swCirc N (f i).val (f j).val ∧ (P%2=1 → 2*swCirc N (f i).val (f j).val ≤ N-g+1) := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => hne (Fin.ext e)) with h|h
    · exact H i j h
    · simpa only [swCirc,add_comm ((f j).val-(f i).val)] using H j i h
  have inj : Function.Injective f := by
    intro i j e; by_contra ne; have H := (H' i j ne).1; rw [e] at H; simp [swCirc] at H; omega
  refine ⟨⟨f,inj⟩,fun _ => rfl,fun i j he => (H' i j he).1,?_⟩
  intro ho i j
  by_cases e : i=j
  · subst j; simp [swCirc]
  · exact (H' i j e).2 ho
