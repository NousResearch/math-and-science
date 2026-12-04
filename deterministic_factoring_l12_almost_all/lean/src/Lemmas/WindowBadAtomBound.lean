import Lemmas.WindowAtomMass
import Lemmas.WindowRefLower
import Lemmas.WindowIntervalEnergy
open Real Set
namespace V7
noncomputable section
-- Definitionally the finite Hasse window. Its separate name keeps helper imports acyclic.
def winOrders (p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2*p+2)).filter (fun h => h%4 = 2 ∧ p+1 ≠ h ∧ |(p:ℝ)+1-h| < Real.sqrt p ∧ ∀ r : ℕ, r.Prime → r ∣ h → (r:ℝ) ≤ scale p 2)
lemma winProdMem {p k : ℕ} (hp : 0 < p) (h2 : 2 ≤ scale p 2) (v : Fin k → ℕ) (h : ∀ i, (v i).Prime ∧ Odd (v i) ∧ (v i:ℝ) ≤ scale p 2) (ht : |(p:ℝ)+1-2*(∏ i, v i : ℕ)| < sqrt p) : 2*(∏ i, v i) ∈ insert (p+1) (winOrders p) := by
  classical
  by_cases he : p+1 = 2*(∏ i, v i)
  · simp [←he]
  apply Finset.mem_insert_of_mem
  have nn : (1:ℝ) ≤ p := by exact_mod_cast hp
  have sq : sqrt p ≤ p := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [mul_nonneg (by positivity : 0 ≤ (p:ℝ)) (sub_nonneg.mpr nn)]⟩
  unfold winOrders
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_range.mpr
    have H := (abs_lt.mp ht).1
    exact_mod_cast (show (2:ℝ)*((∏ i, v i : ℕ):ℝ) < 2*p+2 by linarith)
  have ho : Odd (∏ i, v i) := Finset.prod_induction v Odd (fun _ _ => Odd.mul) odd_one (fun i _ => (h i).2.1)
  refine ⟨by obtain ⟨z,hz⟩ := ho; omega,he,by simpa only [Nat.cast_mul,Nat.cast_ofNat] using ht,?_⟩
  intro r hr hrD
  rcases hr.dvd_mul.mp hrD with hr2 | hv
  · exact (show r=2 from (Nat.dvd_prime Nat.prime_two).mp hr2 |>.resolve_left hr.ne_one) ▸ h2
  · obtain ⟨i,_,hi⟩ := (Nat.prime_iff.mp hr).dvd_finsetProd_iff v |>.mp hv
    have eq := ((Nat.dvd_prime (h i).1).mp hi).resolve_left hr.ne_one
    exact eq ▸ (h i).2.2
lemma winCloseLog {p m : ℕ} (hp : 4 ≤ p) (hm : 0 < m) (hb : |log ((2*(m:ℝ))/((p:ℝ)+1))| ≤ 1/(8*sqrt p)) : |(p:ℝ)+1-2*(m:ℝ)| < sqrt p ∧ (p:ℝ)/4 ≤ m := by
  have hp' : (4:ℝ) ≤ p := by exact_mod_cast hp
  have hn : (0:ℝ) < p := by linarith
  have hs : 0 < sqrt p := sqrt_pos.mpr hn
  have hs2 := sq_sqrt hn.le
  have hs1 : 1 ≤ sqrt p := one_le_sqrt.mpr (by linarith)
  let w := log ((2*(m:ℝ))/((p:ℝ)+1))
  have hw : |w| ≤ 1 := hb.trans ((div_le_one₀ (by positivity)).mpr (by linarith))
  have hx := Real.abs_exp_sub_one_le hw
  rw [show exp w = (2*(m:ℝ))/((p:ℝ)+1) from exp_log (by positivity), div_sub_one (by positivity : (p:ℝ)+1≠0),abs_div,abs_of_pos (by positivity : (0:ℝ)<p+1)] at hx
  have H := (div_le_iff₀ (by positivity : (0:ℝ)<p+1)).mp (hx.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
  have he' : (2*(1/(8*sqrt p)))*((p:ℝ)+1) < sqrt p := by field_simp; nlinarith
  have D := H.trans_lt he'
  rw [abs_sub_comm] at D
  have hs' : sqrt p ≤ (p:ℝ)/2 := by nlinarith [sq_nonneg (sqrt p-2),mul_self_le_mul_self (show (0:ℝ)≤2 by norm_num) (show 2 ≤ sqrt p by nlinarith [sqrt_nonneg (p:ℝ)])]
  exact ⟨D,by linarith [(abs_lt.mp D).2]⟩
def winK (d u : ℝ) : ℝ := triangle (u/d)/d
def winAtomAt (P m : ℕ) : ℝ := log (2*(m:ℝ)/(P:ℝ))
theorem windowBadAtomBound {P p k : ℕ} (hP : 0 < P) (hp : 4 ≤ p) {Y B d x : ℝ} (hd : 0 < d) (hB : 0 ≤ B) (hwidth : d+winRad P ≤ 1/(8*sqrt p)) (hx : x∈winI P p) (h2 : 2 ≤ scale p 2) (S : Finset (Fin k → ℕ)) (hs : ∀ v ∈ S, ∀ i, (v i).Prime ∧ Odd (v i) ∧ (v i:ℝ) ≤ scale p 2 ∧ log (v i) ≤ B) : (∑ v ∈ S, (∏ i, weight Y (v i))*winK d (x-winAtomAt P (∏ i, v i))) ≤ (((winOrders p).card:ℝ)+1)*k.factorial*(B^k/((p:ℝ)/4)*(1/d)) := by
  classical
  let g := fun v : Fin k → ℕ => ∏ i, v i
  let K := fun v => winK d (x-winAtomAt P (g v))
  let F := S.filter (fun v => K v ≠ 0)
  let D := (insert (p+1) (winOrders p)).image (fun n => n/2)
  have hp0 : 0 < p := by omega
  have hc : |x-winC P p| ≤ winRad P := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have H := windowAtomMass (Y:=Y) (L:=(p:ℝ)/4) hB (by positivity) hd F D K (by
    intro v hv
    obtain ⟨hv',hn⟩ := Finset.mem_filter.mp hv
    have hm : 0 < g v := Finset.prod_pos fun i _ => (hs v hv' i).1.pos
    have hpos : (0:ℝ) < (g v) := by exact_mod_cast hm
    have ht : |x-winAtomAt P (g v)| ≤ d := by
      by_contra! h
      apply hn
      have h' : 1 ≤ |(x-winAtomAt P (g v))/d| := by rw [abs_div,abs_of_pos hd]; exact (one_le_div hd).mpr h.le
      simp [K,winK,triangle,max_eq_left (show 1-|(x-winAtomAt P (g v))/d| ≤ 0 by linarith)]
    have heq : log (2*(g v:ℝ)/((p:ℝ)+1)) = winAtomAt P (g v)-winC P p := by
      unfold winAtomAt winC
      rw [log_div (by positivity) (by positivity),log_div (by positivity) (by positivity)]; ring
    have hg := winCloseLog hp hm (show |log (2*(g v:ℝ)/((p:ℝ)+1))| ≤ 1/(8*sqrt p) by rw [heq]; linarith [abs_sub_le (winAtomAt P (g v)) x (winC P p),abs_sub_comm x (winAtomAt P (g v))])
    have hmem := winProdMem hp0 h2 v (fun i => ⟨(hs v hv' i).1,(hs v hv' i).2.1,(hs v hv' i).2.2.1⟩) hg.1
    refine ⟨Finset.mem_image.mpr ⟨2*(g v),hmem,by change (2*g v)/2=g v; omega⟩,hg.2,fun i => ⟨(hs v hv' i).1,(hs v hv' i).2.2.2⟩,?_⟩
    apply div_le_div_of_nonneg_right _ hd.le
    exact max_le (by norm_num) (by linarith [abs_nonneg ((x-winAtomAt P (g v))/d)]))
  have heq : (∑ v ∈ F, (∏ i, weight Y (v i))*K v) = ∑ v ∈ S, (∏ i, weight Y (v i))*K v := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v hv hn; have hh : K v=0 := by_contra fun h => hn (Finset.mem_filter.mpr ⟨hv,h⟩)
    simp [hh]
  have hcard : D.card ≤ (winOrders p).card+1 := Finset.card_image_le.trans (Finset.card_insert_le _ _)
  exact heq ▸ H.trans (by gcongr; exact_mod_cast hcard)
end
end V7
