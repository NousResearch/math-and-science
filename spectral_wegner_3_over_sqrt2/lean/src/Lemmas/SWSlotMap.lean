import Lemmas.SWLiftMetric
import Lemmas.SWStripSlots
private def wr (p : ℕ) (hp : 0 < p) (x : ℤ) : Fin p := ⟨(x % p).toNat, by have := Int.emod_lt_of_pos x (show (0:ℤ)<p by exact_mod_cast hp); omega⟩
private theorem wr_id (p : ℕ) (hp : 0 < p) (x : ℤ) : ((wr p hp x).val : ℤ) + (x/p)*p = x := by
  have hn := Int.emod_nonneg x (show (p:ℤ) ≠ 0 by omega)
  simpa [wr, Int.toNat_of_nonneg hn, mul_comm (x/(p:ℤ))] using Int.emod_add_mul_ediv x (p:ℤ)
private theorem wrappedLift {p : ℕ} (hp : 0<p) (x y : ℤ) : (∀ w : ℤ, (swCirc p (wr p hp x).val (wr p hp y).val : ℤ) ≤ |x-y+w*p|) ∧ ∃ w : ℤ, |x-y+w*p| = (swCirc p (wr p hp x).val (wr p hp y).val : ℤ) := by
  have a := wr_id p hp x
  have b := wr_id p hp y
  obtain ⟨lo,⟨u,hu⟩⟩ := swLiftMetric p (wr p hp x) (wr p hp y)
  constructor
  · intro w
    convert lo (w+x/p-y/p) using 2
    linarith only [a,b]
  · refine ⟨u-x/p+y/p, ?_⟩
    convert hu using 2
    linarith only [a,b]
theorem swSlotMap {L p T : ℕ} (hp : T < p) (β : ℝ) (hb : β*L = p) (hβ : 0 ≤ β) : ∃ f : Fin L → ℕ → Fin p,
    (∀ i t s, 0<t → t≤T → 0<s → s≤T → f i t=f i s → t=s) ∧
    ∀ (i j : Fin L) (t s : ℕ), 0<t → 0<s → let D : ℝ := swCirc L i.val j.val; let E : ℝ := swCirc p (f i t).val (f j s).val; E < β*D + ((t:ℝ)+s)/2 ∧ β*D < E + ((t:ℝ)+s)/2 := by
  classical
  choose z hz hinj using fun i : Fin L => swStripSlots (β*i.val)
  have ppos : 0 < p := by omega
  refine ⟨fun i t => wr p ppos (z i t), ?_, ?_⟩
  · intro i t s ht ht' hs hs' he
    apply hinj i t s ht hs
    have a := wr_id p ppos (z i t)
    have b := wr_id p ppos (z i s)
    have e := congrArg (fun q : Fin p => (q.val:ℤ)) he
    change ((wr p ppos (z i t)).val : ℤ) = ((wr p ppos (z i s)).val : ℤ) at e
    have hd : z i t - z i s = ((z i t / p) - (z i s / p)) * p := by linarith only [a,b,e]
    have htt : (t:ℝ) ≤ T := by exact_mod_cast ht'
    have hss : (s:ℝ) ≤ T := by exact_mod_cast hs'
    have hpp : (T:ℝ) < p := by exact_mod_cast hp
    obtain ⟨at₁,at₂⟩ := hz i t ht
    obtain ⟨as₁,as₂⟩ := hz i s hs
    have smallR : -(p:ℝ) < (z i t:ℝ)-z i s ∧ (z i t:ℝ)-z i s < p := ⟨by linarith, by linarith⟩
    have small : -(p:ℤ) < z i t-z i s ∧ z i t-z i s < p := by exact_mod_cast smallR
    by_cases h : z i t / p = z i s / p
    · rw [h,sub_self,zero_mul] at hd; omega
    · rcases lt_or_gt_of_ne h with h|h
      · have hb := mul_le_mul_of_nonneg_right (show z i t/p-z i s/p ≤ -1 by omega) (show (0:ℤ) ≤ p by positivity)
        rw [neg_one_mul] at hb; omega
      · have hb := mul_le_mul_of_nonneg_right (show 1 ≤ z i t/p-z i s/p by omega) (show (0:ℤ) ≤ p by positivity)
        rw [one_mul] at hb; omega
  · intro i j t s ht hs
    dsimp only
    obtain ⟨hi,hi'⟩ := hz i t ht
    obtain ⟨hj,hj'⟩ := hz j s hs
    have err : |((z i t:ℝ)-(z j s:ℝ))-β*((i.val:ℝ)-j.val)| < ((t:ℝ)+s)/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have eqw (w : ℤ) : ((z i t:ℝ)-(z j s:ℝ))+(w:ℝ)*p - β*((i.val:ℝ)-j.val+(w:ℝ)*L) = ((z i t:ℝ)-(z j s:ℝ))-β*((i.val:ℝ)-j.val) := by linear_combination -(w:ℝ)*hb
    obtain ⟨a,⟨w,hw⟩⟩ := swLiftMetric L i j
    obtain ⟨b,⟨v,hv⟩⟩ := wrappedLift ppos (z i t) (z j s)
    constructor
    · have h₁ : (swCirc p (wr p ppos (z i t)).val (wr p ppos (z j s)).val : ℝ) ≤ |(z i t:ℝ)-z j s + (w:ℝ)*p| := by exact_mod_cast b w
      have h₂ : |(i.val:ℝ)-j.val+(w:ℝ)*L| = (swCirc L i.val j.val : ℝ) := by exact_mod_cast hw
      have h₃ := abs_sub_abs_le_abs_sub ((z i t:ℝ)-z j s+(w:ℝ)*p) (β*((i.val:ℝ)-j.val+(w:ℝ)*L))
      rw [eqw, abs_mul, abs_of_nonneg hβ, h₂] at h₃
      linarith
    · have h₁ : |(z i t:ℝ)-z j s+(v:ℝ)*p| = (swCirc p (wr p ppos (z i t)).val (wr p ppos (z j s)).val : ℝ) := by exact_mod_cast hv
      have h₂ : (swCirc L i.val j.val : ℝ) ≤ |(i.val:ℝ)-j.val+(v:ℝ)*L| := by exact_mod_cast a v
      have h₃ := abs_sub_abs_le_abs_sub (β*((i.val:ℝ)-j.val+(v:ℝ)*L)) ((z i t:ℝ)-z j s+(v:ℝ)*p)
      rw [abs_sub_comm (β*_) _, eqw, abs_mul, abs_of_nonneg hβ, h₁] at h₃
      linarith [mul_le_mul_of_nonneg_left h₂ hβ]
