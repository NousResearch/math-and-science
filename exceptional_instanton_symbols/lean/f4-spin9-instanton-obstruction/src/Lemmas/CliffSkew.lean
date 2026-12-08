import Lemmas.SpinModel

namespace F4Spin9InstantonObstruction
namespace CliffEntry

/-- Column of the unique nonzero entry in a generator row. -/
def dest (a : Fin 9) (r : Fin 16) : Fin 16 :=
  ⟨(r.val ^^^ (if a.val < 8 then 8 + a.val else 0)) % 16, Nat.mod_lt _ (by decide)⟩

def weight (a : Fin 9) (r : Fin 16) : ℤ := gamma9 a r (dest a r)

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem support : ∀ (a : Fin 9) (r c : Fin 16), c ≠ dest a r → gamma9 a r c = 0 := by decide +kernel
private theorem commute : ∀ (a b : Fin 9) (r : Fin 16), dest b (dest a r) = dest a (dest b r) := by decide +kernel
private theorem invol : ∀ (a : Fin 9) (r : Fin 16), dest a (dest a r) = r := by decide +kernel
private theorem signs : ∀ (a b : Fin 9) (r : Fin 16), weight a r * weight b (dest a r) + weight b r * weight a (dest b r) = if a = b then 2 else 0 := by decide +kernel

theorem productEntry (a b : Fin 9) (r c : Fin 16) :
    ∑ k : Fin 16, gamma9 a r k * gamma9 b k c =
      if c = dest b (dest a r) then weight a r * weight b (dest a r) else 0 := by
  rw [Finset.sum_eq_single (dest a r)]
  · by_cases h : c = dest b (dest a r)
    · subst c; simp [weight]
    · simp [h, support b _ _ h]
  · intro k _ hk; rw [support a r k hk, zero_mul]
  · simp

theorem cliff (a b : Fin 9) (r c : Fin 16) :
    ∑ k : Fin 16, (gamma9 a r k * gamma9 b k c + gamma9 b r k * gamma9 a k c) = if a = b ∧ r = c then 2 else 0 := by
  rw [Finset.sum_add_distrib, productEntry, productEntry, ← commute a b r]
  by_cases hc : c = dest b (dest a r)
  · simp only [ite_eq_left hc, signs]
    by_cases hab : a = b
    · subst b; rw [invol] at hc; simp [hc]
    · simp [hab]
  · simp only [ite_eq_right hc, add_zero]
    by_cases hab : a = b
    · subst b; rw [invol] at hc; simp [Ne.symm hc]
    · simp [hab]

theorem symm (a : Fin 9) (r c : Fin 16) : gamma9 a r c = gamma9 a c r := by
  unfold gamma9
  split_ifs <;> simp_all
  omega

private theorem distinct : ∀ g : Fin 36, (pairs36.getD g.val (0,1)).1 ≠ (pairs36.getD g.val (0,1)).2 := by decide +kernel

theorem skew (g : Fin 36) (r c : Fin 16) : spin9Entry g r c = -spin9Entry g c r := by
  let p := pairs36.getD g.val (0, 1)
  have h := cliff p.1 p.2 r c
  rw [Finset.sum_add_distrib, ite_eq_right (fun h => distinct g h.1)] at h
  have ht : ∑ k : Fin 16, gamma9 p.2 r k * gamma9 p.1 k c = ∑ k : Fin 16, gamma9 p.1 c k * gamma9 p.2 k r := by
    apply Finset.sum_congr rfl; intro k _
    rw [symm p.2 r k, symm p.1 k c, mul_comm]
  rw [ht] at h
  change ((∑ k : Fin 16, gamma9 p.1 r k * gamma9 p.2 k c : ℤ) : ℝ) = -((∑ k : Fin 16, gamma9 p.1 c k * gamma9 p.2 k r : ℤ) : ℝ)
  exact_mod_cast eq_neg_of_add_eq_zero_left h

end CliffEntry

theorem cliffSkew : (∀ a b : Fin 9, ∀ r c : Fin 16, ∑ k : Fin 16, (gamma9 a r k * gamma9 b k c + gamma9 b r k * gamma9 a k c) = if a = b ∧ r = c then 2 else 0) ∧ (∀ g : Fin 36, ∀ r c : Fin 16, spin9Entry g r c = -spin9Entry g c r) :=
  ⟨CliffEntry.cliff, CliffEntry.skew⟩

end F4Spin9InstantonObstruction
