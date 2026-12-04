import Lemmas.SLSearchPrice
namespace V7.SL.Ctrl.Price
lemma visitsBound (n U : ℕ) (hu : 0<U) : visits n U ≤ 4*(n+1)^13*U^2 := by
  have h : n^6+1 ≤ (n+1)^6 := by ring_nf;omega
  have u : U+1 ≤ 2*U := by omega
  calc visits n U ≤ (n+1)*((n+1)^6)^2*(2*U)^2 := by unfold visits;gcongr
       _ = _ := by ring
/-- The extra U in the exponent comes exclusively from the primitive trial. -/
theorem programPoly {D N W L a S b : ℕ} (p : V7.SL.Stmt 64) (hN : 0<N) (H : Init.width D N ≤ W) (hW : W ≤ L*(N.size+1)^a) (tr : Contract N (V7.cutoff D N) N.size W (S*(N.size+1)^b*V7.cutoff D N) p) : V7.SL.price (Shared.program D p) (input N) ≤ (4*(S+40000*(4*L+2)^2))*(N.size+1)^(13+max b (2*a))*(V7.cutoff D N)^3 := by
  let x := N.size+1
  let U := V7.cutoff D N
  let m := max b (2*a)
  have u : 0<U := by unfold U V7.cutoff;positivity
  have x0 : 0<x := by dsimp [x];omega
  have pow1 : 1≤x^a := Nat.one_le_pow _ _ x0
  have bw : 4*W+2 ≤ (4*L+2)*x^a := by change W ≤ L*x^a at hW; nlinarith only [hW,pow1]
  have pb : x^b ≤ x^m := Nat.pow_le_pow_right x0 (le_max_left ..)
  have pa : x^(a*2) ≤ x^m := Nat.pow_le_pow_right x0 (by unfold m;rw [Nat.mul_comm];exact le_max_right ..)
  have ck : 200*C W ≤ (40000*(4*L+2)^2)*x^m := by
    calc 200*C W ≤ 200*(200*((4*L+2)*x^a)^2) := by unfold C;gcongr
         _ = (40000*(4*L+2)^2)*x^(a*2) := by rw [pow_mul];ring
         _ ≤ _ := Nat.mul_le_mul_left _ pa
  have cku := ck.trans (Nat.le_mul_of_pos_right _ u)
  have pq : S*x^b*U+200*C W ≤ (S+40000*(4*L+2)^2)*x^m*U := by
    rw [Nat.add_mul,Nat.add_mul];exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left S pb)) cku
  have tot := programBound p hN H tr
  exact tot.trans ((Nat.mul_le_mul (visitsBound _ _ u) pq).trans_eq (by change 4*x^13*U^2*((S+40000*(4*L+2)^2)*x^m*U)=_*x^(13+m)*U^3;rw [pow_add];ring))
end V7.SL.Ctrl.Price
