import Lemmas.TriangleAlgebra

theorem srWeightedCycle {K : Type} [Field K] (x y z r R J g h k u v w s t l : K) (xy : y-x ≠ 0) (yz : z-y ≠ 0) (zx : x-z ≠ 0) (nr : r ≠ 0) (nR : R ≠ 0) (nJ : J ≠ 0) (nk : k ≠ 0) (hs : g*r+h*R+k*J=0) (hc : g*r*x+h*R*y+k*J*z=0) (he : (g+h+k)*(g*(u*s-r*(x*x))+h*(v*t-R*(y*y))+k*(w*l-J*(z*z)))=(g*u+h*v+k*w)*(g*s+h*t+k*l)) : srEdgePolynomial x y r⁻¹ R⁻¹ u v s t + srEdgePolynomial y z R⁻¹ J⁻¹ v w t l + srEdgePolynomial z x J⁻¹ r⁻¹ w u l s = 0 := by
  obtain ⟨m,nm,hg,hh,hk⟩ := srAffineWeights x y z (g*r) (h*R) (k*J) xy (mul_ne_zero nk nJ) hs hc
  have G : g=m*(r⁻¹*(z-y)) := by field_simp; linear_combination hg
  have H : h=m*(R⁻¹*(x-z)) := by field_simp; linear_combination hh
  have T : k=m*(J⁻¹*(y-x)) := by field_simp; linear_combination hk
  apply srTriangleAlgebra _ _ _ _ _ _ _ _ _ _ _ _ xy yz zx
  rw [G,H,T] at he
  have cr : r*r⁻¹=1 := mul_inv_cancel₀ nr
  have cR : R*R⁻¹=1 := mul_inv_cancel₀ nR
  have cJ : J*J⁻¹=1 := mul_inv_cancel₀ nJ
  have X : (m*(r⁻¹*(z-y))*(u*s-r*(x*x))+m*(R⁻¹*(x-z))*(v*t-R*(y*y))+m*(J⁻¹*(y-x))*(w*l-J*(z*z))) = m*(r⁻¹*(z-y)*u*s+R⁻¹*(x-z)*v*t+J⁻¹*(y-x)*w*l-((z-y)*x^2+(x-z)*y^2+(y-x)*z^2)) := by linear_combination -m*(z-y)*x^2*cr-m*(x-z)*y^2*cR-m*(y-x)*z^2*cJ
  rw [X] at he
  apply (mul_left_cancel₀ (mul_ne_zero nm nm) : ∀ {a b : K}, (m*m)*a=(m*m)*b → a=b)
  linear_combination he
