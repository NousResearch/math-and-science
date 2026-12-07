import Mathlib
section
variable {K : Type} [Field K]
def srEdgePolynomial (x y c d u v s t : K) : K := c*d*(v-u)*(t-s)/(y-x) - (y-x)*(c+d)

theorem srAffineWeights (x y z g h k : K) (hxy : y-x ≠ 0) (hk : k ≠ 0) (hs : g+h+k=0) (hw : g*x+h*y+k*z=0) : ∃ m : K, m ≠ 0 ∧ g=m*(z-y) ∧ h=m*(x-z) ∧ k=m*(y-x) := by
  refine ⟨k/(y-x), div_ne_zero hk hxy, ?_, ?_, by field_simp⟩
  · field_simp; linear_combination y*hs-hw
  · field_simp; linear_combination hw-x*hs

theorem srTriangleAlgebra (x y z c d e u v w s t l : K) (xy : y-x ≠ 0) (yz : z-y ≠ 0) (zx : x-z ≠ 0)
    (H : (c*(z-y)+d*(x-z)+e*(y-x))*(c*(z-y)*u*s+d*(x-z)*v*t+e*(y-x)*w*l-((z-y)*x^2+(x-z)*y^2+(y-x)*z^2)) = (c*(z-y)*u+d*(x-z)*v+e*(y-x)*w)*(c*(z-y)*s+d*(x-z)*t+e*(y-x)*l)) : srEdgePolynomial x y c d u v s t + srEdgePolynomial y z d e v w t l + srEdgePolynomial z x e c w u l s = 0 := by
  unfold srEdgePolynomial
  field_simp [xy,yz,zx]
  linear_combination H
end
