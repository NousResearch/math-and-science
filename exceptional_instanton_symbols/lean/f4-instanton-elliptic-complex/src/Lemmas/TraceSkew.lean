import Lemmas.TraceAssociativity
namespace F4InstantonComplex
private theorem trsub (X Y Z : Albert) : jtrace (jmul (Albert.sub X Y) Z) = jtrace (jmul X Z) - jtrace (jmul Y Z) := by
  have hs (x y z : Octonion) : odot (fun i => x i-y i) z = odot x z-odot y z := by simp [odot,sub_mul,Finset.sum_sub_distrib]
  dsimp only [jtrace,jmul,Albert.sub]
  simp only [hs]; ring
private theorem skewAlbert (A B U V : Albert) : jtrace (jmul (jderiv A B U) V) + jtrace (jmul U (jderiv A B V)) = 0 := by
  rw [product_comm U (jderiv A B V)]
  simp only [jderiv, trsub]
  rw [trace_assoc A (jmul B U) V, trace_assoc B (jmul A U) V, trace_assoc A (jmul B V) U, trace_assoc B (jmul A V) U]
  rw [product_comm (jmul B V) (jmul A U), product_comm (jmul A V) (jmul B U)]
  ring
theorem trace_skew (A B u v : V) : jtrace (jmul (jderiv (toAlbert A) (toAlbert B) (toAlbert u)) (toAlbert v)) + jtrace (jmul (toAlbert u) (jderiv (toAlbert A) (toAlbert B) (toAlbert v))) = 0 := skewAlbert _ _ _ _
end F4InstantonComplex
