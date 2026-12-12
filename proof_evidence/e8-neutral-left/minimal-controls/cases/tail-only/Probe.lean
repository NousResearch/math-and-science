import Init
namespace Probe
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
private theorem combine {α} (l : List α) (f : α → Bool) (a b : Nat) (h : ((l.drop a).take b).all f) (ht : (l.drop (a+b)).all f) : (l.drop a).all f := by
  have hh := List.take_append_drop b (l.drop a); rw [← hh,List.all_append]; simp [h,List.drop_drop,ht]
def leftBand (p : Fin 816 → Bool) (a b : Nat) :=
  (((List.finRange 816).drop a).take b).all p

def p (i : Fin 816) : Bool := i.val < 816

theorem allFin816
    (h0 : leftBand p 0 64) (h1 : leftBand p 64 64) (h2 : leftBand p 128 256)
    (h3 : leftBand p 384 256) (h4 : leftBand p 640 176) : ∀ i, p i := by
  have hl : ((List.finRange 816).drop 0).all p := by
    apply combine _ _ _ _ h0; apply combine _ _ _ _ h1; apply combine _ _ _ _ h2
    apply combine _ _ _ _ h3; apply combine _ _ _ _ h4
    rw [List.drop_eq_nil_of_le (Nat.le_of_eq (List.length_finRange (n := 816)))]
    rfl
  exact fun i => List.all_eq_true.mp hl i (List.mem_finRange i)

#print axioms allFin816
end Probe
