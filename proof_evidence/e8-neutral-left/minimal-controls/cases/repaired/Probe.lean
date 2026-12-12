import Init
namespace Probe
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
private theorem combine {α} (l : List α) (f : α → Bool) (a b : Nat) (h : ((l.drop a).take b).all f) (ht : (l.drop (a+b)).all f) : (l.drop a).all f := by
  have hh := List.take_append_drop b (l.drop a); rw [← hh,List.all_append]; simp [h,List.drop_drop,ht]
private theorem all_of_left_bands {α : Type} (l : List α) (f : α → Bool)
    (hlen : l.length = 816)
    (h0 : ((l.drop 0).take 64).all f)
    (h1 : ((l.drop 64).take 64).all f)
    (h2 : ((l.drop 128).take 256).all f)
    (h3 : ((l.drop 384).take 256).all f)
    (h4 : ((l.drop 640).take 176).all f) : ∀ i ∈ l, f i := by
  have tail : (l.drop 816).all f := by
    rw [List.drop_eq_nil_of_le (Nat.le_of_eq hlen)]
    rfl
  exact List.all_eq_true.mp
    (combine l f 0 64 h0
      (combine l f 64 64 h1
        (combine l f 128 256 h2
          (combine l f 384 256 h3
            (combine l f 640 176 h4 tail)))))


def leftBand (p : Fin 816 → Bool) (a b : Nat) :=
  (((List.finRange 816).drop a).take b).all p

def p (i : Fin 816) : Bool := i.val < 816

theorem allFin816
    (h0 : leftBand p 0 64) (h1 : leftBand p 64 64) (h2 : leftBand p 128 256)
    (h3 : leftBand p 384 256) (h4 : leftBand p 640 176) : ∀ i, p i := by
  intro i
  exact all_of_left_bands (List.finRange 816) p List.length_finRange h0 h1 h2 h3 h4
    i (List.mem_finRange i)

#print axioms allFin816
end Probe
