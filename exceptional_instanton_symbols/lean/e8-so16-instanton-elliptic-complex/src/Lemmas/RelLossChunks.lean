import Lemmas.RelLossCheck
namespace E8So16InstantonComplex.RelLoss
open Sparse QuarticSparse
def vcache (free : List Id) (es : List Eqn) (x : Cache) :=
  x.row.all (fun z => keep z.1 || free.contains z.1 || (es.map Prod.fst).contains z.1) && es.all (fun e => e.2.1 * atKey x e.1 == (e.2.2.map (fun z => z.2 * atKey x z.1)).sum)
private lemma sum_combine (l : List Term) (x : Row Size) : (l.map (fun z => z.2 * val x z.1)).sum = combine x l := by induction l with | nil => rfl | cons p l ih => cases p; simp [combine,ih]
private theorem vcache_ok (free es x) : vcache free es (boxed x) = valid free es x := by simp only [vcache,valid,at_ok,sum_combine,boxed]
def chunk (w : Weight 4) (f : List Id) (e : List Eqn) (k : Fin 12) := (List.finRange 10).all (fun t => (runGen false w ⟨10*k.val+t.val,by have := t.isLt; have := k.isLt; omega⟩).all (fun x => vcache f e (boxed x)))
theorem of_chunks (w f e) (h0 : e.all (fun a : Eqn => a.2.1 != 0 && a.2.2.all (fun z => keep z.1 || f.contains z.1))) (h : ∀ k, chunk w f e k) : cert w f e := by
  apply Bool.and_eq_true_iff.mpr; refine ⟨h0,?_⟩
  apply List.all_eq_true.mpr; intro x hx
  obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hx
  let k : Fin 12 := ⟨g.val/10,by have := g.isLt; omega⟩
  let t : Fin 10 := ⟨g.val%10,Nat.mod_lt _ (by decide)⟩
  have he : (⟨10*k.val+t.val,by have := t.isLt; have := k.isLt; omega⟩ : Fin 120) = g := Fin.ext (by dsimp [k,t]; omega)
  have a := List.all_eq_true.mp (h k) t (List.mem_finRange t)
  change ((runGen false w ⟨10*k.val+t.val,_⟩).all _) = true at a
  rw [he] at a; exact (vcache_ok f e x) ▸ List.all_eq_true.mp a x hg
end E8So16InstantonComplex.RelLoss
