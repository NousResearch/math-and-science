import Lemmas.RelQuarticWitness
namespace F4Sp3Sp1InstantonComplex.RelQ
open C3Sparse ZRows
abbrev J := Fin 8036
noncomputable section
def tk (t : IncTuple 4) := FourSyz.key4 (t.val 0) (t.val 1) (t.val 2) (t.val 3)
def vk (j : J) (t : IncTuple 4) : ℤ := val (bRow j.val) (order (tk t))
private lemma enrich_cons (q : ℕ) (z : ℤ) (l : ZL) : enrich ((q,z) :: l) = (order q, z) :: enrich l := rfl
private lemma small (n k : ℕ) (hn : n<1048576) (hk : k<1048576) : order n = order k ↔ n = k := by
  constructor
  · intro h
    have hmod := congrArg (· % 1048576) h
    dsimp only [order] at hmod
    rw [Nat.add_comm _ n, Nat.add_comm _ k, Nat.mul_comm _ 1048576, Nat.mul_comm _ 1048576,
        Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk] at hmod
    exact hmod
  · exact congrArg order
private theorem val_enrich (r : ZL) (h : ∀ p ∈ r, p.1<1048576) (k : ℕ) (hk : k<1048576) : val (enrich r) (order k) = val r k := by
  induction r with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨q,z⟩ := p
    rw [enrich_cons, valCons, valCons, ih (fun p' hp' => h p' (List.mem_cons_of_mem (q,z) hp'))]
    by_cases heq : q = k
    · simp only [heq, ite_true]
    · have hne : order q ≠ order k := fun ho => heq ((small q k (h (q,z) List.mem_cons_self) hk).mp ho)
      simp only [heq, hne, ite_false]
private theorem ins_small (i a b c : U) (v : ℤ) (p : ℕ×ℤ) (hp : p ∈ FourSyz.ins i a b c v) : p.1 < 1048576 := by
  have H (a b c d : U) : FourSyz.key4 a b c d < 1048576 := by unfold FourSyz.key4; have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; omega
  unfold FourSyz.ins at hp
  repeat' split at hp
  all_goals first | exact False.elim (List.not_mem_nil hp) | (obtain rfl := List.mem_singleton.mp hp; exact H _ _ _ _)
private theorem raw_small (n : ℕ) : ∀ p ∈ FourSyz.vw n, p.1<1048576 := by
  intro p hp; change p ∈ List.flatMap _ _ at hp; obtain ⟨q,hq,hl⟩ := List.mem_flatMap.mp hp; exact ins_small _ _ _ _ _ p hl
abbrev rowTest (n : ℕ) := rowOK n && (fRow n).all (fun p => decide (p.1 < 8036))
theorem cover_of_rows (h : ∀ n : Fin 9072, rowTest n = true) : C4a ≤ ZRows.spanC vk := by
  apply FourSyz.all_mem; intro i hi
  let n : Fin 9072 := ⟨i,hi⟩
  obtain ⟨ok,ok'⟩ := Bool.and_eq_true_iff.mp (h n)
  let fs : List (J×ℤ) := (fRow i).attach.map (fun p => (⟨p.val.1, of_decide_eq_true (List.all_eq_true.mp ok' p.val p.property)⟩,p.val.2))
  have he (k : ℕ) : (fs.map (fun p => p.2*val (bRow p.1.val) k)).sum = ((fRow i).map (fun p => p.2*val (bRow p.1) k)).sum := by
    simp only [fs,List.map_map,Function.comp_def]; exact congrArg List.sum (List.attach_map_val (f:=fun (p:ℕ×ℤ) => p.2*val (bRow p.1) k))
  change C3Sparse.onestep (fun j => enrich (FourSyz.vw j)) bRow fac fRow i = true at ok
  have H' := Bool.and_eq_true_iff.mp ok
  have hh (t : IncTuple 4) : fac i * val (FourSyz.vw i) (tk t) = (fs.map (fun p => p.2*vk p.1 t)).sum := by
    rw [show (fs.map (fun p => p.2*vk p.1 t)).sum = _ from he (order (tk t))]
    rw [← val_enrich _ (raw_small i) _ (by unfold tk FourSyz.key4; omega)]
    have heq := C3Sparse.valZero _ H'.2 (order (tk t)); rw [eval_normalize,valAppend,val_scale',val_scale',val_combine'] at heq; exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg,neg_one_mul] using heq)
  have mem : ZRows.Combinations (fun (_ : Unit) t => val (FourSyz.vw i) (tk t)) vk := fun _ => ⟨_,fs,of_decide_eq_true H'.1,hh⟩
  exact ZRows.combinations_le mem (Submodule.subset_span ⟨(),rfl⟩)
end
end F4Sp3Sp1InstantonComplex.RelQ
