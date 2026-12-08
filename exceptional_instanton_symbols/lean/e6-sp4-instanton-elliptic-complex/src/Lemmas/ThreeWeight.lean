import Lemmas.ThreeFast
namespace E6Sp4InstantonComplex.ThreeRow
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
def lbl (x : Nat) := ([2,2,4,4,6,6,0,0,0,0,2,2,4,4,6,6,3,7,1,5,4,6,2,4,5,5,3,3,5,7,1,3,6,6,2,2,7,7,1,1,0,0] : List Nat).getD x 0
def pt (q : PairEntry) := (lbl q.1.1 + lbl q.1.2)%8
def rt (g : G) := pt (pairs g).head!
def tagP (p : U × G) := (lbl p.1 + rt p.2)%8
def picks (b : Nat) := ids.filter (fun p => tagP p == b)
def liftRow (d : Bool) (p : U × G) := if d then clipCode (fast3 p) else fast3 p
def block (d : Bool) (b : Nat) := (picks b).map (liftRow d)
def expected (d : Bool) (b : Nat) := (if d then [183,176,181,176,183,176,183,176] else [188,180,187,180,188,180,187,180] : List Nat).getD b 0
def OK (d : Bool) (b : Fin 8) := ThreeEC.rank? 32 (block d b) = some (expected d b)
def tag (x : Nat) := (lbl (x%42)+lbl (x/42%42)+lbl (x/1764%42))%8
private theorem tag_sorted (a b c : U) : tag (a.val+42*(b.val+42*c.val)) = (lbl a+lbl b+lbl c)%8 := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; change a.val < 42 at ha; change b.val < 42 at hb; change c.val < 42 at hc
  unfold tag; rw [show (a.val+42*(b.val+42*c.val))%42 = a.val by omega,show (a.val+42*(b.val+42*c.val))/42%42 = b.val by omega,show (a.val+42*(b.val+42*c.val))/1764%42=c.val by omega]
private theorem tag_insert (i : U) (s : Fin 3) (q : PairEntry) (z : ℕ × ℤ) (hz : z ∈ insert3 i s q) : tag z.1 = (lbl i + pt q)%8 := by
  unfold insert3 at hz; dsimp only at hz; split_ifs at hz <;> simp only [List.mem_nil_iff,List.mem_singleton] at hz <;> try contradiction
  all_goals subst z; simp only [tag_sorted,pt]; omega
private theorem same : ∀ (g : G), (pairs g).all (fun q => pt q == rt g) = true := by decide +kernel
theorem support (p : U × G) (z : ℕ × ℤ) (hz : z ∈ fast3 p) : tag z.1 = tagP p := by
  obtain ⟨l,hl,hz⟩ := List.mem_flatten.mp hz
  obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨q,hq,hz⟩ := List.mem_flatMap.mp hz
  rw [tag_insert _ _ _ _ hz]; unfold tagP; rw [beq_iff_eq.mp (List.all_eq_true.mp (same p.2) q hq)]
end E6Sp4InstantonComplex.ThreeRow
