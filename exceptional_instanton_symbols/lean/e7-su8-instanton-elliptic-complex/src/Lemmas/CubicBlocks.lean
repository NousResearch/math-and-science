import Lemmas.CubicFast
import Lemmas.CubicBlockSum
namespace E7Su8InstantonComplex.CubicCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def label (n : ℕ) := if n < 5 then 7 else if n < 15 then 3 else if n < 25 then 5 else if n < 35 then 1 else if n < 40 then 0 else if n < 50 then 4 else if n < 60 then 2 else 6
def tag (x : ℕ) := label (x%70) ^^^ label (x/70%70) ^^^ label (x/4900%70)
def tagPair (q : PairEntry) := label q.1.1.val ^^^ label q.1.2.val
def tagP (p : U × G) := label p.1.val ^^^ tagPair (pairs p.2).head!
theorem samePairTag : ∀ (g : G), (pairs g).all (fun q => tagPair q == tagPair (pairs g).head!) = true := by decide +kernel
private lemma tag_sorted (a b c : U) : tag (a.val+70*(b.val+70*c.val)) = label a.val ^^^ label b.val ^^^ label c.val := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; change a.val < 70 at ha; change b.val < 70 at hb; change c.val < 70 at hc
  unfold tag; rw [show (a.val+70*(b.val+70*c.val))%70 = a.val by omega,show (a.val+70*(b.val+70*c.val))/70%70 = b.val by omega,show (a.val+70*(b.val+70*c.val))/4900%70=c.val by omega]
private lemma tag_insert (i : U) (s : Fin 3) (q : PairEntry) (z : ℕ × ℤ) (hz : z ∈ insert3 i s q) : tag z.1 = label i.val ^^^ tagPair q := by
  unfold insert3 at hz; dsimp only at hz; split_ifs at hz <;> simp only [List.mem_nil_iff,List.mem_singleton] at hz <;> try contradiction
  all_goals subst z; simp [tag_sorted,tagPair,Nat.xor_assoc,Nat.xor_comm,Nat.xor_left_comm]
theorem support (p : U × G) (z : ℕ × ℤ) (hz : z ∈ fast3 p) : tag z.1 = tagP p := by
  obtain ⟨l,hl,hz⟩ := List.mem_flatten.mp hz
  obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨q,hq,hz⟩ := List.mem_flatMap.mp hz
  rw [tag_insert _ _ _ _ hz]; exact congrArg _ (beq_iff_eq.mp (List.all_eq_true.mp (samePairTag p.2) q hq))
def liftRow (d : Bool) (p : U × G) := if d then clipCode (fast3 p) else fast3 p
def picks (b : ℕ) := ids3.filter (fun p => tagP p == b)
def block (d : Bool) (b : ℕ) := (picks b).map (liftRow d)
def tags := List.range 8
private theorem label_lt (n : ℕ) : label n < 8 := by unfold label; split_ifs <;> decide
private theorem xor_lt (x y : ℕ) (hx : x < 8) (hy : y < 8) : x ^^^ y < 8 := (show ∀ x y : Fin 8, x.val ^^^ y.val < 8 by decide) ⟨x,hx⟩ ⟨y,hy⟩
private theorem tag_bound (p : U × G) : tagP p ∈ tags := List.mem_range.mpr (xor_lt _ _ (label_lt _) (xor_lt _ _ (label_lt _) (label_lt _)))
private theorem rows_union (d : Bool) : LowRankCert.space (ids3.map (liftRow d)) = LowRankCert.space (tags.flatMap (block d)) := by
  unfold LowRankCert.space; congr 2; ext r; constructor
  · intro h; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h; exact List.mem_flatMap.mpr ⟨_,tag_bound p,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simp⟩,rfl⟩⟩
  · intro h; obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h; exact List.mem_map.mpr ⟨p,(List.mem_filter.mp hp).1,rfl⟩
theorem block_total (d : Bool) : Module.finrank ℂ (LowRankCert.space (ids3.map (liftRow d))) = (tags.map (fun b => Module.finrank ℂ (LowRankCert.space (block d b)))).sum := by
  rw [rows_union]; apply rank_blocks (t:=tag) (hl:=by decide)
  intro b r hr q hq; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have hb : tagP p = b := beq_iff_eq.mp (List.mem_filter.mp hp).2
  apply Eq.trans _ hb; apply support; cases d
  · exact hq
  · exact (List.mem_filter.mp hq).1
def expected (d : Bool) (b : ℕ) := (if d then [463,550,550,558,550,558,558,490] else [490,560,560,560,560,560,560,490] : List ℕ).getD b 0
theorem from_blocks (d : Bool) (h : ∀ b : Fin 8, LowRankCert.rank? 32 (block d b) = some (expected d b)) : Module.finrank ℂ (LowRankCert.space (ids3.map (liftRow d))) = (tags.map (expected d)).sum := by
  rw [block_total]; congr 1; apply List.map_congr_left; intro b hb
  exact LowRankCert.table_rank (h ⟨b,List.mem_range.mp hb⟩)
end E7Su8InstantonComplex.CubicCert
