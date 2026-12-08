import Lemmas.CubicBuckets
namespace E7Spin12Sp1InstantonComplex.CubicCert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
def tagPair (q : PairEntry) := (q.1.1.val%8) ^^^ (q.1.2.val%8)
theorem samePairTag : ∀ (g : G), (pairs g).all (fun q => tagPair q == tagPair (pairs g).head!) = true := by decide +kernel
private lemma tag_sorted (a b c : U) : tag (a.val+64*(b.val+64*c.val)) = a.val%8 ^^^ b.val%8 ^^^ c.val%8 := by
  unfold tag; congr 2 <;> have ha := a.isLt <;> have hb := b.isLt <;> change a.val < 64 at ha <;> change b.val < 64 at hb <;> omega
private lemma tag_insert (i : U) (s : Fin 3) (q : PairEntry) (z : ℕ × ℤ) (hz : z ∈ insert3 i s q) : tag z.1 = i.val%8 ^^^ tagPair q := by
  unfold insert3 at hz; dsimp only at hz; split_ifs at hz <;> simp only [List.mem_nil_iff,List.mem_singleton] at hz <;> try contradiction
  all_goals subst z; simp [tag_sorted,tagPair,Nat.xor_assoc,Nat.xor_comm,Nat.xor_left_comm]
theorem support (p : U × G) (z : ℕ × ℤ) (hz : z ∈ fast3 p) : tag z.1 = tagP p := by
  obtain ⟨l,hl,hz⟩ := List.mem_flatten.mp hz
  obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨q,hq,hz⟩ := List.mem_flatMap.mp hz
  rw [tag_insert _ _ _ _ hz]
  have he := List.all_eq_true.mp (samePairTag p.2) q hq
  change _ = (p.1.val%8 ^^^ (pairs p.2).head!.1.1.val%8) ^^^ (pairs p.2).head!.1.2.val%8
  rw [Nat.xor_assoc]; exact congrArg _ (beq_iff_eq.mp he)
end E7Spin12Sp1InstantonComplex.CubicCert
