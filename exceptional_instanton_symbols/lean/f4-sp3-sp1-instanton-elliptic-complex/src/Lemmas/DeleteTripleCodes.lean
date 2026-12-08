import Lemmas.DeletePairCert
import Lemmas.SplitFourRankAlg
namespace F4Sp3Sp1InstantonComplex.DeleteRank
abbrev DI := Fin 28 × Fin 24
def put3 (d i : ℕ) (p : ℕ × ℤ) : Option (ℕ × ℤ) :=
  let a := p.1/28; let b := p.1%28
  if d=i ∨ d=a ∨ d=b ∨ i=a ∨ i=b then none else
  if i<a then some (784*i+28*a+b,p.2) else if i<b then some (784*a+28*i+b,-p.2) else some (784*a+28*b+i,p.2)
def codes3 (d i : ℕ) (g : Fin 24) : Row := (pairRow g).filterMap (put3 d i)
def keys3 : List DI := (List.finRange 24).flatMap (fun g => (List.finRange 28).map (fun i => (i,g)))
private def atom (p : ℕ × ℤ) (x : ℕ) := if p.1 = x then p.2 else 0
private theorem val_c (p : ℕ × ℤ) (r : Row) (x : ℕ) : val (p::r) x = atom p x + val r x := rfl
private theorem key3_eq {a b c x y z : ℕ} (hb : b<28) (hc : c<28) (hy : y<28) (hz : z<28) : 784*a+28*b+c=784*x+28*y+z ↔ a=x ∧ b=y ∧ c=z := by omega
private theorem put3_atom (p : ℕ × ℤ) (d i x y z : ℕ) (hxy : x<y) (hyz : y<z) (hz : z<28) (hi : i<28) (hp : p.1/28 < p.1%28) : (match put3 d i p with | none => 0 | some q => atom q (784*x+28*y+z)) = if d=x ∨ d=y ∨ d=z then 0 else (if i=x then atom p (28*y+z) else 0) - (if i=y then atom p (28*x+z) else 0) + (if i=z then atom p (28*x+y) else 0) := by
  have hm := Nat.mod_lt p.1 (by decide : 0<28)
  have hh := Nat.div_add_mod p.1 28
  have kp {u v : ℕ} (hv : v<28) : p.1=28*u+v ↔ p.1/28=u ∧ p.1%28=v := by omega
  unfold put3; dsimp only
  split_ifs <;> simp only [atom,key3_eq (hb:=by omega) (hc:=by omega) (hy:=by omega) (hz:=hz),kp hz,kp (hyz.trans hz)] <;> (try split_ifs) <;> omega
private theorem put3_formula (l : Row) (d i x y z : ℕ) (hxy : x<y) (hyz : y<z) (hz : z<28) (hi : i<28) (hl : ∀ p ∈ l, p.1/28 < p.1%28) : val (l.filterMap (put3 d i)) (784*x+28*y+z) = if d=x ∨ d=y ∨ d=z then 0 else (if i=x then val l (28*y+z) else 0) - (if i=y then val l (28*x+z) else 0) + (if i=z then val l (28*x+y) else 0) := by
  induction l with
  | nil => simp [val]
  | cons p l ih =>
    have hp := put3_atom p d i x y z hxy hyz hz hi (hl p (by simp))
    specialize ih (fun q hq => hl q (by simp [hq]))
    cases he : put3 d i p <;> simp only [List.filterMap_cons,he,val_c] at hp ⊢ <;> split_ifs at * <;> omega
set_option maxHeartbeats 1500000 in
private theorem goodPairRows : ∀ (g : Fin 24), ∀ p ∈ pairRow g, p.1/28 < p.1%28 := by decide +kernel
noncomputable def deletedZ (d : Fin 28) (p : DI) (t : IncTuple 3) : ℤ := if ∃ j,t.val j=d then 0 else zThree p t
theorem codes3_spec (d : Fin 28) (p : DI) (t : IncTuple 3) : val (codes3 d.val p.1.val p.2) (784*(t.val 0).val+28*(t.val 1).val+(t.val 2).val) = deletedZ d p t := by
  have h01 := t.property (by decide : (0 : Fin 3)<1); have h12 := t.property (by decide : (1 : Fin 3)<2)
  rw [codes3,put3_formula _ _ _ _ _ _ h01 h12 (t.val 2).isLt p.1.isLt (goodPairRows p.2)]
  simp only [pair_row_spec _ _ _ h01,pair_row_spec _ _ _ h12,pair_row_spec _ _ _ (h01.trans h12),deletedZ]
  have he : (∃ j, t.val j=d) ↔ d=t.val 0 ∨ d=t.val 1 ∨ d=t.val 2 := by constructor; rintro ⟨j,h⟩; fin_cases j <;> simp_all; rintro (rfl|rfl|rfl); exact ⟨0,rfl⟩; exact ⟨1,rfl⟩; exact ⟨2,rfl⟩
  simp only [he,Fin.val_inj]; congr 1
  unfold zThree zWedge
  rw [show (∑ j : Fin (2+1), (if t.val j=p.1 then (-1:ℤ)^j.val*zTwo p.2 ⟨t.val ∘ j.succAbove,t.property.comp (Fin.strictMono_succAbove _)⟩ else 0)) = _ from Fin.sum_univ_three _]
  change _ = (if t.val 0=p.1 then (-1:ℤ)^0*fastSplitEntry p.2 (t.val 1) (t.val 2) else 0) + (if t.val 1=p.1 then (-1:ℤ)^1*fastSplitEntry p.2 (t.val 0) (t.val 2) else 0) + (if t.val 2=p.1 then (-1:ℤ)^2*fastSplitEntry p.2 (t.val 0) (t.val 1) else 0)
  simp [eq_comm,←fastSplitEntry_spec]; split_ifs <;> ring
end F4Sp3Sp1InstantonComplex.DeleteRank
