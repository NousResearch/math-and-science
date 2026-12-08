import Lemmas.DeleteStream
namespace F4Sp3Sp1InstantonComplex.DelFour
open ZRows C3Sparse
abbrev Ix := Fin 28 × Fin 28 × Fin 24
def pack4 (a b c d : U) : ℕ := 32768*a.val + 1024*b.val + 32*c.val + d.val
def key4 (t : IncTuple 4) := pack4 (t.val 0) (t.val 1) (t.val 2) (t.val 3)
def push (i : U) (x : ℕ × ℤ) : Row ℕ :=
  let r := Fin.ofNat 28 (x.1/1024); let s := Fin.ofNat 28 (x.1%1024/32); let t := Fin.ofNat 28 (x.1%32)
  if i<r then [(pack4 i r s t,x.2)] else if i=r then [] else if i<s then [(pack4 r i s t,-x.2)] else if i=s then [] else if i<t then [(pack4 r s i t,x.2)] else if i=t then [] else [(pack4 r s t i,-x.2)]
lemma digits (r s t : U) : Fin.ofNat 28 (pack r s t / 1024) = r ∧ Fin.ofNat 28 (pack r s t % 1024 / 32) = s ∧ Fin.ofNat 28 (pack r s t % 32) = t := by simp only [pack,Fin.ext_iff,Fin.val_ofNat]; omega
lemma eq4 {a b c d i j k l : U} : pack4 a b c d = pack4 i j k l ↔ a=i ∧ b=j ∧ c=k ∧ d=l := by simp only [pack4,Fin.ext_iff]; omega
set_option maxHeartbeats 1500000 in
lemma push_spec (i a b c d r s t : U) (z : ℤ) (hab : a<b) (hbc : b<c) (hcd : c<d) :
  val (push i (pack r s t,z)) (pack4 a b c d) = (if a=i ∧ b=r ∧ c=s ∧ d=t then z else 0) - (if b=i ∧ a=r ∧ c=s ∧ d=t then z else 0) + (if c=i ∧ a=r ∧ b=s ∧ d=t then z else 0) - (if d=i ∧ a=r ∧ b=s ∧ c=t then z else 0) := by
  obtain ⟨hr,hs,ht⟩ := digits r s t
  simp only [push,hr,hs,ht]; split_ifs <;> simp only [val,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,eq4] <;> (try split_ifs) <;> simp only [Fin.ext_iff,Fin.lt_def] at * <;> omega
lemma packed_rows (p : U × Fin 24) : ∀ q ∈ rows p, ∃ r s t : U, q.1 = pack r s t := by
  intro q h; obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp h; obtain ⟨⟨r,s⟩,z⟩ := v
  simp only [liftOne] at hq; split_ifs at hq <;> simp only [List.mem_singleton,List.not_mem_nil] at hq <;> first | contradiction | (subst q; exact ⟨_,_,_,rfl⟩)
lemma push_list (i a b c d : U) (hab : a<b) (hbc : b<c) (hcd : c<d) (l : Row ℕ) (hl : ∀ q ∈ l, ∃ r s t : U, q.1 = pack r s t) :
 val (l.flatMap (push i)) (pack4 a b c d) = (if a=i then val l (pack b c d) else 0) - (if b=i then val l (pack a c d) else 0) + (if c=i then val l (pack a b d) else 0) - (if d=i then val l (pack a b c) else 0) := by
 induction l with
 | nil => simp [val]
 | cons q l ih =>
   obtain ⟨n,z⟩ := q; obtain ⟨r,s,t,e⟩ := hl (n,z) (by simp); change n = _ at e; subst n
   rw [List.flatMap_cons,valAppend,push_spec _ _ _ _ _ _ _ _ _ hab hbc hcd, ih (fun q h => hl q (by simp [h]))]
   simp only [valCons,pack_eq,ite_add_zero,← ite_and,eq_comm (a:=r),eq_comm (a:=s),eq_comm (a:=t)]
   ring
def raw (p : Ix) : Row ℕ := (rows p.2).flatMap (push p.1)
theorem raw_spec (p : Ix) (t : IncTuple 4) : val (raw p) (key4 t) = zFour p t := by
 rw [raw,key4,push_list _ _ _ _ _ (t.property (by decide : (0:Fin 4)<1)) (t.property (by decide : (1:Fin 4)<2)) (t.property (by decide : (2:Fin 4)<3)) _ (packed_rows p.2),zFour,zWedge,Fin.sum_univ_four]
 simp only [rows_spec,tripleKey]
 let V := fun a b c : Fin 4 => val (rows p.2) (pack (t.val a) (t.val b) (t.val c))
 change _ = (if t.val 0=p.1 then (-1:ℤ)^0*V 1 2 3 else 0) + (if t.val 1=p.1 then (-1:ℤ)^1*V 0 2 3 else 0) + (if t.val 2=p.1 then (-1:ℤ)^2*V 0 1 3 else 0) + (if t.val 3=p.1 then (-1:ℤ)^3*V 0 1 2 else 0)
 dsimp only [V]; split_ifs <;> ring
end F4Sp3Sp1InstantonComplex.DelFour
