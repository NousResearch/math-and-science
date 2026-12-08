import Lemmas.QuartLargeMinor
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Large
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def rhs (p : Nat) (rs : List Row) := Id.run do
  let mut t : Std.TreeMap Nat (Nat × Nat) := ∅
  let mut used := #[]
  for (r,i) in rs.zipIdx do
    let mut x := imageBits (fun k => 1 <<< (k%p)) r; let mut a := 1 <<< t.size
    for _ in [:rs.length+1] do
      if x == 0 then break
      let k := x.log2
      match t[k]? with
      | none => t := t.insert k (x,a); used := used.push i; break
      | some (v,b) => x := x ^^^ v; a := a ^^^ b
  let mut q : Array Nat := Array.replicate p 0
  for (k,(x,a)) in t.toList do
    let mut y := x ^^^ (1 <<< k); let mut v := a
    for _ in [:p] do
      if y == 0 then break
      let j := y.log2; y := y ^^^ (1 <<< j); v := v ^^^ q[j]!
    q := q.set! k v
  return (used,q)
abbrev ID := G × Nat × Nat
def idCode (s : ID) := s.1.val + ((s.2.1 + (s.2.2 <<< 7)) <<< 8)
def decode (s : Nat) : ID := (Fin.ofNat 136 (s%256),s>>>8%128,s>>>15%128)
def selected (d : Bool) (w p : Nat) : Nat := Id.run do
  let ids := (MP.aids d w).toArray
  let (use,_) := rhs p (MP.rows d w)
  return use.toList.foldr (fun i z => (z<<<22)+idCode ids[i]!) 0
def matrix (d : Bool) (w p n : Nat) : Array Nat := Id.run do
  let (_,q) := rhs p (MP.rows d w)
  return ((List.range ((p+31)/32)).map (fun i => (List.range 32).foldr (fun j z => (z<<<n)+q[32*i+j]?.getD 0) 0)).toArray
def idAt (ids i : Nat) := decode ((ids >>> (22*i)) % 4194304)
def func (q : Array Nat) (n p k : Nat) := let j := k%p; ((q[j/32]?.getD 0) >>> (n*(j%32)))%(2^n)
def testID (d : Bool) (w : Nat) (s : ID) : Bool := s.2.1 < s.2.2 && s.2.2 < 112 && (!d || s.2.1 != 0) && MP.ag s.1 + MP.aw s.2.1 + MP.aw s.2.2 == w
def test (d : Bool) (w ids : Nat) (q : Array Nat) (n p i : Nat) := let (g,a,b) := idAt ids i; testID d w (g,a,b) && imageBits (func q n p) (MP.ar4 d g a b) == 1<<<i
open private ag_eq aw_eq from Lemmas.QuadChartMP
lemma id_ok {d w g a b} (h : testID d w (g,a,b) = true) : (g,a,b) ∈ MP.aids d w := by
  rw [MP.aids_eq,qiff,quadIds_iff]; simp only [testID,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at h
  have ha := h.1.1.1; have hb := h.1.1.2
  refine ⟨ha,hb,by cases d <;> simp_all,?_⟩
  simpa only [ag_eq,aw_eq ⟨a,by omega⟩,aw_eq ⟨b,hb⟩] using h.2
lemma conclude {d w ids q n p} (h : ∀ i : Fin n, test d w ids q n p i.val = true) : n ≤ Module.finrank ℂ (space (quartBlock d w)) := by
  rw [blockEq,MP.same]; let r (i : Fin n) := let s := idAt ids i; MP.ar4 d s.1 s.2.1 s.2.2
  apply lower _ r _ (func q n p)
  · intro i; exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (h i)).2).trans (by simp [Nat.shiftLeft_eq])
  · intro i; exact List.mem_map.mpr ⟨idAt ids i,id_ok (Bool.and_eq_true_iff.mp (h i)).1,rfl⟩
end E8E7Sp1InstantonComplex.Replay.QuartNum.Large
