import Lemmas.RelQuarticRowsD
namespace F4Sp3Sp1InstantonComplex.RelQ
def MRaw (lo hi : ℕ) := ∀ n : ℕ, lo ≤ n → n < hi → fastR n = true
theorem mRawCheck (lo len : ℕ) (h : (List.range' lo len).all fastR = true) : MRaw lo (lo+len) := by
  intro n hl hr
  exact List.all_eq_true.mp h n (List.mem_range'.mpr ⟨n-lo, by omega, by omega⟩)
theorem mRawJoin {a b c : ℕ} (u : MRaw a b) (v : MRaw b c) : MRaw a c := by
  intro n hn hr; by_cases h : n < b; exact u _ hn h; exact v _ (by omega) hr
theorem interval_of_mRaw (a b : ℕ) (h : MRaw (32*a) (32*b)) : Interval a b := by
  intro i hi hj; apply part_sound; apply List.all_eq_true.mpr; intro n hn
  obtain ⟨k,hk,hkn⟩ := List.mem_range'.mp hn
  exact Bool.or_eq_true_iff.mpr (.inr (h n (by omega) (by omega)))
open Lean Elab Command in
elab "relMRaw " id:ident a:num b:num s:num : command => do
  let nm := fun (i j : Nat) => mkIdent (id.getId.appendAfter ("_"++toString i++"_"++toString j))
  let num := fun (i : Nat) => Syntax.mkNumLit (toString i)
  let mut st : Array (Nat × Nat × Ident) := #[]
  for k in [:((b.getNat-a.getNat)*32+s.getNat-1)/s.getNat] do
    let i := a.getNat*32+k*s.getNat; let j := min (i+s.getNat) (b.getNat*32)
    let n := nm i j; let i' := num i; let j' := num j; let d := num (j-i)
    elabCommand (← `(theorem $n : MRaw $i' $j' := mRawCheck $i' $d (by decide +kernel)))
    st := st.push (i,j,n)
  while st.size > 1 do
    let mut nx := #[]
    for i in [:((st.size+1)/2)] do
      let (x,y,l) := st[2*i]!
      if h : 2*i+1 < st.size then
        let (_,z,r) := st[2*i+1]; let n := nm x z; let xx := num x; let zz := num z
        elabCommand (← `(theorem $n : MRaw $xx $zz := mRawJoin $l $r)); nx := nx.push (x,z,n)
      else nx := nx.push (x,y,l)
    st := nx
  let (_,_,r) := st[0]!; elabCommand (← `(theorem $id : Interval $a $b := interval_of_mRaw _ _ $r))
end F4Sp3Sp1InstantonComplex.RelQ
