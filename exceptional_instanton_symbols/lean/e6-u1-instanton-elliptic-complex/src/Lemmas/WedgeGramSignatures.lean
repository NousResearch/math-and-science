import Lemmas.WedgeGramFastPacked
namespace E6InstantonComplex.WGPacked.Q
open Lean Elab Term
def gZ (k : Nat) := (0x3ffbdf3beb9e37db5d33cb1c2fbadb2baa9a208200420c30811051871441c60461c41420c71851030817de75c6da6585d65544d24503ce34c2ca248 >>> (6*k)) % 64
def gI (i : Nat) := (if i%27 < 3 then 0 else i%27+5) ^^^ (if i<27 then 0 else 32)
def axs (g : Nat) := let t := g%32; let s := if g<32 then 0 else 27; if t=0 then [s,s+1,s+2] else if t<8 then [] else [t-5+s]
def w (i : Nat) : ℤ := if i%27 <3 then 2 else 1
def ff (k i r : Nat) : ℤ :=
  let j := r%27
  let c := (table[k]! >>> (3*(3*(i%27)+(if j<3 then j else 0)))) % 8
  let v : ℤ := match c with | 1=>2 | 2=>-2 | 3=>4 | 4=>-4 | 5=>8 | 6=>-8 | _=>0
  if i ≥ 27 && k ≥ 52 then -v else v
abbrev Sig := List (ℤ × ℤ)
def raw (k i : Nat) : Sig := (axs (gI i ^^^ gZ k)).map fun r =>
  let v := ff k i r
  let z := if 52 ≤ k && k < 55 then 72*v - 16*(ff 52 i r + ff 53 i r + ff 54 i r) else (if 24 ≤ k && k < 52 then 9 else 36)*v
  (w r * v, w i * z)
def allS := (List.range 79).flatMap (fun k => (List.range 54).map (raw k))
elab "wsamples" : term => return Lean.toExpr allS.eraseDups.toArray
def samples : Array Sig := wsamples
elab "wdigits" : term => return Lean.toExpr (((List.range 79).map fun k => (List.range 54).foldl (fun acc i => acc + (samples.toList.idxOf (raw k i) <<< (8*i))) 0).toArray)
def digits : Array Nat := wdigits
def sig (k : TFLabel) (i : Fin 54) := samples[(digits[(wgCode k).val]! >>> (8*i.val))%256]!
def spec (k : TFLabel) (i : Fin 54) := (axes (wgIndexGrade i ^^^ wgGenGrade k)).map fun r => (tfWeight r * fast k i r, tfWeight i * ((tfInvRow k).map (fun c => c.2 * fast c.1 i r)).sum)
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192
set_option Elab.async false
theorem sig_ok : ∀ k i, sig k i = spec k i := by intro k; cases k with | inl n => fin_cases n <;> decide +kernel | inr n => fin_cases n <;> decide +kernel
#eval samples.size
end E6InstantonComplex.WGPacked.Q
