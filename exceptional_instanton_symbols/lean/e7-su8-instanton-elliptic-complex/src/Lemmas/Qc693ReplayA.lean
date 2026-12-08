import Lemmas.PackedDigitsBuild
import Lemmas.Qc693Matrix
namespace E7Su8InstantonComplex.LowRankCert.Packed
def keyP (u : ℤ) := (u.natAbs ^^^ (u.natAbs-1)).log2 / bits
def coeff (u : ℤ) (k : ℕ) := (u >>> (bits*k)).bmod B
def traceRow (t : T) : ℕ → D → List Op → Plan × T
| 0,_,_ => (⟨[],none⟩,t)
| f+1,(u,w),os =>
  if u=0 then (⟨os.reverse,none⟩,t) else
  let k := keyP u
  match t[k]? with
  | none => (⟨os.reverse,some k⟩,t.insert k (u,w))
  | some (p,q) => let e := coeff u k; let d := coeff p k; let g : ℤ := Int.gcd d e; let o : Op := ⟨k,d/g,-(e/g)⟩; traceRow t f (combine o (u,w) (p,q)) (o::os)
def traces : List D → T → List Plan
| [],_ => []
| u::us,t => let (p,v) := traceRow t 1024 u []; p :: traces us v
end E7Su8InstantonComplex.LowRankCert.Packed
namespace E7Su8InstantonComplex.QcPacked.R693
open LowRankCert LowRankCert.Packed
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option Elab.async false
def ids : Array ℕ := eval% ((mat.flatMap (fun r => r.map Prod.fst)).eraseDups.mergeSort (· ≤ ·)).toArray
def dict : Std.TreeMap ℕ ℕ := ids.toList.zipIdx.foldl (fun t p => t.insert p.1 p.2) ∅
def rekey (r : Row) := r.map (fun (k,v) => (dict[k]!,v))
def inp := mat.map (tag ∘ rekey)
def cs := traces inp ∅
macro "packed_batch " i:num m:ident : command => `(def $m : List (D × Plan) := eval% ((inp.zip cs).drop ($i*100)).take 100)
packed_batch 0 b0
theorem replay0 : (run ∅ b0).map (fun t => t.size) = some 99 := by decide +kernel
end E7Su8InstantonComplex.QcPacked.R693
