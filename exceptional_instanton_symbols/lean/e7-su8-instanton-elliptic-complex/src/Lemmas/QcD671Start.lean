import Lemmas.Qc693ReplayA
import Lemmas.QcRekeyRank
namespace E7Su8InstantonComplex.QcPacked.Del671
open LowRankCert LowRankCert.Packed
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option Elab.async false
def clipRow := CubicCert.clipCode
def smallRow (r : Row) := R693.rekey (clipRow r)
def inp := R693.mat.map (tag ∘ smallRow)
def cs := traces inp ∅
def nkeys := R693.ids.size
def widen (r : Row) := changeKeys (fun j => R693.ids[j]?.getD 0) r
macro "del671_part " i:num m:ident s:ident b:ident hw:ident hk:ident ht:ident : command => `(section
  def $s : List Row := eval% (List.map smallRow $m)
  def $b : List (D × Plan) := eval% (((inp.zip cs).drop ($i*100)).take 100)
  theorem $hw : List.map widen $s = List.map clipRow $m := by decide +kernel
  theorem $hk : List.all $s (fun r => r.all (fun p => p.1 < nkeys)) = true := by decide +kernel
  theorem $ht : List.map tag $s = List.map Prod.fst $b := by decide +kernel
  end)
open R693 (p0)
del671_part 0 p0 s0 b0 w0 k0 t0
end E7Su8InstantonComplex.QcPacked.Del671
