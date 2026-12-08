import Lemmas.QuarticDeletedChunk
namespace E6Su6Sp1InstantonComplex.RankSlice.DeletedCert
open Lean Elab Command
private def mkNum (n : ℕ) := Syntax.mkNumLit (toString n)
elab "delrange " name:ident start:num len:num size:num total:num : command => do
  let s := start.getNat; let length := len.getNat; let groupSize := size.getNat
  if length == 0 || groupSize == 0 then throwError "positive length and group size required"
  let mut refs := #[]; let mut i := s
  while i < s+length do
    let n := min groupSize (s+length-i)
    let id := mkIdent (name.getId.appendAfter s!"_b{i}")
    let sn := mkNum i; let ln := mkNum n
    elabCommand (← `(delchunk $id $sn $ln)); refs := refs.push (id : TSyntax `term); i := i+n
  while refs.size > 1 do
    let mut xs := #[]; let mut j := 0
    while j < refs.size do
      let a := refs[j]!
      if j+1 < refs.size then
        let b := refs[j+1]!; let t ← `(join $a $b); xs := xs.push t
      else xs := xs.push a
      j := j+2
    refs := xs
  let t := refs[0]!
  elabCommand (← `(theorem $name : claim $start $len $total := $t))
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
delrange edge224 224 32 8 659
end E6Su6Sp1InstantonComplex.RankSlice.DeletedCert
