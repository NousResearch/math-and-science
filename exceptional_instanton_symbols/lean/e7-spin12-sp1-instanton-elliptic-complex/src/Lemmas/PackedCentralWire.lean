import Lemmas.PackedCentralIndex
namespace E7Spin12Sp1InstantonComplex.PackedFour.Cert
open RankCert
inductive Trie where | leaf (n : ℕ) | node (mid : ℕ) (l r : Trie)
  deriving Inhabited
def mkTrie : ℕ → List (ℕ × ℕ) → Trie
  | 0,l => .leaf (l.headD (0,0)).2
  | f+1,l => if l.length ≤ 1 then .leaf (l.headD (0,0)).2 else let n := l.length/2; .node (l[n]!.1) (mkTrie f (l.take n)) (mkTrie f (l.drop n))
def seek (k : ℕ) : Trie → ℕ | .leaf n => n | .node mid l r => if k < mid then seek k l else seek k r
private def keys := (((centralSrc.map (fast false)).flatten.map Prod.fst).mergeSort.eraseDups)
open Lean in
private def trieExpr : Trie → Expr | .leaf n => mkApp (mkConst ``Trie.leaf) (mkNatLit n) | .node m l r => mkApp3 (mkConst ``Trie.node) (mkNatLit m) (trieExpr l) (trieExpr r)
instance : Lean.ToExpr Trie where toTypeExpr := Lean.mkConst ``Trie; toExpr := trieExpr
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option compiler.extract_closed false
private def subT (d : Bool) (i : ℕ) := let xs := (keys.zipIdx.drop (182*i)).take 182; mkTrie 9 (if d then xs.map (fun p => (p.2,p.1)) else xs)
macro "makeTries" : command => do
  let mut cs := #[]
  for d in [false,true] do
    for i in [:8] do
      let n := Lean.mkIdent (Lean.Name.mkSimple ("trie" ++ toString d ++ toString i)); let v := Lean.quote i; let b := Lean.quote d
      cs := cs.push (← `(command| private def $n : Trie := eval% subT $b $v))
  return ⟨Lean.mkNullNode cs⟩
makeTries
private def triePack (d : Bool) := if d then #[trietrue0,trietrue1,trietrue2,trietrue3,trietrue4,trietrue5,trietrue6,trietrue7] else #[triefalse0,triefalse1,triefalse2,triefalse3,triefalse4,triefalse5,triefalse6,triefalse7]
private def heads : List ℕ := eval% (List.range 8).map (fun i => keys[182*i]!)
private def fwd (k : ℕ) := let j := (heads.filter (· ≤ k)).length-1; seek k ((triePack false)[j]!)
private def back (j : ℕ) := seek j ((triePack true)[j/182]!)
def index (k : ℕ) := let j := fwd k; if j<1456 ∧ back j = k then j else 1500+k
theorem index_inj : Function.Injective index := by
  intro a b h; unfold index at h; dsimp only at h; split at h <;> rename_i ha <;> split at h <;> rename_i hb
  · rw [h] at ha; exact ha.2.symm.trans hb.2
  · omega
  · omega
  · omega
def wire : Row → Code | [] => (0,0) | (k,v)::r => let s := wire r; (v*(Int.ofNat (1 <<< (40*index k)))+s.1,abs v+s.2)
lemma wire_eq (r : Row) : wire r = code index r := by
  induction r with
  | nil => rfl
  | cons p r ih => obtain ⟨k,v⟩ := p; simp [wire,code,ih,Nat.shiftLeft_eq,pow_mul,base]
end E7Spin12Sp1InstantonComplex.PackedFour.Cert
