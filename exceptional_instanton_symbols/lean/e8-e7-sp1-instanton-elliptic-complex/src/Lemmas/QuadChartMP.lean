import Lemmas.QuadChartIndex
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.MP
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def pack (n bits : Nat) (f : Nat → Nat) := (List.range n).foldr (fun i z => (z <<< bits) + f i) 0
def PW : Nat := eval% pack 112 44 wt
def aw (a : Nat) := (PW >>> (44*a)) % 17592186044416
def PG : Nat := eval% pack 136 44 (fun k => gw (Fin.ofNat 136 k))
def ag (g : G) := (PG >>> (44*g.val)) % 17592186044416
def PB : Nat := eval% pack 1021 960 (fun k => genBins[k]?.getD 0)
def bk (k : Nat) := (PB >>> (960*k)) % (2^960)
def acand (s : Nat) := (unpack 100 (bk (s%1021))).filterMap fun c => let a:=c/112; let b:=c%112; if a < b ∧ aw a + aw b = s then some (a,b) else none
def aids (d : Bool) (w : Nat) := (List.finRange 136).flatMap fun g => if ag g ≤ w then ((acand (w-ag g)).filter (fun (a,_) => !d || a != 0)).map fun p => (g,p) else []
private theorem aw_eq : ∀ a : Fin 112, aw a.val = wt a.val := by decide +kernel
private theorem ag_eq : ∀ g : G, ag g = gw g := by decide +kernel
private theorem bk_eq : ∀ k : Fin 1021, bk k.val = bucket k.val := by decide +kernel
lemma acand_eq (s : Nat) : acand s = candidates s := by
  have hk := bk_eq ⟨s%1021,Nat.mod_lt _ (by decide)⟩
  have he : bucket (s%1021) = bucket s := by simp [bucket,slots]
  unfold acand candidates codes; rw [hk,he]; congr 1; funext c; dsimp only
  by_cases hh : c/112 < c%112
  · have hb : c%112 < 112 := Nat.mod_lt _ (by decide)
    rw [aw_eq ⟨c/112,by omega⟩,aw_eq ⟨c%112,hb⟩]
  · simp [hh]
lemma aids_eq (d : Bool) (w : Nat) : aids d w = qids d w := by simp [aids,qids,ag_eq,acand_eq]
def pairCode (p : PairTerm) := 1+p.1+112*p.2.1+12544*(if p.2.2 < 0 then 1 else 0)
def pp (g : G) := (pairs g).foldr (fun p t => t*32768+pairCode p) 0
def PR : Nat := eval% pack 136 960 (fun k => pp (Fin.ofNat 136 k))
def unpackP : Nat → Nat → List PairTerm
| 0, _ => []
| f+1, n => if n=0 then [] else let c := n%32768-1; (c%112,c/112%112,if c ≥ 12544 then -1 else 1)::unpackP f (n/32768)
def ap (g : G) := unpackP 64 ((PR >>> (960*g.val))%(2^960))
theorem ap_eq : ∀ g : G, ap g = pairs g := by decide +kernel
def ar3 (d : Bool) (g : G) (k : Nat) : Sparse.Row := (ap g).filterMap fun (i,j,v) => if d && (i == 0 || k == 0) then none else if k < i then some (add3 k i j,v) else if i < k ∧ k < j then some (add3 i k j,-v) else if j < k then some (add3 i j k,v) else none
def ar4 (d : Bool) (g : G) (a b : Nat) : Sparse.Row := if d && a == 0 then [] else (ar3 d g b).filterMap (insert4 a)
def rows (d : Bool) (w : Nat) := (aids d w).map fun (g,a,b) => ar4 d g a b
lemma same (d : Bool) (w : Nat) : block d w = rows d w := by simp [block,rows,aids_eq,ar4,row4,ar3,row3,ap_eq]
theorem rank_of {d : Bool} {w n fuel : Nat} (h : Sparse.rank? fuel (rows d w) = some n) : Module.finrank ℂ (Sparse.space (quartBlock d w)) = n := by rw [blockEq,same]; exact Sparse.table_rank h
end E8E7Sp1InstantonComplex.Replay.QuartNum.MP
