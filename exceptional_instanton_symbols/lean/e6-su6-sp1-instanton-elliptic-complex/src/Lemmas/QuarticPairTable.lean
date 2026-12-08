import Lemmas.QuarticScreenIndex
namespace E6Su6Sp1InstantonComplex.RankSlice
open RankExterior
inductive PTree where
 | leaf (ns : List ℕ)
 | branch (l r : PTree)
 deriving Lean.ToExpr, Inhabited
def treeOf (data : Array (List MP)) : ℕ → ℕ → PTree
 | 0, i => .leaf ((data[i]!).map (fun x => x.1.val +40*x.2.val))
 | k+1, i => .branch (treeOf data k (2*i)) (treeOf data k (2*i+1))
def lookupT : PTree → ℕ → ℕ → List ℕ
 | .leaf l,_,_ => l
 | .branch l r,k,i => if i < k then lookupT l (k/2) i else lookupT r (k/2) (i-k)
def delT0 := eval% treeOf (coarseMP true) 10 0
def pc (x : MP) := x.1.val +40*x.2.val
def dc (n : ℕ) : MP := (Fin.ofNat 40 n,Fin.ofNat 40 (n/40))
def getCodes (i : ℕ) := lookupT delT0 512 i
def testCover (a c : Fin 40) := (!mpGood true (a,c)) || (getCodes (pt (a,c))).contains (pc (a,c))
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem covers : (List.finRange 40).all (fun a => (List.finRange 40).all (testCover a)) = true := by decide +kernel
private theorem sounds : (List.range 1024).all (fun i => (getCodes i).all (fun n => decide (pt (dc n) = i ∧ mpGood true (dc n) = true))) = true := by decide +kernel
private theorem uniqueCodes : (List.range 1024).all (fun i => decide (((getCodes i).map dc).Nodup)) = true := by decide +kernel
private theorem dc_pc (x : MP) : dc (pc x) = x := by rcases x with ⟨i,j⟩; apply Prod.ext <;> apply Fin.ext <;> simp [dc,pc,Fin.ofNat] <;> omega
private theorem lookup (i : Fin 1024) (x : MP) : x ∈ (getCodes i.val).map dc ↔ pt x = i.val ∧ mpGood true x = true := by
  constructor
  · intro h; obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h; have H := List.all_eq_true.mp sounds i.val (List.mem_range.mpr i.isLt); exact of_decide_eq_true (List.all_eq_true.mp H _ hn)
  · rintro ⟨h,hx⟩; rcases x with ⟨a,c⟩; have H := List.all_eq_true.mp (List.all_eq_true.mp covers a (List.mem_finRange _)) c (List.mem_finRange _)
    simp [testCover,hx] at H; exact List.mem_map.mpr ⟨_,h ▸ H,dc_pc _⟩
def delCols (b : Fin 1024) : List Ix := (List.finRange 38).flatMap (fun g => ((getCodes (residualTag b g).val).map dc).map (fun x => (x.1,x.2,g)))
open private shift_iff from Lemmas.QuarticScreenIndex
theorem del_mem (b : Fin 1024) (p : Ix) : p ∈ delCols b ↔ cg 1024 p = b.val ∧ select true p = true := by
  rcases p with ⟨i,j,g⟩
  simp only [delCols,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨g',i',j',hm,rfl,rfl,rfl⟩; have hx : (i',j') ∈ (getCodes (residualTag b g').val).map dc := List.mem_map.mpr hm
    obtain ⟨hw,hs⟩ := (lookup _ _).mp hx; exact ⟨(shift_iff _ _ _ _).mp hw,hs⟩
  · rintro ⟨hw,hs⟩; exact ⟨g,i,j,List.mem_map.mp ((lookup _ _).mpr ⟨(shift_iff _ _ _ _).mpr hw,hs⟩),rfl,rfl,rfl⟩
theorem del_nodup (b : Fin 1024) : (delCols b).Nodup := by
  apply List.nodup_flatMap.mpr; constructor
  · intro g _; apply List.Nodup.map (fun x y h => by rcases x with ⟨a,c⟩; rcases y with ⟨i,j⟩; simpa using h)
    exact of_decide_eq_true (List.all_eq_true.mp uniqueCodes _ (List.mem_range.mpr (residualTag b g).isLt))
  · apply (List.nodup_finRange 38).imp; intro g h hne; apply List.disjoint_left.mpr; intro p hp hq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp; obtain ⟨y,_,he⟩ := List.mem_map.mp hq; exact hne (congrArg (fun z : Ix => z.2.2) he).symm
theorem del_rank (b : Fin 1024) {n : ℕ} (h : RankCert.rank? 200 (batch true (delCols b)) = some n) : Module.finrank ℂ (piece true (fine b.val)) = n := by rw [screened_piece true b _ (del_mem _)]; exact slice_rank _ _ h
end E6Su6Sp1InstantonComplex.RankSlice
