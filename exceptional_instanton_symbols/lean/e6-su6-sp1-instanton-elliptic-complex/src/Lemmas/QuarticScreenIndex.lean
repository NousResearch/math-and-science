import Lemmas.QuarticScreen
namespace E6Su6Sp1InstantonComplex.RankSlice
open RankExterior
open private letterW_ok from Lemmas.QuarticExactWeight
open private genW from Lemmas.RankQuarticBlocks
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev MP := U × U
def mpGood (d : Bool) (x : MP) := select d (x.1,x.2,0)
def mps (d : Bool) : List MP := ((List.finRange 40) ×ˢ (List.finRange 40)).filter (mpGood d)
def pt (x : MP) := ((letterW[x.1.val]! + letterW[x.2.val]!) % (1024:ℤ)).toNat
private def scatter {α : Type} (n : ℕ) (tag : α → ℕ) : List α → Array (List α)
  | [] => Array.replicate n []
  | x::xs => (scatter n tag xs).modify (tag x) (x::·)
private theorem scatter_size {α : Type} (n : ℕ) (tag : α → ℕ) (l : List α) : (scatter n tag l).size = n := by induction l <;> simp_all [scatter]
private theorem scatter_slot {α : Type} (n : ℕ) (tag : α → ℕ) (l : List α) (i : Fin n) : (scatter n tag l)[i.val]! = l.filter (fun x => decide (tag x = i.val)) := by
  have hw (xs : List α) : i.val < (scatter n tag xs).size := by rw [scatter_size]; exact i.isLt
  induction l with
  | nil => rw [getElem!_pos (scatter n tag []) i.val (hw [])]; exact Array.getElem_replicate _
  | cons x xs ih =>
    rw [getElem!_pos (scatter n tag (x::xs)) i.val (hw _)]
    simp only [scatter,Array.getElem_modify,List.filter_cons]
    rw [getElem!_pos (scatter n tag xs) i.val (hw xs)] at ih
    by_cases h : tag x=i.val <;> simp [h,ih]
def signedShift : Array ℤ := eval% Array.ofFn genW
private theorem shift_cert : ∀ g : G, signedShift[g.val]! = genW g := by decide +kernel
def residualTag (b : Fin 1024) (g : G) : Fin 1024 := ⟨(((b.val:ℤ) - signedShift[g.val]!) % 1024).toNat,by omega⟩
def coarseMP (d : Bool) := scatter 1024 pt (mps d)
def pairBucket (d : Bool) (b : Fin 1024) (g : G) := (coarseMP d)[(residualTag b g).val]!
def screenCols (d : Bool) (b : Fin 1024) : List Ix := (List.finRange 38).flatMap (fun g => (pairBucket d b g).map (fun x => (x.1,x.2,g)))
private theorem lookup (d : Bool) (i : Fin 1024) (x : MP) : x ∈ (coarseMP d)[i.val]! ↔ pt x = i.val ∧ mpGood d x = true := by
  rcases x with ⟨a,c⟩; rw [coarseMP,scatter_slot]; simp [mps,and_comm]
private theorem shift_iff (b : Fin 1024) (i j : U) (g : G) : pt (i,j) = (residualTag b g).val ↔ cg 1024 (i,j,g) = b.val := by
  simp only [pt,residualTag,letterW_ok,shift_cert,cg,colW]
  change ((wt i+wt j)%1024).toNat = (((b.val:ℤ)-genW g)%1024).toNat ↔ ((wt i+(wt j+genW g))%1024).toNat = b.val
  have hb := b.isLt; omega
theorem screen_mem (d : Bool) (b : Fin 1024) (p : Ix) : p ∈ screenCols d b ↔ cg 1024 p = b.val ∧ select d p = true := by
  rcases p with ⟨i,j,g⟩
  simp only [screenCols,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,Prod.exists,Prod.mk.injEq,Prod.fst,Prod.snd]
  constructor
  · rintro ⟨g',i',j',hm,rfl,rfl,rfl⟩; obtain ⟨hw,hs⟩ := (lookup _ _ _).mp hm; exact ⟨(shift_iff _ _ _ _).mp hw,hs⟩
  · rintro ⟨hw,hs⟩; exact ⟨g,i,j,(lookup _ _ _).mpr ⟨(shift_iff _ _ _ _).mpr hw,hs⟩,rfl,rfl,rfl⟩
theorem screen_nodup (d : Bool) (b : Fin 1024) : (screenCols d b).Nodup := by
  apply List.nodup_flatMap.mpr; constructor
  · intro g _; apply List.Nodup.map (fun x y h => by rcases x with ⟨a,c⟩; rcases y with ⟨i,j⟩; simpa using h)
    unfold pairBucket coarseMP; rw [scatter_slot]; exact List.Nodup.filter _ (List.Nodup.filter _ ((List.nodup_finRange 40).product (List.nodup_finRange 40)))
  · apply (List.nodup_finRange 38).imp; intro g h hne; apply List.disjoint_left.mpr; intro p hp hq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp; obtain ⟨y,_,he⟩ := List.mem_map.mp hq; exact hne (congrArg (fun z : Ix => z.2.2) he).symm
theorem screen_rank (d : Bool) (b : Fin 1024) {n : ℕ} (h : RankCert.rank? 200 (batch d (screenCols d b)) = some n) : Module.finrank ℂ (piece d (fine b.val)) = n := by rw [screened_piece d b _ (screen_mem _ _)]; exact slice_rank _ _ h
end E6Su6Sp1InstantonComplex.RankSlice
