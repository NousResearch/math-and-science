import Lemmas.QuarticScreen
namespace E6Su6Sp1InstantonComplex.FullIndex
open RankSlice RankExterior
open private letterW_ok from Lemmas.QuarticExactWeight
open private genW from Lemmas.RankQuarticBlocks
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private def ltTag (p : U × U) := ((letterW[p.1.val]!+letterW[p.2.val]!)%1024).toNat
private def pairList := ((List.finRange 40) ×ˢ (List.finRange 40)).filter fun p => decide (p.1<p.2)
private def mapSet (t : Std.TreeMap ℕ (List ℕ)) (p : U × U) := t.insert (ltTag p) ((p.1.val+40*p.2.val)::t.getD (ltTag p) [])
private def source := pairList.foldl mapSet ∅
private def pieces := eval% (Array.ofFn (fun b : Fin 32 => Array.ofFn (fun c : Fin 32 => source.getD (32*b.val+c.val) [])))
private def slot (k : ℕ) := (pieces[k/32]!)[k%32]!
private def pairDec (n : ℕ) : U × U := (Fin.ofNat 40 n,Fin.ofNat 40 (n/40))
private def pairCode (i j : U) := i.val+40*j.val
private theorem leftChk : ∀ i j : U, i<j → pairCode i j ∈ slot (ltTag (i,j)) := by decide +kernel
private theorem rightChk : ∀ c b : Fin 32, (slot (32*c.val+b.val)).all (fun n => decide (ltTag (pairDec n) = 32*c.val+b.val ∧ (pairDec n).1 < (pairDec n).2)) = true := by decide +kernel
private theorem codePair (i j : U) : pairDec (pairCode i j) = (i,j) := by apply Prod.ext <;> apply Fin.ext <;> simp [pairDec,pairCode,Fin.ofNat]; omega
private theorem lookup (k : Fin 1024) (i j : U) : (i,j) ∈ (slot k.val).map pairDec ↔ ltTag (i,j) = k.val ∧ i<j := by
  constructor
  · intro hm; obtain ⟨n,hn,he⟩ := List.mem_map.mp hm
    let a : Fin 32 := ⟨k.val/32,by omega⟩; let b : Fin 32 := ⟨k.val%32,by omega⟩
    have ek : 32*a.val+b.val=k.val := by dsimp [a,b]; omega
    have H := rightChk a b; rw [ek] at H; simpa only [he] using of_decide_eq_true (List.all_eq_true.mp H _ hn)
  · rintro ⟨h,hh⟩; exact List.mem_map.mpr ⟨pairCode i j,h ▸ leftChk i j hh,codePair i j⟩
private def ws := eval% Array.ofFn genW
private theorem ws_ok : ∀ g : G, ws[g.val]! = genW g := by decide +kernel
private def which (b : Fin 1024) (g : G) : Fin 1024 := ⟨(((b.val:ℤ)-ws[g.val]!) % 1024).toNat,by omega⟩
def inds (b : Fin 1024) : List Ix := (List.finRange 38).flatMap (fun g => ((slot (which b g).val).map pairDec).map fun x => (x.1,x.2,g))
private theorem tag_iff (b : Fin 1024) (i j : U) (g : G) : ltTag (i,j) = (which b g).val ↔ cg 1024 (i,j,g) = b.val := by
  simp only [ltTag,which,cg,colW,letterW_ok,ws_ok]; change ((wt i+wt j)%1024).toNat = (((b.val:ℤ)-genW g)%1024).toNat ↔ ((wt i+(wt j+genW g))%1024).toNat = b.val; have hb := b.isLt; omega
private theorem inds_mem (b : Fin 1024) (p : Ix) : p ∈ inds b ↔ cg 1024 p = b.val ∧ select false p = true := by
  rcases p with ⟨i,j,g⟩; simp only [inds,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨g',i',j',x,rfl,rfl,rfl⟩; obtain ⟨hw,hs⟩ := (lookup _ _ _).mp (List.mem_map.mpr x); exact ⟨(tag_iff _ _ _ _).mp hw,by simpa [select] using hs⟩
  · rintro ⟨hw,hs⟩; exact ⟨g,i,j,List.mem_map.mp ((lookup _ _ _).mpr ⟨(tag_iff _ _ _ _).mpr hw,by simpa [select] using hs⟩),rfl,rfl,rfl⟩
theorem inds_rank (b : Fin 1024) {n : ℕ} (h : RankCert.rank? 200 (batch false (inds b)) = some n) : Module.finrank ℂ (piece false (fine b.val)) = n := by rw [screened_piece false b _ (inds_mem b)]; exact slice_rank _ _ h
end E6Su6Sp1InstantonComplex.FullIndex
