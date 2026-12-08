import Lemmas.RankQuarticBlocks
namespace E6Su6Sp1InstantonComplex.RankSlice
open RankExterior RankBridge RankFast
def slotTab : Array (List U) := eval% Array.ofFn (fun b : Fin 64 => (List.finRange 40).filter (fun i => decide (wt i % 64 = b.val)))
def slots (b : Fin 64) := slotTab[b.val]!
private lemma slotSpec : ∀ (i : U) (b : Fin 64), i ∈ slots b ↔ wt i % 64 = b.val := by decide +kernel
def offset (p : U × G) : ℤ := colW (0,p) - wt 0
private lemma splitCol (p : Ix) : colW p = wt p.1 + offset p.2 := by simp [offset,colW]
def offsets : Array (Array ℤ) := eval% Array.ofFn (fun g : G => Array.ofFn (fun j : U => offset (j,g)))
def off (p : U × G) := (offsets[p.2.val]!)[p.1.val]!
private lemma offEq : ∀ p : U × G, off p = offset p := by decide +kernel
def diff (b : Fin 64) (p : U × G) : Fin 64 := Fin.ofNat 64 (((b.val:ℤ) - off p)%64).toNat
private lemma diff_spec (b : Fin 64) (p : U × G) : ((diff b p).val : ℤ) = ((b.val:ℤ)-off p)%64 := by
  change (↑((((b.val:ℤ)-off p)%64).toNat%64) : ℤ) = _; omega
def group (b : Fin 64) : List Ix := ids3.flatMap (fun p => (slots (diff b p)).map (fun i => (i,p)))
private lemma group_iff (b : Fin 64) (p : Ix) : p ∈ group b ↔ cg 64 p=b.val := by
  rcases p with ⟨i,j,g⟩
  unfold group; simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq,Prod.exists]; constructor
  · rintro ⟨j',g',_,i',hi,rfl,rfl,rfl⟩
    have he := (slotSpec _ _).mp hi; rw [diff_spec,offEq] at he
    unfold cg; change (colW _ % 64).toNat = _; rw [splitCol]; simp only [Prod.fst,Prod.snd]; have hb:=b.isLt; omega
  · intro h; refine ⟨j,g,by simp [ids3],i,?_,rfl,rfl,rfl⟩
    apply (slotSpec _ _).mpr; rw [diff_spec,offEq]; change (colW _ % 64).toNat=b.val at h; rw [splitCol] at h; simp only [Prod.fst,Prod.snd] at h; omega
private lemma piece_eq (d : Bool) (b : Fin 64) : piece d (slice 64 b.val) = piece d (group b) := by
  have he : subspace (slice 64 b.val)=subspace (group b) := by
    unfold subspace; congr 2; ext p; simp only [Set.mem_ofPred_eq,group_iff,slice,List.mem_filter,decide_eq_true_eq]
    have H : p ∈ ids4 := by rcases p with ⟨i,j,g⟩; simp [ids4]
    simp [H,cg]
  simp [piece,he]
theorem residue_rank (d : Bool) (b : Fin 64) {n : ℕ} (h : RankCert.rank? 200 (batch d (group b)) = some n) : Module.finrank ℂ (piece d (slice 64 b.val)) = n := by rw [piece_eq]; exact slice_rank d (group b) h
end E6Su6Sp1InstantonComplex.RankSlice
