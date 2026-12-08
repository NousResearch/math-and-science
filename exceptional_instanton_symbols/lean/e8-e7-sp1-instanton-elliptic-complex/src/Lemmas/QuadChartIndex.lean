import Lemmas.QuarticSectorIds
namespace E8E7Sp1InstantonComplex.Replay.QuartNum
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def slots := 1021
def genBins : Array Nat := Id.run do
  let mut t : Array Nat := Array.replicate slots 0
  for a in [:112] do
    for b in [a+1:112] do
      let k := (wt a + wt b) % slots
      t := t.modify k (fun n => n*16384+(112*a+b+1))
  return t
def indexPT : Array (Array (Array Nat)) := eval% (Array.ofFn fun i : Fin 16 => Array.ofFn fun j : Fin 8 => Array.ofFn fun k : Fin 8 => genBins[64*i.val+8*j.val+k.val]?.getD 0)
def bucket (s : Nat) := let k := s%slots; (((indexPT[k/64]?.getD #[])[k/8%8]?.getD #[])[k%8]?).getD 0
def unpack : Nat → Nat → List Nat
| 0, _ => []
| f+1, n => if n=0 then [] else (n%16384-1)::unpack f (n/16384)
def codes (s : Nat) := unpack 100 (bucket s)
def coverRow (a : Nat) := (List.range 112).all fun b => a≥b || (codes (wt a+wt b)).contains (112*a+b)
private theorem covers : (List.range 112).all coverRow = true := by decide +kernel
lemma cover {a b : Nat} (hab : a<b) (hb : b<112) : 112*a+b ∈ codes (wt a+wt b) := by
  have ha := List.all_eq_true.mp covers a (List.mem_range.mpr (by omega))
  have he := List.all_eq_true.mp ha b (List.mem_range.mpr hb)
  simpa [Nat.not_le_of_lt hab] using he
def candidates (s : Nat) := (codes s).filterMap fun c => let a:=c/112; let b:=c%112; if a < b ∧ wt a + wt b = s then some (a,b) else none
lemma cand_iff (s a b : Nat) : (a,b) ∈ candidates s ↔ a < b ∧ b < 112 ∧ wt a + wt b = s := by
  constructor
  · intro h
    obtain ⟨c,_,he⟩ := List.mem_filterMap.mp h
    dsimp only at he
    split at he
    · rename_i hle
      injection he with hp
      cases hp
      exact ⟨hle.1,Nat.mod_lt _ (by decide),hle.2⟩
    · contradiction
  · rintro ⟨hab,hb,rfl⟩; refine List.mem_filterMap.mpr ⟨112*a+b,cover hab hb,?_⟩
    simp [Nat.mul_add_div (by decide : 0 < 112),Nat.div_eq_of_lt hb,Nat.mod_eq_of_lt hb,hab]
def qids (d : Bool) (w : Nat) := (List.finRange 136).flatMap fun g => if gw g ≤ w then ((candidates (w-gw g)).filter (fun (a,_) => !d || a != 0)).map fun p => (g,p) else []
lemma qiff (d : Bool) (w : Nat) (g : G) (a b : Nat) : (g,a,b) ∈ qids d w ↔ (g,a,b) ∈ quadIds d w := by
  rw [quadIds_iff]; constructor
  · intro h; obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h; split at hj <;> try contradiction
    obtain ⟨p,hp,e⟩ := List.mem_map.mp hj; cases e; obtain ⟨hp,hd⟩ := List.mem_filter.mp hp
    obtain ⟨h1,h2,h3⟩ := (cand_iff _ _ _).mp hp
    exact ⟨h1,h2,by cases d <;> simp_all,by omega⟩
  · rintro ⟨h1,h2,hd,h3⟩; apply List.mem_flatMap.mpr; refine ⟨g,List.mem_finRange _,?_⟩
    rw [if_pos (show gw g ≤ w by omega)]; apply List.mem_map.mpr; refine ⟨(a,b),List.mem_filter.mpr ⟨(cand_iff _ _ _).mpr ⟨h1,h2,by omega⟩,?_⟩,rfl⟩
    cases d <;> simp_all
def block (d : Bool) (w : Nat) := (qids d w).map fun (g,a,b) => row4 d g a b
theorem blockEq (d : Bool) (w : Nat) : Sparse.space (quartBlock d w) = Sparse.space (block d w) := by
  unfold Sparse.space; congr 2; ext r; simp only [Set.mem_ofPred_eq,quartBlock,block,List.mem_map]; constructor <;> rintro ⟨⟨g,a,b⟩,h,rfl⟩
  · exact ⟨(g,a,b),(qiff _ _ _ _ _).mpr h,rfl⟩
  · exact ⟨(g,a,b),(qiff _ _ _ _ _).mp h,rfl⟩
end E8E7Sp1InstantonComplex.Replay.QuartNum
