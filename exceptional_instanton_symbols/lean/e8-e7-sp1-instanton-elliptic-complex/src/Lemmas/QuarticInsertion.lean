import Lemmas.QuarticPacking
import Lemmas.CubicGlobalBridge
namespace E8E7Sp1InstantonComplex.QuarticDictionary
open CubicDictionary
private def mk (s : Fin 4 → U) (v : ℤ) : ZRow (IncTuple 4) := if h : StrictMono s then [(⟨s,h⟩,v)] else []
private lemma ordered4 (a b c d : U) : StrictMono ![a,b,c,d] ↔ a<b ∧ b<c ∧ c<d := by rw [Fin.strictMono_iff_lt_succ]; constructor; intro h; exact ⟨h 0,h 1,h 2⟩; rintro ⟨h₁,h₂,h₃⟩ n; fin_cases n; exact h₁; exact h₂; exact h₃
private lemma monoRow4 (a i j k : U) (hij : i<j) (hjk : j<k) (v : ℤ) : wedgeRow a [(⟨![i,j,k],Fin.strictMono_iff_lt_succ.mpr (by intro n; fin_cases n; exact hij; exact hjk)⟩,v)] = mk ![a,i,j,k] v ++ (mk ![i,a,j,k] (-v) ++ (mk ![i,j,a,k] v ++ mk ![i,j,k,a] (-v))) := by
  simp only [wedgeRow,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change mk (Fin.insertNth 0 (α:=fun _:Fin 4 => U) a ![i,j,k]) ((-1:ℤ)^0*v) ++ (mk (Fin.insertNth 1 a ![i,j,k]) ((-1:ℤ)^1*v) ++ (mk (Fin.insertNth 2 a ![i,j,k]) ((-1:ℤ)^2*v) ++ mk (Fin.insertNth 3 a ![i,j,k]) ((-1:ℤ)^3*v))) = _
  have h0 : Fin.insertNth 0 (α:=fun _:Fin 4 => U) a ![i,j,k] = ![a,i,j,k] := by funext b; fin_cases b <;> rfl
  have h1 : Fin.insertNth 1 (α:=fun _:Fin 4 => U) a ![i,j,k] = ![i,a,j,k] := by funext b; fin_cases b <;> rfl
  have h2 : Fin.insertNth 2 (α:=fun _:Fin 4 => U) a ![i,j,k] = ![i,j,a,k] := by funext b; fin_cases b <;> rfl
  have h3 : Fin.insertNth 3 (α:=fun _:Fin 4 => U) a ![i,j,k] = ![i,j,k,a] := by funext b; fin_cases b <;> rfl
  simp [h0,h1,h2,h3]
private lemma evalmk4 (d : Bool) (a b c k : U) (v : ℤ) : encode (clip4 d (mk ![a,b,c,k] v)) = (if a<b ∧ b<c ∧ c<k ∧ (d=false ∨ a≠0) then [(Replay.add4 a.val b.val c.val k.val,v)] else []) := by
  by_cases h : a<b ∧ b<c ∧ c<k
  · have hs := (ordered4 a b c k).mpr h
    unfold mk; rw [dite_eq_left hs]; cases d <;> by_cases ha : a=0 <;> simp_all [clip4,keep4,encode,key,pack,Fin.tail,Replay.add4]
  · have hs := mt (ordered4 a b c k).mp h
    unfold mk; rw [dite_eq_right hs]; simp [encode,clip4]; tauto
def nextRow (d : Bool) (a : U) (r : Sparse.Row) := if d && a.val == 0 then [] else r.filterMap (Replay.insert4 a.val)
private lemma cases4 (d : Bool) (a i j k : ℕ) (v : ℤ) (hij : i < j) (hjk : j < k) (hk : k < 112) :
  (if a < i ∧ i < j ∧ j < k ∧ (d = false ∨ a ≠ 0) then [(Replay.add4 a i j k,v)] else []) ++ ((if i < a ∧ a < j ∧ j < k ∧ (d = false ∨ i ≠ 0) then [(Replay.add4 i a j k,-v)] else []) ++ ((if i < j ∧ j < a ∧ a < k ∧ (d = false ∨ i ≠ 0) then [(Replay.add4 i j a k,v)] else []) ++ (if i < j ∧ j < k ∧ k < a ∧ (d = false ∨ i ≠ 0) then [(Replay.add4 i j k a,-v)] else []))) = (if (d && a == 0) || (d && i == 0) then [] else (Replay.insert4 a (Replay.add3 i j k,v)).toList) := by
  have h0 : (Replay.add3 i j k)%112=i := by unfold Replay.add3; omega
  have h1 : (Replay.add3 i j k)/112%112=j := by unfold Replay.add3; omega
  have h2 : (Replay.add3 i j k)/(112*112)=k := by unfold Replay.add3; omega
  simp only [Replay.insert4,h0,h1,h2]; cases d <;> simp only [Bool.false_and,Bool.true_and,Bool.false_or,Bool.or_eq_true,beq_iff_eq,Bool.false_eq_true,Bool.true_eq_false,false_or,true_or,and_true,ite_false] <;> split_ifs <;> first | rfl | (exfalso; omega)
theorem single4 (d : Bool) (a : U) (p : IncTuple 3 × ℤ) : encode (clip4 d (wedgeRow a [p])) = nextRow d a (encode (clip d [p])) := by
  obtain ⟨t,v⟩ := p; let i := t.val 0; let j := t.val 1; let k := t.val 2
  have hij : i < j := t.property (by decide : (0 : Fin 3)<1)
  have hjk : j < k := t.property (by decide : (1 : Fin 3)<2)
  have he : t = (⟨![i,j,k],Fin.strictMono_iff_lt_succ.mpr (by intro n; fin_cases n; exact hij; exact hjk)⟩ : IncTuple 3) := by apply Subtype.ext; funext b; fin_cases b <;> rfl
  have eadd (xs ys : ZRow (IncTuple 4)) : encode (clip4 d (xs++ys)) = encode (clip4 d xs) ++ encode (clip4 d ys) := by simp [encode,clip4]
  rw [he,monoRow4 a i j k hij hjk v,eadd,eadd,eadd,evalmk4,evalmk4,evalmk4,evalmk4]
  have AA : a.val = 0 ↔ a=0 := by change a.val=(0:U).val ↔ _; exact Fin.val_inj
  have II : i.val = 0 ↔ i=0 := by change i.val=(0:U).val ↔ _; exact Fin.val_inj
  have H := cases4 d a.val i.val j.val k.val v hij hjk k.isLt
  simp only [not_congr AA,not_congr II,Fin.val_fin_lt] at H
  rw [H]
  have hk : key (⟨![i,j,k],Fin.strictMono_iff_lt_succ.mpr (by intro n; fin_cases n; exact hij; exact hjk)⟩ : IncTuple 3) = Replay.add3 i.val j.val k.val := by simp [key,pack,Fin.tail,Replay.add3]
  cases d <;> by_cases ha : a=0 <;> by_cases hi : i=0 <;> simp [nextRow,encode,clip,keep,ha,hi,hk,AA,II] <;> cases h : Replay.insert4 a.val (Replay.add3 i.val j.val k.val,v) <;> simp_all [Replay.add3]
end E8E7Sp1InstantonComplex.QuarticDictionary
