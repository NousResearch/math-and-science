import Lemmas.CubicAtoms
namespace E8E7Sp1InstantonComplex.CubicDictionary
private def mk (s : Fin 3 → U) (v : ℤ) : ZRow (IncTuple 3) := if h : StrictMono s then [(⟨s,h⟩,v)] else []
private lemma ordered (a b c : U) : StrictMono ![a,b,c] ↔ a<b ∧ b<c := by rw [Fin.strictMono_iff_lt_succ]; constructor; intro h; exact ⟨h 0,h 1⟩; rintro ⟨h₁,h₂⟩ n; fin_cases n; exact h₁; exact h₂
private lemma monoRow (a i j : U) (hij : i<j) (v : ℤ) : wedgeRow a [(twoTuple i j hij,v)] = mk ![a,i,j] v ++ (mk ![i,a,j] (-v) ++ mk ![i,j,a] v) := by
  simp only [wedgeRow,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change mk (Fin.insertNth 0 (α:=fun _ : Fin 3 => U) a ![i,j]) ((-1:ℤ)^0*v) ++ (mk (Fin.insertNth 1 a ![i,j]) ((-1:ℤ)^1*v) ++ mk (Fin.insertNth 2 a ![i,j]) ((-1:ℤ)^2*v)) = _
  have h0 : Fin.insertNth 0 (α:=fun _ : Fin 3 => U) a ![i,j] = ![a,i,j] := by funext b; fin_cases b <;> rfl
  have h1 : Fin.insertNth 1 (α:=fun _ : Fin 3 => U) a ![i,j] = ![i,a,j] := by funext b; fin_cases b <;> rfl
  have h2 : Fin.insertNth 2 (α:=fun _ : Fin 3 => U) a ![i,j] = ![i,j,a] := by funext b; fin_cases b <;> rfl
  simp [h0,h1,h2]
def ins (d : Bool) (a : U) : Replay.PairTerm → Option (Nat × ℤ) := fun (i,j,v) => if d && (i == 0 || a.val == 0) then none else if a.val < i then some (Replay.add3 a.val i j,v) else if i < a.val ∧ a.val < j then some (Replay.add3 i a.val j,-v) else if j < a.val then some (Replay.add3 i j a.val,v) else none
private lemma evalmk (d : Bool) (a b c : U) (v : ℤ) : encode (clip d (mk ![a,b,c] v)) = (if a<b ∧ b<c ∧ (d=false ∨ a≠0) then [(Replay.add3 a.val b.val c.val,v)] else []) := by
  by_cases h : a<b ∧ b<c
  · have hs := (ordered a b c).mpr h
    unfold mk; rw [dite_eq_left hs]; cases d <;> by_cases ha : a=0 <;> simp_all [clip,keep,encode,key,pack,Fin.tail,Replay.add3]
  · have hs := mt (ordered a b c).mp h
    unfold mk; rw [dite_eq_right hs]; simp [encode,clip]; tauto
private theorem casesNat (a i j : ℕ) (v : ℤ) (hij : i < j) (d : Bool) : (if a < i ∧ i < j ∧ (d=false ∨ a≠0) then [(Replay.add3 a i j,v)] else []) ++ ((if i < a ∧ a < j ∧ (d=false ∨ i≠0) then [(Replay.add3 i a j,-v)] else []) ++ (if i < j ∧ j < a ∧ (d=false ∨ i≠0) then [(Replay.add3 i j a,v)] else [])) = (if d && (i == 0 || a == 0) then none else if a < i then some (Replay.add3 a i j,v) else if i < a ∧ a < j then some (Replay.add3 i a j,-v) else if j < a then some (Replay.add3 i j a,v) else none).toList := by
  cases d <;> simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,Bool.true_eq_false,false_or,true_or,and_true,ite_false,Bool.or_eq_true,beq_iff_eq] <;> split_ifs <;> first | rfl | (exfalso; omega)
private lemma single (d : Bool) (a : U) (p : IncTuple 2 × ℤ) : encode (clip d (wedgeRow a [p])) = (ins d a (atom p)).toList := by
  obtain ⟨t,v⟩ := p; let i := t.val 0; let j := t.val 1
  have hij : i < j := t.property (by decide : (0 : Fin 2)<1)
  have he : t = twoTuple i j hij := by apply Subtype.ext; funext b; fin_cases b <;> rfl
  have eadd (xs ys : ZRow (IncTuple 3)) : encode (clip d (xs++ys)) = encode (clip d xs) ++ encode (clip d ys) := by simp [encode,clip]
  rw [he,monoRow,eadd,eadd,evalmk,evalmk,evalmk]
  change _ = (ins d a (i.val,j.val,v)).toList
  have ha0 : a.val = 0 ↔ a=0 := by change a.val=(0:U).val ↔ _; exact Fin.val_inj
  have hi0 : i.val = 0 ↔ i=0 := by change i.val=(0:U).val ↔ _; exact Fin.val_inj
  simpa only [not_congr ha0,not_congr hi0,Fin.val_fin_lt,ins] using casesNat a.val i.val j.val v hij d
private lemma wedge_cons (a : U) (p : IncTuple 2 × ℤ) (ps : ZRow (IncTuple 2)) : (wedgeRow a (p::ps)).Perm (wedgeRow a [p] ++ wedgeRow a ps) := by
  rw [←Multiset.coe_eq_coe]; simp only [wedgeRow,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,←Multiset.coe_add]; ac_rfl
private theorem fast (d : Bool) (a : U) (ps : ZRow (IncTuple 2)) : (encode (clip d (wedgeRow a ps))).Perm ((ps.map atom).filterMap (ins d a)) := by
  induction ps with
  | nil => simp [wedgeRow,List.ofFn_succ,clip,encode]
  | cons p ps ih =>
    have hp := ((wedge_cons a p ps).filter (fun (q : IncTuple 3 × ℤ) => keep d q.1)).map (fun q : IncTuple 3 × ℤ => (key q.1,q.2))
    apply hp.trans
    change (encode (clip d (wedgeRow a [p] ++ wedgeRow a ps))).Perm _
    rw [show ∀ x y : ZRow (IncTuple 3), encode (clip d (x++y)) = encode (clip d x) ++ encode (clip d y) by simp [encode,clip],single]; cases h : ins d a (atom p) <;> simp_all
theorem row3_perm (d : Bool) (e : Bool) (p : P e) (h : Replay.pairs (RankRows.gen e p.2) = Replay.pairsSpec (RankRows.gen e p.2)) : (encode (raw e d p)).Perm (Replay.row3 d (RankRows.gen e p.2) p.1.val) := by
  unfold Replay.row3; rw [h,←pairsSpec_atom]; exact fast d p.1 _
end E8E7Sp1InstantonComplex.CubicDictionary
