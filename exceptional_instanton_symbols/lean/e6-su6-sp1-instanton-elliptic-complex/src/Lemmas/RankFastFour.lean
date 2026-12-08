import Lemmas.RankFastThree
namespace E6Su6Sp1InstantonComplex.RankFast
open RankExterior RankBridge
def insert4 (i : U) (s : Fin 4) (q : ℕ × ℤ) : RankCert.Row :=
  let a:=q.1 % 40; let b:=q.1 / 40 % 40; let c:=q.1 / 1600; let v:=q.2; let j:=i.val
  if s=0 then (if j < a then [(j+40*(a+40*(b+40*c)),v)] else []) else if s=1 then (if a < j ∧ j < b then [(a+40*(j+40*(b+40*c)),-v)] else []) else if s=2 then (if b < j ∧ j < c then [(a+40*(b+40*(j+40*c)),v)] else []) else (if c < j then [(a+40*(b+40*(c+40*j)),-v)] else [])
def pre4 (i : U) (qs : RankCert.Row) := (List.ofFn (fun s : Fin 4 => qs.flatMap (insert4 i s))).flatten
def fast4 (p : Ix) := pre4 p.1 (fast3 p.2)
private def at4 (i : U) (s : Fin 4) (p : IncTuple 3 × ℤ) : Row (IncTuple 4) := let f := s.insertNth (α:=fun _ => U) i p.1.val; if h : StrictMono f then [(⟨f,h⟩,(-1:ℤ)^s.val*p.2)] else []
private lemma mono4 (f : Fin 4 → U) : StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 ∧ f 2 < f 3 := by
  rw [Fin.strictMono_iff_lt_succ]; constructor; exact fun h => ⟨h 0,h 1,h 2⟩; rintro ⟨h0,h1,h2⟩ i; fin_cases i <;> assumption
private lemma at4eq (i : U) (s : Fin 4) (p : IncTuple 3 × ℤ) : encode (at4 i s p) = insert4 i s (key p.1,p.2) := by
  have hab := p.1.property (by decide : (0 : Fin 3)<1); have hbc := p.1.property (by decide : (1 : Fin 3)<2)
  have ke : key p.1 = (p.1.val 0).val+40*((p.1.val 1).val+40*(p.1.val 2).val) := by simp [key,pack,Fin.tail]
  have ha := (p.1.val 0).isLt; have hb := (p.1.val 1).isLt
  have da : key p.1%40 = (p.1.val 0).val := by rw [ke]; omega
  have db : key p.1/40%40 = (p.1.val 1).val := by rw [ke]; omega
  have dc : key p.1/1600 = (p.1.val 2).val := by rw [ke]; omega
  unfold at4; dsimp only
  fin_cases s
  · have H : StrictMono ((0 : Fin 4).insertNth (α:=fun _ => U) i p.1.val) ↔ i < p.1.val 0 := by rw [mono4]; change i < p.1.val 0 ∧ p.1.val 0 < p.1.val 1 ∧ p.1.val 1 < p.1.val 2 ↔ _; simp [hab,hbc]
    split <;> rename_i hh
    · have h:=H.mp hh; simp only [insert4,da,db,dc]; simp [encode,key,pack,Fin.tail,←Fin.lt_def,h] <;> rfl
    · have h:=mt H.mpr hh; simp only [insert4,da,db,dc]; simp [encode,←Fin.lt_def,h]
  · have H : StrictMono ((1 : Fin 4).insertNth (α:=fun _ => U) i p.1.val) ↔ p.1.val 0 < i ∧ i < p.1.val 1 := by rw [mono4]; change p.1.val 0 < i ∧ i < p.1.val 1 ∧ p.1.val 1 < p.1.val 2 ↔ _; simp [hbc]
    split <;> rename_i hh
    · have h:=H.mp hh; simp only [insert4,da,db,dc]; simp [encode,key,pack,Fin.tail,←Fin.lt_def,h] <;> rfl
    · have h:=mt H.mpr hh; simp only [insert4,da,db,dc]; simp [encode,←Fin.lt_def,h]
  · have H : StrictMono ((2 : Fin 4).insertNth (α:=fun _ => U) i p.1.val) ↔ p.1.val 1 < i ∧ i < p.1.val 2 := by rw [mono4]; change p.1.val 0 < p.1.val 1 ∧ p.1.val 1 < i ∧ i < p.1.val 2 ↔ _; simp [hab]
    split <;> rename_i hh
    · have h:=H.mp hh; simp only [insert4,da,db,dc]; simp [encode,key,pack,Fin.tail,←Fin.lt_def,h] <;> rfl
    · have h:=mt H.mpr hh; simp only [insert4,da,db,dc]; simp [encode,←Fin.lt_def,h]
  · have H : StrictMono ((3 : Fin 4).insertNth (α:=fun _ => U) i p.1.val) ↔ p.1.val 2 < i := by rw [mono4]; change p.1.val 0 < p.1.val 1 ∧ p.1.val 1 < p.1.val 2 ∧ p.1.val 2 < i ↔ _; simp [hab,hbc]
    split <;> rename_i hh
    · have h:=H.mp hh; simp only [insert4,da,db,dc]; simp [encode,←Fin.lt_def,h,key,pack,Fin.tail] <;> rfl
    · have h:=mt H.mpr hh; simp only [insert4,da,db,dc]; simp [encode,←Fin.lt_def,h]
theorem fast4_eq (p : Ix) : fast4 p = encode (row4 p) := by
  unfold fast4 pre4; rw [fast3_eq]
  change _ = encode ((List.ofFn (fun s => (row3 p.2).flatMap (at4 p.1 s))).flatten)
  simp only [encode,List.map_flatten,List.map_ofFn,Function.comp_def,List.map_flatMap,List.flatMap_map]
  congr 1; apply congrArg List.ofFn; funext s; congr 1; funext q; exact (at4eq _ _ _).symm
end E6Su6Sp1InstantonComplex.RankFast
