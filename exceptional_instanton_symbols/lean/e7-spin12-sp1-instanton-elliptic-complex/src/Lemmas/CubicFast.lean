import Lemmas.CubicPairData
import Lemmas.CubicCompression
namespace E7Spin12Sp1InstantonComplex.CubicCert
def insert3 (i : U) (s : Fin 3) (q : PairEntry) : RankCert.Row :=
  let a:=q.1.1; let b:=q.1.2; let v:=q.2
  if s=0 then (if i < a then [(i.val+64*(a.val+64*b.val),v)] else []) else if s=1 then (if a < i ∧ i < b then [(a.val+64*(i.val+64*b.val),-v)] else []) else (if b < i then [(a.val+64*(b.val+64*i.val),v)] else [])
def pre3 (i : U) (qs : List PairEntry) : RankCert.Row := (List.ofFn (fun s : Fin 3 => qs.flatMap (insert3 i s))).flatten
def fast3 (p : U × G) := pre3 p.1 (pairs p.2)
private def at3 (i : U) (s : Fin 3) (p : IncTuple 2 × ℤ) : Row (IncTuple 3) := let f := s.insertNth (α:=fun _ => U) i p.1.val; if h : StrictMono f then [(⟨f,h⟩,(-1:ℤ)^s.val*p.2)] else []
private lemma mono3 (f : Fin 3 → U) : StrictMono f ↔ f 0 < f 1 ∧ f 1 < f 2 := by rw [Fin.strictMono_iff_lt_succ]; constructor; exact fun h => ⟨h 0,h 1⟩; rintro ⟨h0,h1⟩ i; fin_cases i <;> assumption
private lemma at3eq (i : U) (s : Fin 3) (p : IncTuple 2 × ℤ) : encode (at3 i s p) = insert3 i s (atom p) := by
  have hab := p.1.property (by decide : (0 : Fin 2)<1)
  unfold at3; dsimp only
  fin_cases s
  · have H : StrictMono ((0 : Fin 3).insertNth (α:=fun _ => U) i p.1.val) ↔ i < p.1.val 0 := by rw [mono3]; change i < p.1.val 0 ∧ p.1.val 0 < p.1.val 1 ↔ _; simp [hab]
    split <;> rename_i hh
    · have h:=H.mp hh; simp [encode,insert3,atom,h,key,pack,Fin.tail] <;> rfl
    · have h:=mt H.mpr hh; simp [encode,insert3,atom,h]
  · have H : StrictMono ((1 : Fin 3).insertNth (α:=fun _ => U) i p.1.val) ↔ p.1.val 0 < i ∧ i < p.1.val 1 := by rw [mono3]; rfl
    split <;> rename_i hh
    · have h:=H.mp hh; simp [encode,insert3,atom,h,key,pack,Fin.tail] <;> rfl
    · have h:=mt H.mpr hh; simp [encode,insert3,atom,h]
  · have H : StrictMono ((2 : Fin 3).insertNth (α:=fun _ => U) i p.1.val) ↔ p.1.val 1 < i := by rw [mono3]; change p.1.val 0 < p.1.val 1 ∧ p.1.val 1 < i ↔ _; simp [hab]
    split <;> rename_i hh
    · have h:=H.mp hh; simp [encode,insert3,atom,h,key,pack,Fin.tail] <;> rfl
    · have h:=mt H.mpr hh; simp [encode,insert3,atom,h]
theorem fast3_of (p : U × G) (hp : pairs p.2 = (row2 p.2).map atom) : fast3 p = encode (row3 p) := by
  unfold fast3 pre3; rw [hp]
  change _ = encode ((List.ofFn (fun s => (row2 p.2).flatMap (at3 p.1 s))).flatten)
  simp only [encode,List.map_flatten,List.map_ofFn,Function.comp_def,List.map_flatMap,List.flatMap_map]
  congr 1; apply congrArg List.ofFn; funext s; congr 1; funext q; exact (at3eq _ _ _).symm
def ids3 := (List.finRange 69).flatMap (fun g => (List.finRange 64).map (fun i => (i,g)))
def ixs (p : U × Fin 66) : U × G := (p.1,⟨p.2.val,by omega⟩)
def idspin := (List.finRange 66).flatMap (fun g => (List.finRange 64).map (fun i => (i,g)))
#eval RankCert.rank? 200 (ids3.map fast3)
end E7Spin12Sp1InstantonComplex.CubicCert
