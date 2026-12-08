import Lemmas.QuartSymCanon
namespace E8E7Sp1InstantonComplex.QuartSym
open private layer layerD settle resort single from Lemmas.QuartSymCanon
abbrev RowV := Vector (Fin 25) 9
def oneV (q : Fin 9) (x : RowV) : RowV := if x.get q > x.get (Fin.ofNat 9 (q.val+1)) then Vector.ofFn (moveW q x.get) else x
def sortV (d : Bool) (x : RowV) := let L := if d then layerD else layer; ((List.replicate 8 L).flatten).foldl (fun u q => oneV q u) x
private lemma one_eq (q : Fin 9) (v : Profile) : oneV q (Vector.ofFn v) = Vector.ofFn (single q v) := by
  have he : (Vector.ofFn v).get = v := funext (Vector.get_ofFn v)
  simp only [oneV,he,single]; split <;> rfl
private lemma run_eq (L : List (Fin 9)) (v : Profile) : L.foldl (fun u q => oneV q u) (Vector.ofFn v) = Vector.ofFn (L.foldl (fun u q => single q u) v) := by
  induction L generalizing v with
  | nil => rfl
  | cons q qs ih => simp only [List.foldl_cons,one_eq,ih]
private lemma sort_eq (d : Bool) (v : Profile) : sortV d (Vector.ofFn v) = Vector.ofFn (resort d v) := run_eq _ _
def packV (x : RowV) : ℕ := encodeW x.get
private lemma pack_eq (v : Profile) : packV (Vector.ofFn v) = encodeW v := congrArg encodeW (funext (Vector.get_ofFn v))
def canonFast (d : Bool) (n : ℕ) := let v := decodeW n; if encodeW v = n then if d then packV (sortV true (Vector.ofFn v)) else let u := settle v; min (packV (sortV false (Vector.ofFn u))) (packV (sortV false (Vector.ofFn (moveW 7 u)))) else n
section
attribute [local irreducible] encodeW resort settle sortV packV decodeW moveW
theorem fast_eq (d : Bool) (n : ℕ) : canonFast d n = canonKey d n := by
  simp only [canonFast,canonKey,normalProfile,sort_eq,pack_eq]; split <;> try rfl
  cases d
  · simp only [Bool.false_eq_true,ite_false]; split <;> rename_i h; exact min_eq_left h; exact min_eq_right (by omega)
  · rfl
end
end E8E7Sp1InstantonComplex.QuartSym
