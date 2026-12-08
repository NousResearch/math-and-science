import Lemmas.CubicSparseReflection
namespace E6InstantonComplex.RCSparse
abbrev URow := List (ℕ × ℕ)
def encodeGen : RCLabel → ℕ | .inl i => i.val | .inr i => 52+i.val
def encodeCol (j : RCColumn) := encodeGen j.1 * 54 + j.2.val
def decodeGen (g : ℕ) : RCLabel := if h : g < 52 then .inl ⟨g,h⟩ else .inr (Fin.ofNat 26 (g-52))
def decodeCol (k : ℕ) : RCColumn := (decodeGen (k/54), Fin.ofNat 54 k)
theorem decodeCol_encodeCol (j : RCColumn) : decodeCol (encodeCol j) = j := by
  obtain ⟨j,t⟩ := j
  change (decodeGen ((encodeGen j * 54 + t.val)/54), ⟨(encodeGen j * 54 + t.val)%54,_⟩) = (j,t)
  have ht := t.isLt
  have hd : (encodeGen j * 54 + t.val)/54 = encodeGen j := by omega
  have hm : (encodeGen j * 54 + t.val)%54 = t.val := by omega
  rw [hd]; apply Prod.ext _ (Fin.ext hm)
  cases j with
  | inl a => simp [decodeGen,encodeGen,a.isLt]
  | inr b => simp [decodeGen,encodeGen,Fin.ofNat,Nat.mod_eq_of_lt b.isLt]
def uaddF : ℕ → URow → URow → URow
  | 0, _, _ => []
  | _+1, [], y => y
  | _+1, x, [] => x
  | n+1, (i,a)::xs, (j,b)::ys =>
    if i < j then (i,a)::uaddF n xs ((j,b)::ys) else if j < i then (j,b)::uaddF n ((i,a)::xs) ys else
      let r := uaddF n xs ys
      if (a+b)%3=0 then r else (i,(a+b)%3)::r
def uadd (x y : URow) := uaddF (x.length+y.length+1) x y
def uscale (k : ℕ) (u : URow) : URow := if k=1 then u else u.map fun (j,a) => (j,(k*a)%3)
abbrev URaw := ℕ × URow
abbrev UPivot := ℕ × URow × URow
def allRaw : List URaw := Id.run do
  let keys := List.finRange 54
  let P := Array.ofFn fun a : Fin 54 => Array.ofFn fun b : Fin 54 => if a < b then pairRow a b else []
  let mut out : Array URaw := #[]
  for a in keys do
    for b in keys do
      if a < b then
        for c in keys do
          if b < c then
            let termR (sg : ℤ) (x y z : Fin 54) := ((P[y.val]!)[z.val]!).map fun p => (encodeGen p.1 * 54 + x.val, ((sg*p.2)%3).toNat)
            let u := (termR 1 a b c ++ termR (-1) b a c ++ termR 1 c a b).filter (fun p => p.2 != 0)
            if !u.isEmpty then out := out.push ((a.val*54+b.val)*54+c.val, u.mergeSort (fun p q => p.1 ≤ q.1))
  return out.toList.mergeSort (fun p q => p.2.length ≤ q.2.length)
def uinsert (w : Array UPivot) (raw : URaw) : Array UPivot := Id.run do
  let mut r := raw.2
  let mut comb : URow := [(4212,1)]
  for _ in [:4213] do
    match r with
    | [] => break
    | (p,a)::_ =>
      let piv := w[p]!
      if piv.2.1.isEmpty then
        let cnew := comb.map fun (k,b) => (if k=4212 then p else k,b)
        return w.set! p (raw.1, uscale a r, (uscale a cnew).mergeSort (fun x y => x.1 ≤ y.1))
      r := uadd r (uscale (3-a) piv.2.1)
      comb := uadd comb (uscale (3-a) piv.2.2)
  return w
def witness : Array UPivot := Id.run do
  let mut w := allRaw.foldl uinsert (Array.replicate 4212 (0,[],[]))
  for idx in [:4212] do
    let p := 4211-idx
    let v := w[p]!
    let mut comb := v.2.2
    for (q,b) in v.2.1.drop 1 do comb := uadd comb (uscale (3-b) w[q]!.2.2)
    w := w.set! p (v.1,v.2.1,comb)
  return w
end E6InstantonComplex.RCSparse
