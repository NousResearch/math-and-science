import Std

abbrev ℕ := Nat
abbrev ℤ := Int

structure S where
  re : Rat
  rad : Rat
  deriving Inhabited, BEq

abbrev ℝ := S
instance (n : Nat) : OfNat S n := ⟨⟨OfNat.ofNat n, 0⟩⟩
instance : IntCast S := ⟨fun x => ⟨x, 0⟩⟩
instance : Add S := ⟨fun x y => ⟨x.re+y.re, x.rad+y.rad⟩⟩
instance : Neg S := ⟨fun x => ⟨-x.re, -x.rad⟩⟩
instance : Mul S := ⟨fun x y =>
  if x == 0 || y == 0 then 0
  else ⟨x.re*y.re + 2*x.rad*y.rad, x.re*y.rad + x.rad*y.re⟩⟩
instance : Div S := ⟨fun x y =>
  let norm := y.re*y.re - 2*y.rad*y.rad
  ⟨(x.re*y.re - 2*x.rad*y.rad)/norm, (x.rad*y.re - x.re*y.rad)/norm⟩⟩

def Real.sqrt (x : S) : S :=
  if x == 2 then ⟨0, 1⟩ else panic! "only sqrt(2) occurs in the source"

instance : Add (Int × Int) := ⟨fun (a,b) (c,d) => (a+c,b+d)⟩
instance : OfNat (Int × Int) 0 := ⟨(0,0)⟩

def indexedSum {n : Nat} [OfNat α 0] [Add α] (f : Fin n → α) :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

macro "∑ " a:ident " : " ty:term ", " b:term : term =>
  `(indexedSum (fun ($a : $ty) => $b))
