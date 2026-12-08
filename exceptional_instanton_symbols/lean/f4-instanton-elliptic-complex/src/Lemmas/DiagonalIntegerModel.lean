import Lemmas.FrameIntegerTriple
namespace F4InstantonComplex.FrameCert.Diag
def R (h : ℕ) (u v : IJK) : ℤ := (if u=v then 192 else 0) - 32*iz3 u v + ((g3 h).map fun w => iz3 u w * iz3 w v).sum
def push (l : Fin 26) (p : IJ) : ℤ × IJK := if l=p.1 ∨ l=p.2 then (0,(l,p.1,p.2)) else if l < p.1 then (1,(l,p.1,p.2)) else (-1,(p.1,l,p.2))
def slice (h : ℕ) (l m : Fin 26) (p q : IJ) : ℤ := let (sg,u) := push l p; let (sh,v) := push m q; if sg=0 ∨ sh=0 then 0 else sg*sh*R h u v
def coeffs (h : ℕ) (p q : IJ) : ℤ × ℤ × ℤ := (3*slice h 0 0 p q,9*slice h 0 1 p q+3*slice h 1 0 p q,9*slice h 1 1 p q)
def evalC (t : ℤ) (x : ℤ × ℤ × ℤ) := x.1 + t*x.2.1 + t*t*x.2.2
def dot (x y : List ℤ) : ℤ := (List.zipWith (·*·) x y).sum
def checks (h : ℕ) (t : ℤ) (tab : List (List (ℤ × ℤ × ℤ))) : Bool :=
  let c := tab.map (List.map (evalC t))
  let q := 1+3*t^2; let l := if h<16 then 1+t else if h<24 then -1+t else -2*t
  let a := if h<8 then 216*q else 432*q-162*l^2; let b := if h<8 then 504*q else 336*q+126*l^2
  if h=0 then c.all (fun r => r.all (· == 0)) else
  let c2 := c.map fun r => c.transpose.map (dot r)
  let y := List.zipWith (List.zipWith fun x z => (a+b)*x-z) c c2
  let cy := c.map fun r => y.transpose.map (dot r)
  cy == c.map (List.map fun x => a*b*x) && ((y.zipIdx.map fun (r,i) => r[i]!).sum == 8*a*b)
def table (h : ℕ) := let ps := gb h; ps.map fun p => ps.map (coeffs h p)
def allOK (h : ℕ) : Bool := (List.range 7).all fun k => checks h k (table h)
theorem sample_of_allOK (h : ℕ) (k : Fin 7) (e : allOK h = true) : checks h k.val (table h) = true := List.all_eq_true.mp e k.val (List.mem_range.mpr k.isLt)
end F4InstantonComplex.FrameCert.Diag
