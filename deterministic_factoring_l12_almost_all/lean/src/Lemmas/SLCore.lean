import Lemmas.SLSearchSyntax
namespace V7.SL
abbrev Vec (k : ℕ) := Fin k → ℕ
inductive Op | copy | add | sub | mul | div | mod | len | pow2
def Op.val : Op → ℕ → ℕ → ℕ | .copy,x,_ => x | .add,x,y => x+y | .sub,x,y => x-y | .mul,x,y => x*y | .div,x,y => x/y | .mod,x,y => x%y | .len,x,_ => x.size | .pow2,x,_ => 2^x
inductive Stmt (k:ℕ) | skip | lit (d : Fin k) (v:ℕ) | set (op:Op) (d x y : Fin k) | seq (p q:Stmt k) | cond (x:Fin k) (zero pos:Stmt k) | rep (x:Fin k) (body:Stmt k)
def Stmt.eval {k : ℕ} : Stmt k → Vec k → Vec k | .skip,v => v | .lit d x,v => Function.update v d x | .set op d x y,v => Function.update v d (op.val (v x) (v y)) | .seq p q,v => q.eval (p.eval v) | .cond x p q,v => if v x=0 then p.eval v else q.eval v | .rep x p,v => (p.eval^[v x]) v
theorem repEval {k : ℕ} (p : Stmt k) (v : Vec k) (r : Fin k) : (Stmt.rep r p).eval v = (p.eval^[v r]) v := rfl
end V7.SL
