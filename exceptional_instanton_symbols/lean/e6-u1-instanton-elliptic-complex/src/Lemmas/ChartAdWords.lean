import Lemmas.ChartAdColumns
import Lemmas.DerivSparseWitness
namespace E6InstantonComplex.ChartAd
open DSp
abbrev Word := List J
abbrev Expr := List (ℤ × Word)
def wordW : Word → J → W | [],a => unit a | j::w,a => prod (unit j) (wordW w a)
noncomputable def wordOp : Word → Op | [] => 1 | j::w => chartSL j * wordOp w
noncomputable def exprOp (w : Expr) : Op := (w.map fun (c,t) => (c:ℝ) • wordOp t).sum
lemma word_eval (w : Word) (a : J) : wordOp w (Pi.single a 1) = rho (wordW w a) := by induction w with | nil => exact rho_unit a | cons j w ih => simp only [wordOp,wordW,Module.End.mul_apply,ih,rho_step]
def frameW : TFLabel → Expr
  | .inl n => let p := derivPick n; [(1,[p.1,p.2]),(-1,[p.2,p.1])]
  | .inr n => [(1,[n])]
lemma frame_eqOp (k : TFLabel) : exprOp (frameW k) = OMap k := by cases k <;> simp [exprOp,frameW,wordOp,OMap,sub_eq_add_neg,Int.cast_neg] <;> module
def sides (j : J) : TFLabel → Expr
  | .inl n => let p := derivPick n; [(4,[p.1,p.2,j]),(-4,[p.2,p.1,j]),(-4,[j,p.1,p.2]),(4,[j,p.2,p.1])]
  | .inr q => [(4,[q,j]),(-4,[j,q])]
lemma sides_eval (j : J) (k : TFLabel) : exprOp (sides j k) = (4:ℝ) • (OMap k * chartSL j - chartSL j * OMap k) := by cases k <;> simp only [exprOp,sides,OMap,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,wordOp,mul_one, Int.cast_ofNat,Int.cast_neg,smul_sub,sub_mul,mul_sub,mul_assoc] <;> module
def selected (j : J) : TFLabel → List (ℤ × TFLabel)
  | .inl n => let p := derivPick n; (List.finRange 27).filterMap fun a => let c := 4 * (entry p.1 p.2 j a / hv a); if c = 0 then none else some (c,.inr a)
  | .inr q => (weights (q,j)).map fun (n,c) => (c,.inl n)
def expandF (l : List (ℤ × TFLabel)) : Expr := l.flatMap fun (c,k) => (frameW k).map fun (d,w) => (c*d,w)
def both (j : J) (k : TFLabel) := sides j k ++ (expandF (selected j k)).map (fun (c,w) => (-c,w))
def totalSix (e : Expr) (a : J) : Six := (e.map fun (c,w) => let v := wordW w a; c • clean v.p (vec v)).sum
def gradeWord : Word → O | [] => 0 | j::w => DSp.grade j ^^^ gradeWord w
def wantGrade (j : J) : TFLabel → O | .inl n => DSp.grade j ^^^ pairGrade (derivPick n) | .inr a => DSp.grade j ^^^ DSp.grade a
def checkB (j : J) (k : TFLabel) := let e := both j k; (e.all fun t => gradeWord t.2 == wantGrade j k) && (List.finRange 27).all fun a => decide (totalSix e a = 0)
end E6InstantonComplex.ChartAd
