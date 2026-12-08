import Lemmas.WalshQuarticNumericPivot
namespace Spin10InstantonComplex.WQ
open SparseRank
abbrev ZCol := List (Nat × Int)
def castCol (x : ZCol) : C := x.map fun (p,z) => (p,(z:ℚ))
def zco (k : Nat) : ZCol → Int
 | [] => 0
 | (p,z)::ys => (if k = p then z else 0)+zco k ys
def sc (a : Int) (x : ZCol) := x.map fun (i,z) => (i,a*z)
def mix (a b : Int) : Nat → ZCol → ZCol → ZCol
 | 0,x,y => sc a x ++ sc b y
 | _+1,[],y => sc b y
 | _+1,x,[] => sc a x
 | n+1,(i,u)::x,(j,v)::y => if i < j then (i,a*u)::mix a b n x ((j,v)::y) else if j < i then (j,b*v)::mix a b n ((i,u)::x) y else let z := a*u+b*v; if z = 0 then mix a b n x y else (i,z)::mix a b n x y
private theorem zco_app (k : Nat) (x y : ZCol) : zco k (x++y) = zco k x + zco k y := by induction x with | nil => simp [zco] | cons t xs ih => rcases t with ⟨i,z⟩; simp [zco,ih,add_assoc]
private theorem zco_sc (k : Nat) (a : Int) (x : ZCol) : zco k (sc a x) = a*zco k x := by
 induction x with
 | nil => simp [sc,zco]
 | cons t x ih => rcases t with ⟨i,z⟩; change (if k=i then a*z else 0)+zco k (sc a x) = _; rw [ih]; simp only [zco,mul_add]; split <;> simp
theorem zco_mix (k n : Nat) (a b : Int) (x y : ZCol) : zco k (mix a b n x y) = a*zco k x+b*zco k y := by
 induction n generalizing x y with
 | zero => simp [mix,zco_app,zco_sc]
 | succ n ih =>
   cases x with
   | nil => simp [mix,zco,zco_sc]
   | cons p x =>
     cases y with
     | nil => simp [mix,zco,zco_sc]
     | cons t y =>
       rcases p with ⟨i,u⟩; rcases t with ⟨j,v⟩; simp only [mix]
       split_ifs with h1 h2 h3
       · simp only [zco,ih]; split_ifs <;> ring
       · simp only [zco,ih]; split_ifs <;> ring
       · have he : i=j := by omega
         subst j; simp only [ih,zco]; split_ifs <;> linarith only [h3]
       · have he : i=j := by omega
         subst j; simp only [zco,ih]; split_ifs <;> ring
def norm (c : ZCol) := let g := c.foldl (fun g t => Nat.gcd g t.2.natAbs) 0; let d : Int := g; let y := c.map fun (i,v) => (i,v/d); if 1 < g && sc d y == c then y else c
theorem coord_castZ (x : ZCol) (k : Nat) : vr (castCol x) k = (zco k x : ℚ) := by
 change coord k (castCol x) = _
 induction x with
 | nil => rfl
 | cons p x ih => rcases p with ⟨j,v⟩; change (if k=j then (v:ℚ) else 0)+coord k (castCol x) = _; rw [ih]; simp only [zco,Int.cast_add,apply_ite Int.cast]; split <;> simp
theorem norm_spec (c : ZCol) : ∃ q : ℚ, q ≠ 0 ∧ ∀ k, (zco k (norm c):ℚ) = q*(zco k c:ℚ) := by
 unfold norm; dsimp only
 split_ifs with h
 · obtain ⟨hg,he⟩ := Bool.and_eq_true_iff.mp h
   have eq := eq_of_beq he
   let g := c.foldl (fun g (t : Nat × Int) => Nat.gcd g t.2.natAbs) 0
   change decide (1 < g) = true at hg
   have hn : (g:ℚ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by have := of_decide_eq_true hg; omega)
   refine ⟨(g:ℚ)⁻¹,inv_ne_zero hn,fun k => ?_⟩
   apply (eq_inv_mul_iff_mul_eq₀ hn).2
   have hz := congrArg (zco k) eq; rw [zco_sc] at hz; exact_mod_cast hz
 · exact ⟨1,one_ne_zero,fun k => (one_mul _).symm⟩
def red (p : Nat) (c x : ZCol) : ZCol := let b := zco p x; if b = 0 then x else norm (mix (-b) (zco p c) (c.length+x.length) c x)
theorem red_spec (p : Nat) (c x : ZCol) (hp : zco p c ≠ 0) : vr (castCol (red p c x)) p = 0 ∧ ∃ s t : ℚ, s ≠ 0 ∧ vr (castCol (red p c x)) = s • vr (castCol x) + t • vr (castCol c) := by
 unfold red; by_cases h : zco p x = 0
 · simp only [h,↓reduceIte,coord_castZ,Int.cast_zero,true_and]; exact ⟨1,0,one_ne_zero,by simp⟩
 · simp only [h,↓reduceIte]
   obtain ⟨q,hq,H⟩ := norm_spec (mix (-(zco p x)) (zco p c) (c.length+x.length) c x)
   constructor
   · rw [coord_castZ,H,zco_mix]; push_cast; ring
   · refine ⟨q*(zco p c : ℚ),q*(-(zco p x : ℚ)),mul_ne_zero hq (Int.cast_ne_zero.mpr hp),?_⟩
     funext k; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,coord_castZ,H,zco_mix]; push_cast; ring
def zrank (xs : List ZCol) := rank (xs.map castCol)
def applyOp (s : Nat × Nat) (xs : List ZCol) : Nat × List ZCol := if h : s.1 < xs.length then if zco s.2 xs[s.1] = 0 then (0,xs) else (1,(xs.eraseIdx s.1).map (red s.2 xs[s.1])) else (0,xs)
theorem op_ok (s : Nat × Nat) (xs : List ZCol) : zrank xs = (applyOp s xs).1 + zrank (applyOp s xs).2 := by
 by_cases h : s.1 < xs.length
 · by_cases he : zco s.2 xs[s.1] = 0
   · simp [applyOp,h,he]
   · have perm := ((List.getElem_cons_eraseIdx_perm h).map castCol)
     have hp := rank_pivot (castCol xs[s.1]) s.2 (xs.eraseIdx s.1) castCol (fun x => castCol (red s.2 xs[s.1] x)) (by rw [coord_castZ]; exact_mod_cast he) (fun x _ => (red_spec _ _ _ he).1) (fun x _ => (red_spec _ _ _ he).2)
     simp only [applyOp,h,he,↓reduceDIte,↓reduceIte]; rw [zrank,← rank_perm perm]; simpa [List.map_map,zrank,Function.comp_def,add_comm] using hp
 · simp [applyOp,h]
end Spin10InstantonComplex.WQ
