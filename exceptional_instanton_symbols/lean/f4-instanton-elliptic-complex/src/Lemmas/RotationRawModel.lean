import Lemmas.AlbertBilinearModel
import Lemmas.FrameSparse
namespace F4InstantonComplex.RotCert
open FrameCert
abbrev Row := List (ℕ × ℤ)
def raw (n : ℕ) : QA := ⟨δ n 0,δ n 1,δ n 2,fun j => δ n (3+j.val),fun j => δ n (11+j.val),fun j => δ n (19+j.val)⟩
def ra (X : QA) : Albert := ⟨X.a,X.b,X.c,fun i => (X.x i : ℝ),fun i => (X.y i : ℝ),fun i => (X.z i : ℝ)⟩
noncomputable def ac (X : QA) := EX (ra X)
def qa (X Y : QA) : QA := ⟨X.a+Y.a,X.b+Y.b,X.c+Y.c,fun i => X.x i+Y.x i,fun i => X.y i+Y.y i,fun i => X.z i+Y.z i⟩
def qk (k : ℚ) (X : QA) : QA := ⟨k*X.a,k*X.b,k*X.c,fun i => k*X.x i,fun i => k*X.y i,fun i => k*X.z i⟩
def qz : QA := ⟨0,0,0,0,0,0⟩
def qr : Row → QA
| [] => qz
| (n,k)::r => qa (qk k (raw n)) (qr r)
noncomputable def ev : Row → AC
| [] => 0
| (n,k)::r => (k:ℝ) • ac (raw n) + ev r
theorem ac_add (X Y) : ac (qa X Y) = ac X + ac Y := by
  apply Prod.ext
  · simp [ac,ra,EX,qa,jtrace]; ring
  · ext i; change _ = (ac X).2 i + (ac Y).2 i; dsimp [ac,ra,EX,qa]; push_cast; split_ifs <;> ring
theorem ac_k (k : ℚ) (X) : ac (qk k X) = (k:ℝ) • ac X := by
  apply Prod.ext
  · simp [ac,ra,EX,qk,jtrace]; ring
  · ext i; change _ = (k:ℝ) * (ac X).2 i; dsimp [ac,ra,EX,qk]; push_cast; split_ifs <;> ring
theorem ra_ofRep {s X A} (h : Rep s X A) : ra X = A.smul s := by
  unfold ra Albert.smul; rw [Albert.mk.injEq]; exact ⟨h.a,h.b,h.c,funext h.x,funext h.y,funext h.z⟩
private theorem ac_zero : ac qz = 0 := by
  apply Prod.ext
  · simp [ac,qz,ra,EX,jtrace]
  · ext i; simp [ac,qz,ra,EX]
theorem ac_qr (r : Row) : ac (qr r) = ev r := by
  induction r with
  | nil => exact ac_zero
  | cons p r h => rcases p with ⟨n,k⟩; simp [qr,ev,ac_add,ac_k,h]
theorem ac_mul (X Y) : ac (qm X Y) = cMul (ac X) (ac Y) := by
  have h (Z : QA) : Rep 1 Z (ra Z) := by constructor <;> (try intro i) <;> simp [ra]
  have t := ra_ofRep (qm_spec (h X) (h Y))
  simp only [one_mul] at t
  unfold ac cMul; rw [DX_EX,DX_EX,t]; congr 1; cases jmul (ra X) (ra Y); simp [Albert.smul]
def sl (n : ℕ) := (n-3)/8
def ax (n : ℕ) : Fin 8 := ⟨(n-3)%8,by omega⟩
def cyc (s : ℕ) := (s+1)%3
def cmix (n m : ℕ) : Row := [(3+8*(3-sl n-sl m)+((ax n).val ^^^ (ax m).val), (if ax n=0 then (1:ℤ) else -1)*(if ax m=0 then (1:ℤ) else -1)*(if sign (ax n) (ax m)=1 then (1:ℤ) else -1))]
def prod (n m : ℕ) : Row := if n<3 then if m<3 then if n=m then [(n,2)] else [] else if n=sl m then [] else [(m,1)] else if m<3 then if m=sl n then [] else [(n,1)] else if sl n=sl m then if n=m then [(cyc (sl n),2),(cyc (cyc (sl n)),2)] else [] else if sl n=cyc (sl m) then cmix n m else cmix m n
end F4InstantonComplex.RotCert
