import Lemmas.SmallNormalize

namespace SRSmallCert

/-- Scan carrier coefficients against the admissible heights at each norm-one point. -/
def survives {K : Type} [Field K] [DecidableEq K] (q : ℕ) (ps : List K) (r s : K) : Bool :=
  let fiber := fun k => ps.filter fun x => decide (x^(q+1) = k)
  let X := fiber r
  let Y := fiber s
  let Z := fiber 1
  let holes := Z.map fun z => (z, ps.filter fun w => decide (w ≠ 0 ∧ w ≠ z-1) && X.all (fun x => Y.all fun y => decide (w*(y-x) ≠ (z-x)*(y-1))))
  ps.any fun c => ps.any fun d => holes.all (fun zw => zw.2.contains (c*zw.1+d)) && X.all (fun x => decide (c*x+d ≠ 0)) && Y.all (fun y => decide (c*y+d ≠ y-1))

def scan {K : Type} [Field K] [DecidableEq K] (q : ℕ) (ps : List K) : Bool :=
  let rad := ps.filter fun x => decide (x ≠ 0 ∧ x ≠ 1 ∧ x^q=x)
  rad.any fun r => rad.any fun s => decide (r ≠ s) && survives q ps r s

theorem sound {K : Type} [Field K] [DecidableEq K] (q : ℕ) (ps : List K) (allP : ∀ x, x ∈ ps) {r s c d : K} (H : SRsmallPattern q r s c d) : scan q ps = true := by
  rcases H with ⟨r0,s0,r1,s1,rs,rq,sq,X,Y,Z,T⟩
  unfold scan
  apply List.any_eq_true.mpr
  refine ⟨r, by simp [allP,r0,r1,rq], List.any_eq_true.mpr ⟨s,by simp [allP,s0,s1,sq],?_⟩⟩
  change decide (r ≠ s) && survives q ps r s = true
  rw [decide_eq_true rs,Bool.true_and]
  unfold survives
  apply List.any_eq_true.mpr; refine ⟨c,allP _,List.any_eq_true.mpr ⟨d,allP _,?_⟩⟩
  simp only [Bool.and_eq_true, List.all_eq_true,List.mem_filter,decide_eq_true_eq,List.contains_iff_mem,List.mem_map]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro zw hzw
    obtain ⟨z,hz,rfl⟩ := hzw
    simp only [List.mem_filter,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    refine ⟨allP _,Z z hz.2,?_⟩
    intro x hx y hy; exact T x y z hx.2 hy.2 hz.2
  · intro x hx; exact X x hx.2
  · intro y hy; exact Y y hy.2

theorem transport {K L : Type} [Field K] [Field L] (e : K ≃+* L) {q : ℕ} {r s c d : K} (H : SRsmallPattern q r s c d) : SRsmallPattern q (e r) (e s) (e c) (e d) := by
  rcases H with ⟨r0,s0,r1,s1,rs,rq,sq,X,Y,Z,T⟩
  refine ⟨by simpa using r0,by simpa using s0,by simpa using r1,by simpa using s1,by simpa using rs,by simpa using congrArg e rq,by simpa using congrArg e sq,?_,?_,?_,?_⟩
  · intro x hx E; apply X (e.symm x) (by simpa using congrArg e.symm hx); simpa using congrArg e.symm E
  · intro y hy E; apply Y (e.symm y) (by simpa using congrArg e.symm hy); simpa using congrArg e.symm E
  · intro z hz; apply And.intro <;> intro E
    · apply (Z (e.symm z) (by simpa using congrArg e.symm hz)).1; simpa using congrArg e.symm E
    · apply (Z (e.symm z) (by simpa using congrArg e.symm hz)).2; simpa using congrArg e.symm E
  · intro x y z hx hy hz E
    apply T (e.symm x) (e.symm y) (e.symm z) (by simpa using congrArg e.symm hx) (by simpa using congrArg e.symm hy) (by simpa using congrArg e.symm hz)
    simpa using congrArg e.symm E

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (∀ x : ZMod 5, x^2 ≠ 2+0*x) := ⟨by decide⟩
abbrev E25 := QuadraticAlgebra (ZMod 5) 2 0
abbrev E4 := QuadraticAlgebra (ZMod 2) 1 1
local instance : Fact (∀ x : ZMod 2, x^2 ≠ 1+1*x) := ⟨by decide⟩
local instance instFT {R : Type} [Fintype R] (a b : R) : Fintype (QuadraticAlgebra R a b) := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd a b).symm
def gen : E4 := ⟨0,1⟩
local instance : Fact (∀ x : E4, x^2 ≠ gen+1*x) := ⟨by decide⟩
abbrev E16 := QuadraticAlgebra E4 gen 1

def e16 (i : Fin 16) : E16 := ⟨⟨(i.val:ZMod 2),((i.val/2:ℕ):ZMod 2)⟩,⟨((i.val/4:ℕ):ZMod 2),((i.val/8:ℕ):ZMod 2)⟩⟩
def e25 (i : Fin 25) : E25 := ⟨(i.val:ZMod 5),((i.val/5:ℕ):ZMod 5)⟩
def p16 := (List.finRange 16).map e16
def p25 := (List.finRange 25).map e25

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem cert16 : scan 4 p16 = false := by decide +kernel
theorem cert25 : scan 5 p25 = false := by decide +kernel
theorem full16 : ∀ x : E16, x ∈ p16 := by decide +kernel
theorem full25 : ∀ x : E25, x ∈ p25 := by decide +kernel

theorem reject16 {K : Type} [Field K] [Fintype K] (hk : Fintype.card K = 16) {r s c d : K} (H : SRsmallPattern 4 r s c d) : False := by
  let e : K ≃+* E16 := FiniteField.ringEquivOfCardEq (hk.trans (by decide))
  have t := sound 4 p16 full16 (transport e H)
  rw [cert16] at t; contradiction

theorem reject25 {K : Type} [Field K] [Fintype K] (hk : Fintype.card K = 25) {r s c d : K} (H : SRsmallPattern 5 r s c d) : False := by
  let e : K ≃+* E25 := FiniteField.ringEquivOfCardEq (hk.trans (by decide))
  have t := sound 5 p25 full25 (transport e H)
  rw [cert25] at t; contradiction

end SRSmallCert

theorem srSmall (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (hq : Fintype.card F = 4 ∨ Fintype.card F = 5) (A B : Fin (Fintype.card F+1) → Fˣ → K) (hg : ∀ p, SRgood F K (A p) (B p)) (hc : ∀ i j, i ≠ j → (∑ p, SRhit (A p) (B p) i j) ≤ 2) : False := by
  obtain ⟨r,s,c,d,H⟩ := srSmallNormalize F K hd (by omega) A B hg hc
  have hK := Module.card_eq_pow_finrank (K:=F) (V:=K)
  rcases hq with h4|h5
  · rw [h4] at H
    exact SRSmallCert.reject16 (by rw [hK,hd,h4]; decide) H
  · rw [h5] at H
    exact SRSmallCert.reject25 (by rw [hK,hd,h5]; decide) H
