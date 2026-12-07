import Lemmas.SRCompleteSquare
open scoped Classical
noncomputable section
variable (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
local notation "N" => Algebra.norm F (S:=K)
local notation "φ" => algebraMap F K
local notation "σ" => FiniteField.frobeniusAlgHom F K

theorem srTwoTermMoment (hd : Module.finrank F K=2) (l m : F) (x y : K) : (l+m)*(l*N x+m*N y)-N (φ l*x+φ m*y)=l*m*N (x-y) := by
  apply (φ).injective
  simp only [map_sub,map_add,map_mul,srQuadNormMap F K hd,pow_succ,←FiniteField.frobeniusAlgHom_apply F K,map_add,map_mul,map_sub,AlgHom.commutes]; ring

theorem srPairNoBranch (hd : Module.finrank F K=2) (r s l m : F) (hr : r ≠ 0) (hs : s ≠ 0) (hlm : l ≠ 0 ∨ m ≠ 0) (a b A B : K) (hab : ¬(a=A ∧ b=B)) : ¬(l*r+m*s=0 ∧ φ (l*r)*a+φ (m*s)*A=0 ∧ (l+m)*(l*(N b-r*N a)+m*(N B-s*N A))=N (φ l*b+φ m*B)) ∧ ¬(l+m=0 ∧ φ l*b+φ m*B=0 ∧ (-(l*r+m*s))*(l*(N b-r*N a)+m*(N B-s*N A))=N (φ (l*r)*a+φ (m*s)*A)) := by
  have common {l m : F} {a A : K} (hl : l≠0 ∨ m≠0) (h : l+m=0) (h' : φ l*a+φ m*A=0) : l≠0 ∧ m≠0 ∧ a=A := by
    have hl0 : l ≠ 0 := by intro hl0; simp_all
    have hm : m= -l := by linear_combination h
    have hh : φ l*(a-A)=0 := by rw [hm,map_neg] at h'; linear_combination h'
    exact ⟨hl0,by simp [hm,hl0],sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ((map_ne_zero φ).mpr hl0))⟩
  constructor
  · rintro ⟨h0,h1,h2⟩
    obtain ⟨hp,hq,rfl⟩ := common (hlm.imp (fun h => mul_ne_zero h hr) (fun h => mul_ne_zero h hs)) h0 h1
    have hmom := srTwoTermMoment F K hd l m b B
    have hz : l*m*N (b-B)=0 := by linear_combination -hmom+h2+(l+m)*N a*h0
    have hN := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (left_ne_zero_of_mul hp) (left_ne_zero_of_mul hq))
    exact hab ⟨rfl,sub_eq_zero.mp (Algebra.norm_eq_zero_iff.mp hN)⟩
  · rintro ⟨h0,h1,h2⟩
    obtain ⟨hp,hq,rfl⟩ := common hlm h0 h1
    have hmom := srTwoTermMoment F K hd (l*r) (m*s) a A
    have hz : l*r*(m*s)*N (a-A)=0 := by linear_combination -hmom+h2+(l*r+m*s)*N b*h0
    have hN := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hp hr) (mul_ne_zero hq hs))
    exact hab ⟨sub_eq_zero.mp (Algebra.norm_eq_zero_iff.mp hN),rfl⟩
