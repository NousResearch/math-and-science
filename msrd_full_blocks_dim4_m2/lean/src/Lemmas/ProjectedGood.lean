import Lemmas.BlockQuotient
import Lemmas.HolePairBudget

theorem srProjectedGood {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {t : ℕ} (U : Fin t → Submodule F (Fin 4 → K)) (h : SRWeights F K U) (a : Fin t) (e : Fˣ ↪ Fin t) (na : ∀ i, e i ≠ a) (D : (Fin 4 → K) →ₗ[K] K × K) (ker : D.ker = Submodule.span K (U a : Set (Fin 4 → K))) (sur : Function.Surjective D) (fib : ∀ (i : Fˣ) z, z^(Fintype.card F+1) = algebraMap F K (i : F) → ∃ x : U (e i), x ≠ 0 ∧ (D x).2 = z*(D x).1) (L : (Fin 4 → K) →ₗ[K] K) (onA : ∃ x : U a, x ≠ 0 ∧ L x = 0) (offA : ∃ x : U a, L x ≠ 0) (A B : Fˣ → K) (ev : ∀ i, ∀ x : U (e i), L x = A i*(D x).2+B i*(D x).1) : SRgood F K A B := by
  classical
  let X := (LinearMap.fst K K K).comp D
  let Y := (LinearMap.snd K K K).comp D
  have da (x : U a) : D x = 0 := by apply LinearMap.mem_ker.mp; rw [ker]; exact Submodule.subset_span x.property
  obtain ⟨u,nu,lu⟩ := onA
  let line (m n v : K) := v • L - m • Y - n • X
  have calcH (m n v : K) (x : Fin 4 → K) : line m n v x = v*L x-m*(D x).2-n*(D x).1 := rfl
  have d (m n v : K) (hne : m ≠ 0 ∨ n ≠ 0 ∨ v ≠ 0) : (line m n v).ker ≠ ⊤ := by
    intro eq
    have ze (x : Fin 4 → K) : v*L x-m*(D x).2-n*(D x).1=0 := by rw [←calcH, LinearMap.ker_eq_top.1 eq]; rfl
    obtain ⟨u',hu'⟩ := offA
    have h0 := ze u'; rw [da] at h0; simp at h0
    have hv : v = 0 := h0.resolve_right hu'
    obtain ⟨y,hy⟩ := sur (0,1); obtain ⟨x,hx⟩ := sur (1,0)
    have hm := ze y; have hn := ze x; simp [hv,hy] at hm; simp [hv,hx] at hn
    exact hne.elim (fun h => h hm) (fun h => h.elim (fun h => h hn) (fun h => h hv))
  let wt (H : Submodule K (Fin 4 → K)) (k : Fin t) := Module.finrank F ↥(U k ⊓ H.restrictScalars F)
  have pos (H : Submodule K (Fin 4 → K)) (k : Fin t) (x : U k) (nx : x ≠ 0) (hx : (x : Fin 4 → K) ∈ H) : 1 ≤ wt H k :=
    Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨x, ⟨x.property,hx⟩,fun eq => nx (Subtype.ext eq)⟩)
  have base (m n s : K) : 1 ≤ wt (line m n s).ker a := pos _ _ u nu (by change line _ _ _ _ = 0; simp [calcH,da,lu])
  have meets (m n s : K) (i : Fˣ) (z : K) (hz : z^(Fintype.card F+1) = algebraMap F K (i:F)) (eq : s*(A i*z+B i)=m*z+n) : 1 ≤ wt (line m n s).ker (e i) := by
    obtain ⟨x,hn,hx⟩ := fib i z hz
    apply pos _ _ x hn
    change line _ _ _ _ = 0; rw [calcH,ev,hx]; linear_combination (D x).1*eq
  constructor
  · intro i j ne z hz eq
    let H := (line (A j) (B j) 1).ker
    have sum := srProperWeights F K U h H (d _ _ _ (Or.inr (Or.inr one_ne_zero)))
    have pi := meets (A j) (B j) 1 i z hz (by simpa using eq)
    have pa := base (A j) (B j) 1
    have allj : U (e j) ≤ H.restrictScalars F := by intro x hx; change line _ _ _ x = 0; rw [calcH,ev j ⟨x,hx⟩]; simp
    have wj : wt H (e j) = 2 := (LinearEquiv.ofEq _ _ (inf_eq_left.mpr allj)).finrank_eq.trans (h.1 _)
    have count := Finset.sum_le_univ_sum_of_nonneg (s := {a,e i,e j}) (fun k : Fin t => Nat.zero_le (wt H k))
    simp [Ne.symm (na i), Ne.symm (na j), e.injective.ne ne] at count
    change ∑ k, wt H k ≤ 3 at sum; change 1 ≤ wt H (e i) at pi; change 1 ≤ wt H a at pa; omega
  · intro i j k ij jk ik m n s hn
    rintro ⟨⟨z,hz,ez⟩,⟨y,hy,ey⟩,⟨x,hx,ex⟩⟩
    let H := (line m n s).ker
    have sum := srProperWeights F K U h H (d _ _ _ hn)
    have pi := meets m n s i z hz ez; have pj := meets m n s j y hy ey; have pk := meets m n s k x hx ex; have pa := base m n s
    have count := Finset.sum_le_univ_sum_of_nonneg (s := {a,e i,e j,e k}) (fun k : Fin t => Nat.zero_le (wt H k))
    simp [Ne.symm (na i),Ne.symm (na j),Ne.symm (na k), e.injective.ne ij, e.injective.ne ik,e.injective.ne jk] at count
    change ∑ k, wt H k ≤ 3 at sum; change 1 ≤ wt H (e i) at pi; change 1 ≤ wt H (e j) at pj; change 1 ≤ wt H (e k) at pk; change 1 ≤ wt H a at pa; omega
