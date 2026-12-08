import Lemmas.PackedCentralRank
import Lemmas.PackedCentralIndex
open private transfer pv_step from Lemmas.PackedCentralRed
namespace E7Spin12Sp1InstantonComplex.PackedFour.Cert
open Polynomial
def traceR (t : Table) : ℕ → Code → Option (List ℕ × Table)
  | 0,_ => none
  | f+1,x => if 2*x.2 ≥ base then none else if x.1=0 then some ([],t) else
    let k := lead x.1; let b := base^k
    match t[k]? with
    | none => some ([k],t.insert k x)
    | some y => let v := (x.1 / b).bmod (2^40); let u := (y.1/b).bmod (2^40); let g : ℤ := Int.gcd v u; let a := u/g
                if a=0 then none else (traceR t f (combine (-(v/g)) y (scaled a x))).map (fun h => (k::h.1,h.2))
def traces (xs : List Code) := Id.run do
  let mut t : Table := ∅; let mut ss := []
  for x in xs do
    let some (l,s) := traceR t 800 x | return []
    ss := l::ss; t := s
  return ss.reverse
def fastB (k : ℕ) : ℤ := Int.ofNat (1 <<< (40*k))
lemma fastB_eq (k : ℕ) : fastB k = base^k := by simp [fastB,Nat.shiftLeft_eq,pow_mul,base]
def guided (t : Table) : List ℕ → Code → Option Table
  | [],x => if 2*x.2 < base ∧ x.1 = 0 then some t else none
  | k::ks,x => if 2*x.2 ≥ base then none else let b := fastB k
    match t[k]? with
    | none => if x.1 % b = 0 ∧ x.1 % (b*base) ≠ 0 then some (t.insert k x) else none
    | some y => let v := (x.1/b).bmod (2^40); let u := (y.1/b).bmod (2^40); let g : ℤ := Int.gcd v u; let a := u/g
                if a=0 then none else guided t ks (combine (-(v/g)) y (scaled a x))
lemma guided_sound {t s : Table} {l : List ℕ} {x : Code} {p : Pol} (h : guided t l x = some s) (hr : Rep x p) (ht : Tri t) : Tri s ∧ ∀ S, Fits S s ↔ Fits S t ∧ pv p ∈ S := by
  induction l generalizing x p with
  | nil =>
    unfold guided at h; split at h <;> rename_i hh
    · cases h; have hp := rep_zero hr ⟨hh.2,by have := abs_nonneg (p.coeff 0); have := hr.2 0; omega⟩; subst p; refine ⟨ht,?_⟩; intro S
      have hh : pv 0 = 0 := by ext; simp [pv]
      simp [hh]
    · contradiction
  | cons k ks ih =>
    unfold guided at h; split at h <;> rename_i hb; · contradiction
    have hs : safe x := by unfold safe; omega
    have small : ∀ j, |p.coeff j| < base := by intro j; have := hr.2 j; have := abs_nonneg (p.coeff j); unfold safe at hs; omega
    dsimp only at h; split at h <;> rename_i hq
    · split at h <;> rename_i hd
      · cases h; have he := dec_eq hr hs; rw [fastB_eq] at hd
        have div : base^k ∣ eval base p := hr.1 ▸ Int.dvd_iff_emod_eq_zero.mpr hd.1
        have ndiv : ¬base^(k+1) ∣ eval base p := by rw [←hr.1,pow_succ]; exact fun hh => hd.2 (Int.emod_eq_zero_of_dvd hh)
        constructor
        · unfold Tri; rw [transfer _ _ _ hq,he]; exact ⟨ht,hr,high div ndiv small,low div small⟩
        · intro S; unfold Fits; rw [transfer _ _ _ hq,he]; tauto
      · contradiction
    · rename_i y; split at h <;> rename_i ha; · contradiction
      let b := fastB k; let v := (x.1 / b).bmod (2^40); let u := (y.1 / b).bmod (2^40); let g : ℤ := Int.gcd v u; let a := u/g
      let c := -(v/g); have hy := (ht _ _ hq).1
      obtain ⟨tr,hS⟩ := ih h (rep_combine hy (scale_rep hr a) c); refine ⟨tr,?_⟩; intro S; rw [hS]; apply and_congr_right; intro hf
      rw [pv_step,S.add_mem_iff_right (S.smul_mem _ (hf _ _ hq).2),S.smul_mem_iff (by exact_mod_cast ha : (a:ℂ) ≠ 0)]
end E7Spin12Sp1InstantonComplex.PackedFour.Cert
