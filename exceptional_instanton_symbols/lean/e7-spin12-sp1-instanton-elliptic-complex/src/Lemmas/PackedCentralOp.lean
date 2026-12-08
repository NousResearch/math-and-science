import Lemmas.PackedCentralAudit
import Lemmas.PackedCentralWire
open private transfer pv_step from Lemmas.PackedCentralRed
namespace E7Spin12Sp1InstantonComplex.PackedFour.Cert
open Polynomial
abbrev Op := ℕ × ℤ × ℤ
abbrev Witness := List Op × Option ℕ
def opGen (t : Table) : ℕ → Code → Option (Witness × Table)
  | 0,_ => none
  | f+1,x => if 2*x.2 ≥ base then none else if x.1=0 then some (([],none),t) else
    let k := lead x.1; let b := fastB k
    match t[k]? with
    | none => some (([],some k),t.insert k x)
    | some y => let v := (x.1 / b).bmod (2^40); let u := (y.1/b).bmod (2^40); let g : ℤ := Int.gcd v u; let a := u/g; let c := -(v/g)
                if a=0 then none else (opGen t f (combine c y (scaled a x))).map (fun h => (((k,a,c)::h.1.1,h.1.2),h.2))
def ops (xs : List Code) := Id.run do
  let mut t : Table := ∅; let mut ss := []
  for x in xs do
    let some (l,s) := opGen t 800 x | return []
    ss := l::ss; t := s
  return ss.reverse
def reduceOp (t : Table) (k0 : Option ℕ) : List Op → Code → Option Table
  | (k,a,c)::os,x => match t[k]? with
    | none => none
    | some y => if a = 0 then none else reduceOp t k0 os (combine c y (scaled a x))
  | [],x => if 2*x.2 ≥ base then none else match k0 with
    | none => if x.1=0 then some t else none
    | some k => if t.contains k || x.1 % fastB k != 0 || x.1 % (fastB k * base) == 0 then none else some (t.insert k x)
lemma reduceOp_sound {t s : Table} {k0} {l : List Op} {x : Code} {p : Pol} (h : reduceOp t k0 l x = some s) (hr : Rep x p) (ht : Tri t) : Tri s ∧ ∀ S, Fits S s ↔ Fits S t ∧ pv p ∈ S := by
  induction l generalizing x p with
  | nil =>
    unfold reduceOp at h; split at h <;> rename_i hb; · contradiction
    have hs : safe x := by unfold safe; omega
    have small : ∀ j, |p.coeff j| < base := by intro j; have := hr.2 j; have := abs_nonneg (p.coeff j); unfold safe at hs; omega
    cases k0 with
    | none => change (if x.1=0 then some t else none) = some s at h; split at h <;> rename_i hh
              · cases h; have hp := small_zero (hr.1.symm.trans hh) small; subst p; refine ⟨ht,?_⟩; intro S
                have hz : pv 0 = 0 := by ext; simp [pv]
                simp [hz]
              · contradiction
    | some k => change (if t.contains k || x.1 % fastB k != 0 || x.1 % (fastB k * base) == 0 then none else some (t.insert k x)) = some s at h
                split at h <;> rename_i hd; · contradiction
                cases h; simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq,not_or,not_not,fastB_eq] at hd
                have he := dec_eq hr hs
                have hq : t[k]? = none := Std.TreeMap.getElem?_eq_none (by simpa using hd.1.1)
                have div : base^k ∣ eval base p := hr.1 ▸ Int.dvd_iff_emod_eq_zero.mpr hd.1.2
                have ndiv : ¬base^(k+1) ∣ eval base p := by rw [←hr.1,pow_succ]; exact fun hh => hd.2 (Int.emod_eq_zero_of_dvd hh)
                constructor
                · unfold Tri; rw [transfer _ _ _ hq,he]; exact ⟨ht,hr,high div ndiv small,low div small⟩
                · intro S; unfold Fits; rw [transfer _ _ _ hq,he]; tauto
      
  | cons g os ih =>
    obtain ⟨k,a,c⟩ := g; unfold reduceOp at h; split at h <;> rename_i hq; · contradiction
    rename_i y; split at h <;> rename_i ha; · contradiction
    obtain ⟨tr,hS⟩ := ih h (rep_combine (ht _ _ hq).1 (scale_rep hr a) c); refine ⟨tr,?_⟩; intro S; rw [hS]; apply and_congr_right; intro hf
    rw [pv_step,S.add_mem_iff_right (S.smul_mem _ (hf _ _ hq).2),S.smul_mem_iff (by exact_mod_cast ha : (a:ℂ) ≠ 0)]
end E7Spin12Sp1InstantonComplex.PackedFour.Cert
