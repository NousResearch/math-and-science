import Lemmas.PackedRank
namespace E7Spin12Sp1InstantonComplex.PackedFour
open RankCert
open private vcons fit_ins build_spec cadd czero from Lemmas.SparseElimination
set_option maxHeartbeats 3000000
private def sc (a : ℤ) (r : Row) : Row := if a=1 then r else r.map fun p => (p.1,a*p.2)
private def put (k : ℕ) (v : ℤ) (r : Row) := if v=0 then r else (k,v)::r
private def cur (a b : ℤ) (p : ℕ × ℤ) (ps : Row) (next : Row → Row) : Row → Row
  | [] => sc a (p::ps)
  | q::qs => if p.1=q.1 then put p.1 (a*p.2+b*q.2) (next qs) else if p.1 < q.1 then (p.1,a*p.2)::next (q::qs) else (q.1,b*q.2)::cur a b p ps next qs
def hm (a b : ℤ) : Row → Row → Row
  | [],ys => sc b ys
  | p::ps,ys => cur a b p ps (hm a b ps) ys
private lemma vsc (a : ℤ) (r : Row) (t : ℕ) : val (sc a r) t = a * val r t := by
  unfold sc; split; simp_all
  induction r with
  | nil => simp [val]
  | cons p r ih => simp only [List.map_cons,vcons,ih]; split <;> ring
private lemma vput (k t : ℕ) (v : ℤ) (r : Row) : val (put k v r) t = (if k=t then v else 0)+val r t := by by_cases hv : v=0 <;> simp [hv,put,vcons]
private theorem hmv (a b : ℤ) (xs ys : Row) (t : ℕ) : val (hm a b xs ys) t = a*val xs t + b*val ys t := by
  induction xs generalizing ys with
  | nil => rw [hm,vsc]; change _ = a*0+_; ring
  | cons p ps ih =>
    simp only [hm]; induction ys with
    | nil => rw [cur,vsc]; change _ = _ + b*0; ring
    | cons q qs rec =>
      simp only [cur]; split <;> rename_i h
      · rw [vput,ih,vcons,vcons]; rw [h]; split <;> ring
      · split
        · rw [vcons,ih]; simp only [vcons]; split_ifs <;> ring
        · rw [vcons,rec]; simp only [vcons]; split_ifs <;> ring
private theorem hmc (a b : ℤ) (xs ys : Row) : vec (hm a b xs ys) = (a:ℂ) • vec xs + (b:ℂ) • vec ys := by ext t; simp [vec,hmv,smul_eq_mul]
def hRed (t : Tab) : ℕ → Row → Option Tab
  | 0,_ => none
  | _+1,[] => some t
  | f+1,(k,v)::rs => match t[k]? with
    | none => some (t.insert k ((k,v)::rs))
    | some q => let u := q.head!.2; let g : ℤ := Int.gcd u v; let c := u/g
                if c=0 then none else hRed t f (hm c (-(v/g)) ((k,v)::rs) q)
def hBuild (f : ℕ) : Tab → List Row → Option Tab
  | t,[] => some t
  | t,r::rs => (hRed t f (addS 1 r [])).bind (fun s => hBuild f s rs)
private theorem hRed_spec (S : Submodule ℂ (ℕ → ℂ)) (t : Tab) (f : ℕ) (r : Row) (s : Tab) (hs : hRed t f r = some s) : Fits S s ↔ Fits S t ∧ vec r ∈ S := by
  induction f generalizing r with
  | zero => contradiction
  | succ f ih => cases r with
    | nil => cases hs; simp [czero]
    | cons p r =>
      obtain ⟨k,v⟩ := p
      unfold hRed at hs; split at hs <;> rename_i hq
      · cases hs; exact fit_ins _ _ _ _ hq
      · rename_i q; dsimp only at hs; split at hs <;> rename_i h
        · contradiction
        · rw [ih _ hs]; apply and_congr_right; intro ht
          rw [hmc,S.add_mem_iff_left (S.smul_mem _ (ht k q hq)),S.smul_mem_iff (by exact_mod_cast h : ((q.head!.2 / (Int.gcd q.head!.2 v : ℤ) : ℤ) : ℂ) ≠ 0)]
theorem hBuild_spec (S : Submodule ℂ (ℕ → ℂ)) (f : ℕ) (rs : List Row) (t s : Tab) (hb : hBuild f t rs = some s) : Fits S s ↔ Fits S t ∧ ∀ r ∈ rs, vec r ∈ S := by
  induction rs generalizing t with
  | nil => cases hb; simp
  | cons r rs ih =>
    unfold hBuild at hb; cases h : hRed t f (addS 1 r []) with
    | none => simp [h] at hb
    | some u =>
      rw [h] at hb; rw [ih u hb,hRed_spec S t _ _ u h]
      simp only [cadd,Int.cast_one,one_smul,czero,add_zero,List.mem_cons,forall_eq_or_imp,and_assoc]
end E7Spin12Sp1InstantonComplex.PackedFour
