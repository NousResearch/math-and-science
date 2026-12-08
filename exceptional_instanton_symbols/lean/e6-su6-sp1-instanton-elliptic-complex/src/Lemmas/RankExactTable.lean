import Mathlib
namespace E6Su6Sp1InstantonComplex.RankCert
abbrev Row := List (ℕ × ℤ)
abbrev Tab := Std.TreeMap ℕ Row
def val (r : Row) (j : ℕ) : ℤ := (r.map (fun p => if p.1=j then p.2 else 0)).sum
def vec (r : Row) (j : ℕ) : ℂ := val r j
private lemma vcons (p : ℕ × ℤ) (r : Row) (j : ℕ) : val (p::r) j = (if p.1=j then p.2 else 0)+val r j := rfl
def bump (k : ℕ) (v : ℤ) : Row → Row
| [] => if v=0 then [] else [(k,v)]
| (j,w)::xs => if k=j then (if v+w=0 then xs else (j,v+w)::xs) else if k<j then (if v=0 then (j,w)::xs else (k,v)::(j,w)::xs) else (j,w)::bump k v xs
private lemma vbump (k a : ℕ) (v : ℤ) (xs : Row) : val (bump k v xs) a = (if k=a then v else 0)+val xs a := by
  induction xs with
  | nil => by_cases hv : v=0 <;> simp [hv,bump,val]
  | cons p xs ih => obtain ⟨j,w⟩ := p; simp only [bump]; split_ifs <;> simp_all [vcons] <;> omega
def addS (u : ℤ) (r x : Row) : Row := r.foldr (fun p t => bump p.1 (u*p.2) t) x
private lemma vadd (u : ℤ) (r x : Row) (a : ℕ) : val (addS u r x) a = u*val r a+val x a := by
  induction r with
  | nil => simp [addS,val]
  | cons p l ih => change val (bump p.1 (u*p.2) (addS u l x)) a = _; rw [vbump,ih,vcons]; split <;> ring
private lemma cadd (u : ℤ) (r x : Row) : vec (addS u r x) = (u:ℂ) • vec r + vec x := by ext a; simp [vec,vadd,smul_eq_mul]
@[simp] private lemma czero : vec [] = 0 := by ext; simp [vec,val]
def Fits (S : Submodule ℂ (ℕ → ℂ)) (t : Tab) := ∀ (k : ℕ) (r : Row), t[k]? = some r → vec r ∈ S
private lemma fit_ins (S : Submodule ℂ (ℕ → ℂ)) (t : Tab) (k : ℕ) (r : Row) (hk : t[k]?=none) : Fits S (t.insert k r) ↔ Fits S t ∧ vec r ∈ S := by
  constructor
  · intro h; refine ⟨?_,h k r (by simp)⟩; intro j q hj
    have hne : k ≠ j := by rintro rfl; rw [hk] at hj; contradiction
    exact h j q (by simpa [Std.TreeMap.getElem?_insert,compare_eq_iff_eq,hne] using hj)
  · rintro ⟨h,hr⟩ j q hj; rw [Std.TreeMap.getElem?_insert] at hj; split at hj
    · cases hj; exact hr
    · exact h j q hj
/-- Failure on fuel exhaustion or a zero multiplier; failure is never interpreted as dependence. -/
def red (t : Tab) : ℕ → Row → Option Tab
| 0,_ => none
| _+1,[] => some t
| f+1,(k,v)::rs => match t[k]? with
  | none => some (t.insert k ((k,v)::rs))
  | some q => let u := q.head!.2; let g : ℤ := Int.gcd u v; let c := u/g
              if c=0 then none else red t f (addS (-(v/g)) q (addS c ((k,v)::rs) []))
private lemma red_spec (S : Submodule ℂ (ℕ → ℂ)) (t : Tab) (f : ℕ) (r : Row) (s : Tab) (hs : red t f r = some s) : Fits S s ↔ Fits S t ∧ vec r ∈ S := by
  induction f generalizing r with
  | zero => contradiction
  | succ f ih => cases r with
    | nil => cases hs; simp
    | cons p r =>
      obtain ⟨k,v⟩ := p
      unfold red at hs; split at hs <;> rename_i hq
      · cases hs; exact fit_ins _ _ _ _ hq
      · rename_i q; dsimp only at hs; split at hs <;> rename_i h
        · contradiction
        · rw [ih _ hs]; apply and_congr_right; intro ht
          have hmem := ht k q hq
          rw [cadd,cadd,czero,add_zero,add_comm,S.add_mem_iff_left (S.smul_mem _ hmem),S.smul_mem_iff (by exact_mod_cast h : ((q.head!.2 / (Int.gcd q.head!.2 v : ℤ) : ℤ) : ℂ) ≠ 0)]
def build (f : ℕ) : Tab → List Row → Option Tab
| t,[] => some t
| t,r::rs => (red t f (addS 1 r [])).bind (fun s => build f s rs)
private lemma build_spec (S : Submodule ℂ (ℕ → ℂ)) (f : ℕ) (rs : List Row) (t s : Tab) (hb : build f t rs = some s) : Fits S s ↔ Fits S t ∧ ∀ r ∈ rs, vec r ∈ S := by
  induction rs generalizing t with
  | nil => cases hb; simp
  | cons r rs ih =>
    unfold build at hb; cases h : red t f (addS 1 r []) with
    | none => simp [h] at hb
    | some u =>
      rw [h] at hb
      rw [ih u hb,red_spec S t _ _ u h]
      simp only [cadd,Int.cast_one,one_smul,czero,add_zero,List.mem_cons,forall_eq_or_imp,and_assoc]
def good (t : Tab) := t.keys.all (fun k => let r := t[k]!; decide (val r k ≠ 0) && r.all (fun p => decide (k ≤ p.1)))
def rank? (f : ℕ) (rs : List Row) : Option ℕ := (build f ∅ rs).bind (fun t => if good t then some t.size else none)
def space (rs : List Row) := Submodule.span ℂ (vec '' {r | r ∈ rs})
private lemma triLI {n : ℕ} (v : Fin n → ℕ → ℤ) (p : Fin n → ℕ) (diag : ∀ i, v i (p i) ≠ 0) (tri : ∀ i j, i<j → v j (p i)=0) : LinearIndependent ℂ (fun i a => (v i a : ℂ)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he := congrFun hc (p i); simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
    rw [Finset.sum_eq_single i] at he
    · exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast diag i)
    · intro j _ hji; rcases lt_or_gt_of_ne hji with h|h; simp [ih j h]; simp [tri i j h]
    · simp
theorem table_rank {rs : List Row} {f n : ℕ} (hc : rank? f rs = some n) : Module.finrank ℂ (space rs) = n := by
  unfold rank? at hc; cases h : build f ∅ rs with
  | none => simp [h] at hc
  | some t =>
    rw [h] at hc; dsimp only [Option.bind] at hc; split at hc <;> rename_i hg
    · cases hc
      let p : Fin t.keys.length → ℕ := t.keys.get
      let v (i : Fin t.keys.length) := val t[p i]!
      have ht : t.keys.Pairwise (· < ·) := (Std.TreeMap.ordered_keys (t:=t)).imp fun e => Nat.compare_eq_lt.mp e
      have H (i : Fin t.keys.length) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hg (p i) (t.keys.get_mem i))
      have li := triLI v p (fun i => of_decide_eq_true (H i).1) (by
        intro i j hij; apply List.sum_eq_zero; intro z hz; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
        have hl : p j ≤ q.1 := of_decide_eq_true (List.all_eq_true.mp (H j).2 _ hq)
        have hl' : p i < p j := List.pairwise_iff_get.mp ht i j hij
        simp [show q.1 ≠ p i by omega])
      let S := Submodule.span ℂ (Set.range (fun i => vec t[p i]!))
      have emp (R : Submodule ℂ (ℕ → ℂ)) : Fits R ∅ := by intro k r hr; simp at hr
      have hfit : Fits S t := by
        intro k r hr; have hm := (Std.TreeMap.getElem?_eq_some_iff.mp hr).choose
        obtain ⟨i,hi⟩ := List.mem_iff_get.mp (Std.TreeMap.mem_keys.mpr hm); change p i=k at hi
        apply Submodule.subset_span; refine ⟨i,?_⟩; change vec t[p i]! = vec r; rw [hi]; exact congrArg vec (Option.some.inj ((Std.TreeMap.getElem?_eq_some_getElem! hm).symm.trans hr))
      have hle : space rs ≤ S := Submodule.span_le.mpr (by rintro _ ⟨r,hr,rfl⟩; exact ((build_spec S f rs _ _ h).mp hfit).2 r hr)
      have hfit' : Fits (space rs) t := (build_spec _ f rs _ _ h).mpr ⟨emp _,fun r hr => Submodule.subset_span ⟨r,hr,rfl⟩⟩
      have hge : S ≤ space rs := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hfit' (p i) _ (Std.TreeMap.getElem?_eq_some_getElem! (Std.TreeMap.mem_keys.mp (t.keys.get_mem i))))
      rw [le_antisymm hle hge]; exact (finrank_span_eq_card li).trans (Fintype.card_fin _ |>.trans Std.TreeMap.length_keys)
    · contradiction
end E6Su6Sp1InstantonComplex.RankCert
