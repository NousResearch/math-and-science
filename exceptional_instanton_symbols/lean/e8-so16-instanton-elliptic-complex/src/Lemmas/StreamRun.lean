import Lemmas.StreamAlgebra
namespace E8So16InstantonComplex.Stream
open Sparse QuarticSparse

def step {n} : ℕ → Table n → Row n → Option (Table n)
| 0, _, _ => none
| _+1,D,[] => some D
| t+1,D,(i,b)::x => match D[i.val]? with
  | none => some (D.insert i.val ((i,b)::x))
  | some [] => none
  | some ((j,a)::y) => if i=j ∧ a≠0 then step t D (esc a b x y) else none
lemma sub_step {n} (t) (d e : Table n) (x : Row n) (h : step t d x = some e) (S : Submodule ℂ (Fin n → ℂ)) : space (rows e) ≤ S ↔ vec x ∈ S ∧ space (rows d) ≤ S := by
  induction t generalizing x with
  | zero => contradiction
  | succ t ih =>
    cases x with
    | nil =>
      simp only [step,Option.some.injEq] at h; subst e
      have hz : vec (n:=n) [] = 0 := by ext k; simp [vec,val]
      rw [hz]; simp
    | cons p x =>
      obtain ⟨i,b⟩ := p; rw [step] at h; cases hd : d[i.val]? with
      | none => simp [hd] at h; subst e; exact insert_sub _ _ _ hd _
      | some r =>
        cases r with
        | nil => simp [hd] at h
        | cons p y => obtain ⟨j,a⟩ := p; simp only [hd] at h; split at h
                      · rename_i hja; obtain ⟨rfl,ha⟩ := hja; rw [ih _ h]; apply and_congr_left; intro hs; exact esc_mem S ha (hs (mem_space (mem_rows _ hd)))
                      · contradiction

def run {n} : List (Row n) → Table n → Option (Table n)
| [],d => some d
| x::l,d => (step (n+1) d x).bind (run l)
lemma sub_run {n} (l : List (Row n)) (d e : Table n) (h : run l d = some e) (S : Submodule ℂ (Fin n → ℂ)) : space (rows e) ≤ S ↔ space l ≤ S ∧ space (rows d) ≤ S := by
  induction l generalizing d with
  | nil => simp only [run,Option.some.injEq] at h; subst e; simp [space_le]
  | cons x l ih =>
    cases he : step (n+1) d x with
    | none => simp [run,he] at h
    | some f => simp only [run,he,Option.bind_some] at h; rw [ih _ h,sub_step _ _ _ _ he]; simp [space_le,and_left_comm,and_assoc]

def echelon {n} : ℕ → List (Row n) → Bool
| _,[] => true
| _,[]::_ => false
| k,((i,a)::x)::l => decide (k ≤ i.val) && decide (val ((i,a)::x) i ≠ 0) && x.all (fun p => decide (k ≤ p.1.val)) && echelon (i.val+1) l
private lemma below {n} (k) (l : List (Row n)) (h : echelon k l) (i : Fin n) (hi : i.val<k) (r) (hr : r∈l) : val r i = 0 := by
  induction l generalizing k with
  | nil => simp at hr
  | cons y l ih =>
    cases y with
    | nil => contradiction
    | cons p x =>
      obtain ⟨j,a⟩ := p; simp only [echelon,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
      rcases List.mem_cons.mp hr with rfl|hr
      · have aux (z : Row n) (hz : ∀ p ∈ z, k ≤ p.1.val) : val z i = 0 := by
          induction z with
          | nil => rfl
          | cons p l ih => obtain ⟨e,b⟩ := p; have hk : k ≤ e.val := hz (e,b) (by simp); have ne : i ≠ e := by intro he; subst e; omega
                           simp [val,ne,ih (fun _ hm => hz _ (List.mem_cons_of_mem _ hm))]
        exact aux _ (by simpa using And.intro h.1.1.1 h.1.2)
      · exact ih _ h.2 (by omega) hr
lemma echelon_rank {n} (k) (l : List (Row n)) (h : echelon k l) : Module.finrank ℂ (space l) = l.length := by
  induction l generalizing k with
  | nil => exact replay_sound [] [] 0 (by rfl)
  | cons r l ih =>
    cases r with
    | nil => contradiction
    | cons p x =>
      obtain ⟨i,a⟩ := p; simp only [echelon,Bool.and_eq_true,decide_eq_true_eq] at h
      let r := (i,a)::x
      have he : space (r::l) = space l ⊔ ℂ ∙ vec r := by
        apply le_antisymm
        · apply space_le.mpr; intro y hy; rcases List.mem_cons.mp hy with rfl|hy
          · exact (show ℂ ∙ vec r ≤ space l ⊔ ℂ ∙ vec r from le_sup_right) (Submodule.mem_span_singleton_self _)
          · exact (show space l ≤ space l ⊔ ℂ ∙ vec r from le_sup_left) (mem_space hy)
        apply sup_le
        · apply space_le.mpr; intro y hy; exact mem_space (List.mem_cons_of_mem _ hy)
        exact (Submodule.span_singleton_le_iff_mem _ _).mpr (mem_space List.mem_cons_self)
      have hn : vec r ∉ space l := by
        let K := LinearMap.ker (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ)
        have hl : space l ≤ K := by apply space_le.mpr; intro y hy; change (val y i : ℂ) = 0; exact_mod_cast below _ _ h.2 i (by omega) y hy
        intro hh; have h0 := hl hh; change (val r i : ℂ) = 0 at h0; exact h.1.1.2 (by exact_mod_cast h0)
      rw [he,Submodule.finrank_sup_span_singleton hn,ih _ h.2]; rfl

theorem run_rank {n} (l : List (Row n)) (e : Table n) (h : run l ∅ = some e) (hc : echelon 0 (rows e)) : Module.finrank ℂ (space l) = (rows e).length := by
  have ss (S : Submodule ℂ (Fin n → ℂ)) : space (rows e) ≤ S ↔ space l ≤ S := by rw [sub_run _ _ _ h]; simp [rows,space_le]
  rw [show space l = space (rows e) from le_antisymm ((ss _).mp le_rfl) ((ss _).mpr le_rfl)]; exact echelon_rank _ _ hc

def rank? {n} (l : List (Row n)) := (run l ∅).bind fun d => if echelon 0 (rows d) then some (rows d).length else none
lemma rank?_ok {n} (l : List (Row n)) (r : ℕ) (h : rank? l = some r) : Module.finrank ℂ (space l) = r := by
  cases he : run l ∅ with
  | none => simp [rank?,he] at h
  | some d => simp only [rank?,he,Option.bind_some] at h; split at h; · cases h; exact run_rank _ _ he ‹_›
              · contradiction
example : rank? (n:=4) [[(0,2),(3,4)],[(0,3),(3,6)],[(0,1),(1,1)]] = some 2 := by decide +kernel
end E8So16InstantonComplex.Stream
