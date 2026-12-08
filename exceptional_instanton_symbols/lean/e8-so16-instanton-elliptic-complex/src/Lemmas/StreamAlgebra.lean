import Lemmas.StreamTranspose
namespace E8So16InstantonComplex.Stream
open Sparse

def content {n} : Row n → ℕ | [] => 0 | (_,z)::l => z.natAbs.gcd (content l)
lemma content_dvd {n} (x : Row n) {p} (hp : p ∈ x) : (content x : ℤ) ∣ p.2 := by
  induction x with
  | nil => simp at hp
  | cons a t ih =>
    rw [List.mem_cons] at hp; rcases hp with rfl|hp
    · apply Int.natAbs_dvd_natAbs.mp; simpa [content] using (Nat.gcd_dvd_left p.2.natAbs (content t))
    · apply dvd_trans _ (ih hp); apply Int.natCast_dvd_natCast.mpr; exact Nat.gcd_dvd_right _ _
def divide {n} (g : ℤ) (x : Row n) : Row n := x.map fun p => (p.1,p.2/g)
lemma divide_ok {n} (g : ℤ) (x : Row n) (k) (h : ∀ p ∈ x, g ∣ p.2) : g * val (divide g x) k = val x k := by
  induction x with
  | nil => simp [divide,val]
  | cons p t ih =>
    obtain ⟨i,z⟩ := p
    have hz := Int.ediv_mul_cancel (h (i,z) (by simp)); have ht := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    change g*((if k=i then z/g else 0)+val (divide g t) k) = (if k=i then z else 0)+val t k
    rw [mul_add,ht]; split <;> simp_all [mul_comm]
def primitive {n} (x : Row n) := let g := content x; if g≤1 then x else divide (g:ℤ) x
lemma prim_mem {n} (x : Row n) (S : Submodule ℂ (Fin n → ℂ)) : vec (primitive x) ∈ S ↔ vec x ∈ S := by
  unfold primitive; dsimp only; split
  · rfl
  · rename_i h; have hn : (content x : ℂ) ≠ 0 := by exact_mod_cast (by omega : content x ≠ 0)
    have he : (content x : ℂ) • vec (divide (content x) x) = vec x := by ext i; change (content x : ℂ)*((val (divide (content x) x) i : ℤ):ℂ) = (val x i : ℂ); exact_mod_cast divide_ok _ _ _ (fun _ hp => content_dvd x hp)
    rw [← he,S.smul_mem_iff hn]

def esc {n} (a b : ℤ) (x y : Row n) := primitive (blend a (-b) x y)
lemma esc_mem {n} {i : Fin n} {a b : ℤ} {x y : Row n} (S : Submodule ℂ (Fin n → ℂ)) (ha : a ≠ 0) (hy : vec ((i,a)::y) ∈ S) : vec (esc a b x y) ∈ S ↔ vec ((i,b)::x) ∈ S := by
  have he : vec (blend a (-b) x y) = (a:ℂ) • vec ((i,b)::x) + (-b:ℂ) • vec ((i,a)::y) := by ext k; simp only [vec,val_blend,val,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_neg]; split <;> push_cast <;> ring
  rw [esc,prim_mem,he,S.add_mem_iff_left (S.smul_mem _ hy),S.smul_mem_iff (by exact_mod_cast ha : (a:ℂ) ≠ 0)]

def rows {n} (D : Table n) := D.toList.map Prod.snd
lemma mem_rows {n} (D : Table n) {k : ℕ} {p : Row n} (h : D[k]? = some p) : p ∈ rows D := List.mem_map.mpr ⟨(k,p),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h,rfl⟩
lemma insert_sub {n} (D : Table n) (k : ℕ) (p : Row n) (h : D[k]? = none) (S : Submodule ℂ (Fin n → ℂ)) : space (rows (D.insert k p)) ≤ S ↔ vec p ∈ S ∧ space (rows D) ≤ S := by
  rw [space_le,space_le]; constructor
  · intro hs; refine ⟨hs p (mem_rows (k:=k) _ (by simp)),?_⟩; intro y hy
    obtain ⟨⟨j,q⟩,hq,he⟩ := List.mem_map.mp hy; subst y
    have hj := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
    have hn : k≠j := fun e => by subst j; rw [h] at hj; contradiction
    apply hs _ (mem_rows (k:=j) _ (by simpa [Std.TreeMap.getElem?_insert,compare_eq_iff_eq,hn] using hj))
  · rintro ⟨hp,hs⟩ y hy
    obtain ⟨⟨j,q⟩,hq,he⟩ := List.mem_map.mp hy; subst y
    have hj := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
    rw [Std.TreeMap.getElem?_insert] at hj; split at hj
    · cases hj; exact hp
    · exact hs _ (mem_rows _ hj)
end E8So16InstantonComplex.Stream
