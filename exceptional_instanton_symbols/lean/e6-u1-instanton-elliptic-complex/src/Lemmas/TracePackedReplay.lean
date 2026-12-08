import Lemmas.TraceLocalEntries
import Lemmas.TracePackedSound
namespace E6InstantonComplex.TraceGr
set_option maxRecDepth 8000
def grid (g : G) : List (List ℤ) := let l := items g; l.map fun p => l.map (localZ p)
def dotL (r v : List ℤ) := (r.zipWith (·*·) v).sum
def stepL (a : List (List ℤ)) (v : List ℤ) := a.map (dotL · v)
def packTest (a : List (List ℤ)) : Bool :=
  let n := a.length; let v := (List.range n).map ((rad n 65536)^·)
  let v1 := stepL a v; let v2 := stepL a v1; let v3 := stepL a v2
  a.all (fun r => r.all (fun x => decide (x.natAbs ≤ 65536))) && (v3 == v2.zipWith (fun x y => 25600*x-58982400*y) v1)
def rows {n} (a : Mat n) := List.ofFn (fun i => List.ofFn (a i))
private lemma zipF {α β γ : Type} {n} (f : α → β → γ) (v : Fin n → α) (w : Fin n → β) : (List.ofFn v).zipWith f (List.ofFn w) = List.ofFn (fun i => f (v i) (w i)) := by apply List.ext_getElem <;> simp
private lemma stepF {n} (a : Mat n) (v : Fin n → ℤ) : stepL (rows a) (List.ofFn v) = List.ofFn (a.mulVec v) := by simp only [stepL,rows,List.map_ofFn,Function.comp_def,dotL,zipF,List.sum_ofFn]; rfl
private lemma vecF {n : ℕ} (b : ℤ) : (List.range n).map (b^·) = List.ofFn (powers (n:=n) b) := by apply List.ext_getElem <;> simp [powers]
lemma packTest_sound {n} (a : Mat n) (h : packTest (rows a) = true) : poly a = 0 := by
  simp only [packTest,rows,List.length_ofFn,Bool.and_eq_true,List.all_eq_true,List.forall_mem_ofFn_iff,decide_eq_true_eq] at h
  have hw := h.1
  have he := h.2
  change (stepL (rows a) (stepL (rows a) (stepL (rows a) _)) == List.zipWith _ (stepL (rows a) (stepL (rows a) _)) (stepL (rows a) _)) = true at he
  rw [vecF] at he; simp only [stepF,zipF,beq_iff_eq,List.ofFn_inj] at he
  apply packedSound a 65536 (by decide) (fun i j => by rw [Int.abs_eq_natAbs]; exact_mod_cast hw i j)
  ext i; have hh := congrFun he i
  simp only [poly,Matrix.sub_mulVec,Matrix.smul_mulVec]; simp only [←Matrix.mulVec_mulVec,Pi.sub_apply,Pi.smul_apply,Pi.zero_apply]
  change _ - ((100*256:ℤ)*_ - (900*256^2:ℤ)*_) = 0; linarith only [hh]
def replay (g : G) := packTest (grid g)
private def mat (g : G) : Mat (items g).length := Matrix.of fun i j => localZ ((items g).get i) ((items g).get j)
private lemma rows_grid (g : G) : rows (mat g) = grid g := by
  have e {α β : Type} (l : List α) (f : α → β) : l.map f = List.ofFn (fun i => f (l.get i)) := by apply List.ext_getElem <;> simp
  unfold rows grid; rw [e]; apply congrArg List.ofFn; funext i; exact (e (items g) (localZ ((items g).get i))).symm
attribute [local irreducible] items grade
set_option maxHeartbeats 600000 in
theorem replay_sound (g : G) (h : replay g = true) : poly (block g) = 0 := by
  let R := Matrix.reindexRingEquiv ℤ (enum g).symm
  have hm : R (block g) = mat g := by ext i j; change tfZ ((items g).get i) ((items g).get j) = localZ _ _; exact (localZ_eq _ _).symm
  have hz := packTest_sound (mat g) (by rwa [rows_grid])
  apply R.injective; change R.toRingHom (poly (block g)) = R.toRingHom 0; unfold poly; simp only [map_mul,map_sub,map_zero,map_zsmul]; have hm' : R.toRingHom (block g) = mat g := hm; rw [hm']; exact hz
end E6InstantonComplex.TraceGr
