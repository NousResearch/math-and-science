import Lemmas.CentralFourier
namespace E8So16InstantonComplex.Central
open private decode from Lemmas.XorCoordinates
open QuarticSparse
noncomputable section
abbrev G := Fin 120
def seedG (j : Fin 36) : G := if j.val<8 then ⟨j.val,by omega⟩ else Fin.ofNat 120 (8+4*(j.val-8)+3)
def seedB (g : G) : A := partner W g 0
def seed (j : Fin 36) := Filter (wedgeCol 2 (0,seedB (seedG j),seedG j))
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
private lemma smallCheck : ∀ g : G, (∀ i, 0 < (quarticRelMass g i).val) → ∃ j, seedG j = g := by decide +kernel
lemma anchor (b : A) (g : G) : Filter (wedgeCol 2 (0,b,g)) = 0 ∨ ∃ j, Filter (wedgeCol 2 (0,b,g)) = seed j := by
  by_cases hb : b=0
  · subst b; left; funext t; simp only [Filter,rowFilter,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply]; split_ifs; · exact (wedgeCol_two_entryZ t 0 0 g).trans (by rw [quarticEntryZ_diag,Int.cast_zero])
    · rfl
  have lt0 : 0 < b := lt_of_le_of_ne (Fin.zero_le b) (Ne.symm hb)
  let col : QuarticColumn := (⟨(0,b),lt0⟩,g)
  by_cases hw : quarticColWeight col = W
  · have e (i) : bit 0 i + bit b i + (quarticRelMass g i).val = (2:ℕ) := by rw [bit_eq,bit_eq]; exact congrArg Fin.val (congrFun hw i)
    have he : b = seedB g := by
      have h (i) : need W g i - bit 0 i = bit b i := by have := e i; unfold need; change 2 - _ - _ = _; omega
      unfold seedB partner; rw [show (fun i => need W g i - bit 0 i) = bit b from funext h,pack_bits,decode]
    obtain ⟨j,rfl⟩ := smallCheck g (by intro i; have := e i; have hb : bit b i < 2 := Nat.mod_lt _ (by decide); have h0 : bit 0 i = 0 := (by decide +kernel : ∀ i, bit 0 i = 0) i; omega)
    exact Or.inr ⟨j,by rw [he]; rfl⟩
  · left; funext t; simp only [Filter,rowFilter,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply]
    split_ifs with h; · by_contra hn; apply hw; funext i; exact Fin.ext ((quarticColumn_mass col t hn i).symm.trans (h.2 i))
    · rfl
lemma axis_trans (m a : A) : pullOne (xorChange m) (axis a) = axis (xorIdx m a) := by
  funext i; unfold pullOne; rw [xorChange_basis,Module.Basis.constr_basis]
  have e : xorIdx m i = a ↔ i = xorIdx m a := ⟨fun h => (xorIdx_twice m i).symm.trans (congrArg (xorIdx m) h),fun h => by rw [h,xorIdx_twice]⟩
  simp [axis,Pi.single_apply,e]
lemma pull_col (a b : A) (g : G) : ∃ (g' : G) (z : ℂ), T a (Filter (wedgeCol 2 (a,b,g))) = z • Filter (wedgeCol 2 (0,xorIdx a b,g')) := by
  have ha : xorIdx a a = 0 := by simp [xorIdx,unmask]
  obtain ⟨g',z,h⟩ := xor_splitForm a g
  refine ⟨g',z,?_⟩; rw [← LinearMap.comp_apply,filter_comm,LinearMap.comp_apply]
  change Filter (pullForms (xorChange a) 4 (cwedge 3 (axis a) (cwedge 2 (axis b) (splitForm g)))) = _
  rw [pullForms_wedge,pullForms_wedge,axis_trans,axis_trans,ha,h,map_smul,map_smul,map_smul]; rfl
lemma T_sq (a : A) (u : Space) : T a (T a u) = u := by rw [T_add,show xorIdx a a = 0 by simp [xorIdx,unmask],T_zero]
lemma P_translate (c m : A) (u : Space) : P c (T m u) = ch c m • P c u := by
  rw [← eigen]; simp only [P_apply,map_smul,map_sum,T_add]; congr 1; apply Finset.sum_congr rfl; intro n _; rw [show xorIdx n m = xorIdx m n by simp only [xorIdx,Nat.xor_comm]]
theorem sector_seeds (c : A) : Sector c = Submodule.span ℂ (Set.range fun j => P c (seed j)) := by
  let S := Submodule.span ℂ (Set.range fun j => P c (seed j))
  have e : I = Submodule.span ℂ (Set.range fun g => Filter (wedgeCol 2 g)) := projected_columns 2 _
  apply le_antisymm
  · change I.map (P c) ≤ S; rw [e,Submodule.map_span]; apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨⟨a,b,g⟩,rfl⟩,rfl⟩
    obtain ⟨g',z,h⟩ := pull_col a b g
    change P c (Filter (wedgeCol 2 (a,b,g))) ∈ S
    rw [← T_sq a (Filter (wedgeCol 2 (a,b,g))),P_translate,h,map_smul]
    apply S.smul_mem; apply S.smul_mem; rcases anchor (xorIdx a b) g' with h|⟨j,h⟩
    · rw [h,map_zero]; exact S.zero_mem
    · rw [h]; exact Submodule.subset_span ⟨j,rfl⟩
  · apply Submodule.span_le.mpr; rintro _ ⟨j,rfl⟩; apply Submodule.mem_map_of_mem; rw [e]; exact Submodule.subset_span ⟨_,rfl⟩
end
end E8So16InstantonComplex.Central
