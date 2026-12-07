import Lemmas.RepairRootPad
import Lemmas.OrdinaryPathPad
import Lemmas.PathSix
open scoped Classical
noncomputable section

def icoRepairColor {n : ℕ} (c : Fin n → Fin 3) (p q z : Fin n) : Fin 5 := if z = p then 0 else if z = q then 1 else Fin.natAdd 2 (c z)

def icoRepairLoss {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (p q : Fin n) : SimpleGraph (Fin n) where
  Adj i j := G.Adj i j ∧ icoRepairColor c p q i = icoRepairColor c p q j
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def icoRepairZ {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin n) : Finset (Fin n) := Finset.univ.filter (fun z => z ≠ p ∧ z ≠ q ∧ ¬G.Adj p z ∧ ¬G.Adj q z)

theorem icoRepairLossBound {n d : ℕ} (G : SimpleGraph (Fin n)) (hf : icoFree G) (c : Fin n → Fin 3) (P : Fin 3 → Finset (Fin n)) (p q : Fin n) (hpq : p ≠ q) (hc : ∀ a w, w ∈ P a → c w = a) (hbig : ∀ a, 12*(d+1) < (P a).card) (hmiss : ∀ a z, (z = p ∨ z = q ∨ c z ≠ a) → ((P a).filter (fun w => ¬G.Adj z w)).card ≤ d) : let L := icoRepairLoss G c p q; let Z := icoRepairZ G p q; (∀ i j, L.Adj i j → ¬G.Adj p q ∧ i ∈ Z ∧ j ∈ Z) ∧ (∑ i ∈ Z, (Z.filter (L.Adj i)).card) ≤ 4*Z.card := by
  let L := icoRepairLoss G c p q
  let Z := icoRepairZ G p q
  have ord (i j) (h : L.Adj i j) : i ≠ p ∧ i ≠ q ∧ j ≠ p ∧ j ≠ q ∧ c i = c j := by
    obtain ⟨he,h⟩ := h
    have hij := he.ne
    have hh := congrArg Fin.val h
    unfold icoRepairColor at hh
    split_ifs at hh <;> simp_all [Fin.natAdd] <;> omega
  have exclude (i j : Fin n) (h : L.Adj i j) : ¬G.Adj p q ∧ ¬G.Adj p j ∧ ¬G.Adj q j := by
    obtain ⟨hip,hiq,hjp,hjq,hcol⟩ := ord i j h
    have a := fun hcase => hf (icoRepairRootPad G c P p q i j hpq hip hiq hjp hjq hcol h.1 hcase hc hbig hmiss)
    have b : ¬G.Adj p j := fun hh => hf (icoRepairRootPad G c P q p i j hpq.symm hiq hip hjq hjp hcol h.1 (Or.inr hh) hc hbig (fun a z hz => hmiss a z (by tauto)))
    exact ⟨fun h => a (Or.inl h),b,fun h => a (Or.inr h)⟩
  refine ⟨?_,icoPathSixDegreeBound L ?_ Z⟩
  · intro i j h
    obtain ⟨hip,hiq,hjp,hjq,_⟩ := ord i j h
    have a := exclude i j h
    have b := exclude j i h.symm
    exact ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip,hiq,b.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjp,hjq,a.2⟩⟩
  · rintro ⟨f,hfpath⟩
    have color : ∀ k : Fin 6, c (f k) = c (f 0) := by
      intro k; induction k using Fin.induction with
      | zero => rfl
      | succ k ih => exact ((ord _ _ (hfpath k)).2.2.2.2).symm.trans ih
    have others : ∀ a : Fin 3, ∃ b e : Fin 3, b ≠ a ∧ e ≠ a ∧ e ≠ b := by decide
    obtain ⟨b,e,hba,hea,heb⟩ := others (c (f 0))
    exact hf (icoOrdinaryPathPad G f (P b) (P e) (fun k => (hfpath k).1) (by have := hbig b; omega) (by have := hbig e; omega) (fun i => hmiss _ _ (Or.inr (Or.inr (by rw [color]; exact hba.symm)))) (fun i => hmiss _ _ (Or.inr (Or.inr (by rw [color]; exact hea.symm)))) (fun w hw => hmiss _ _ (Or.inr (Or.inr (by rw [hc b w hw]; exact heb.symm)))))
