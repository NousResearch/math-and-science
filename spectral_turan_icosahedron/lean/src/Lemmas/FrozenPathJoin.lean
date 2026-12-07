import Lemmas.IcoBase
open SpectralTuranIcosahedron
private abbrev Role := Fin 6 ⊕ (Fin 3 ⊕ Fin 3)
private def role : Fin 12 → Role := ![.inr (.inl 0), .inr (.inr 0), .inl 0, .inr (.inr 1), .inl 4, .inl 5, .inr (.inl 1), .inl 1, .inr (.inl 2), .inl 3, .inr (.inr 2), .inl 2]
private def links : Role → Role → Bool
  | .inl i, .inl j => decide (∃ k : Fin 5, (i = k.castSucc ∧ j = k.succ) ∨ (j = k.castSucc ∧ i = k.succ))
  | .inr (.inl _), .inr (.inl _) => false
  | .inr (.inr _), .inr (.inr _) => false
  | _, _ => true
private theorem role_inj : Function.Injective role := by
  change ∀ a b : Fin 12, role a = role b → a = b
  decide
private theorem role_links : ∀ a b : Fin 12, icosaAdj a b = true → links (role a) (role b) = true := by decide

theorem icoFrozenPathJoin {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin 6 ↪ Fin n) (b c : Fin 3 ↪ Fin n)
    (hp : ∀ k : Fin 5, G.Adj (p k.castSucc) (p k.succ))
    (hpb : ∀ i j, G.Adj (p i) (b j)) (hpc : ∀ i j, G.Adj (p i) (c j))
    (hbc : ∀ i j, G.Adj (b i) (c j)) : SpectralTuranIcosahedron.ContainsIcosahedron G := by
  let F : Role → Fin n := Sum.elim p (Sum.elim b c)
  have hF : Function.Injective F := by
    rintro (i | (i|i)) (j | (j|j)) e
    · exact congrArg Sum.inl (p.injective e)
    · exact (G.ne_of_adj (hpb i j) e).elim
    · exact (G.ne_of_adj (hpc i j) e).elim
    · exact (G.ne_of_adj (hpb j i) e.symm).elim
    · exact congrArg (fun x : Fin 3 => (Sum.inr (Sum.inl x) : Role)) (b.injective e)
    · exact (G.ne_of_adj (hbc i j) e).elim
    · exact (G.ne_of_adj (hpc j i) e.symm).elim
    · exact (G.ne_of_adj (hbc j i) e.symm).elim
    · exact congrArg (fun x : Fin 3 => (Sum.inr (Sum.inr x) : Role)) (c.injective e)
  have hlink : ∀ u v, links u v = true → G.Adj (F u) (F v) := by
    rintro (i | (i|i)) (j | (j|j)) h
    · rcases of_decide_eq_true h with ⟨k, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact hp k
      · exact (hp k).symm
    · exact hpb i j
    · exact hpc i j
    · exact (hpb j i).symm
    · contradiction
    · exact hbc i j
    · exact (hpc j i).symm
    · exact (hbc j i).symm
    · contradiction
  exact ⟨F ∘ role, hF.comp role_inj, fun a b hab => hlink _ _ (role_links a b hab.2)⟩
