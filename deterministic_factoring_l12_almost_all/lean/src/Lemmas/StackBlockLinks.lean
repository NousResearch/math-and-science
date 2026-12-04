import Lemmas.StackBlockSyntax
namespace V7.Block
variable {P : StackProg} {x : Fin P.q}
theorem subLink {c a : Cmd P.k} {f : Site c → Fin P.q} (h : Linked P c f x) (g : Site a → Site c) (l : Option (Site a) → Option (Site c)) (y : Fin P.q) (he : ∀ t, emit c (g t) = (emit a t).map l) (hl : ∀ p, after x f (l p) = after y (f ∘ g) p) : Linked P a (f ∘ g) y := by
  intro t
  rw [Function.comp_apply, h, he, I.map_map]
  exact congrArg (fun G => lower P.hk ((emit a t).map G)) (funext hl)
theorem seqLinks {a b : Cmd P.k} {f : Site (.seq a b) → Fin P.q} (h : Linked P (.seq a b) f x) : Linked P a (f ∘ Sum.inl) (f (.inr (entry b))) ∧ Linked P b (f ∘ Sum.inr) x := by
  constructor
  · apply subLink h Sum.inl (fun p => some (after (.inr (entry b)) Sum.inl p)) _ (fun _ => rfl); intro p; cases p <;> rfl
  · apply subLink h Sum.inr (Option.map Sum.inr) _ (fun _ => rfl); intro p; cases p <;> rfl
abbrev be {A B C : Type} : A → Option (Sum A (Sum B C)) := some ∘ Sum.inl
abbrev bz {A B C : Type} : B → Option (Sum A (Sum B C)) := some ∘ Sum.inr ∘ Sum.inl
abbrev bo {A B C : Type} : C → Option (Sum A (Sum B C)) := some ∘ Sum.inr ∘ Sum.inr
abbrev lz {A B : Type} : A → Option (Sum A B) := some ∘ Sum.inl
abbrev lo {A B : Type} : B → Option (Sum A B) := some ∘ Sum.inr
theorem branchLinks {d i e z o} {f : Site (.branch d i e z o : Cmd P.k) → Fin P.q} (h : Linked P (.branch d i e z o) f x) : Linked P e (f ∘ be) x ∧ Linked P z (f ∘ bz) x ∧ Linked P o (f ∘ bo) x := by
  refine ⟨?_,?_,?_⟩
  · apply subLink h be (Option.map be) _ (fun _ => rfl); intro p; cases p <;> rfl
  · apply subLink h bz (Option.map bz) _ (fun _ => rfl); intro p; cases p <;> rfl
  · apply subLink h bo (Option.map bo) _ (fun _ => rfl); intro p; cases p <;> rfl
theorem loopLinks {d i z o} {f : Site (.loop d i z o : Cmd P.k) → Fin P.q} (h : Linked P (.loop d i z o) f x) : Linked P z (f ∘ lz) (f none) ∧ Linked P o (f ∘ lo) (f none) := by
  constructor
  · apply subLink h lz (fun p => some (Option.map Sum.inl p)) _ (fun _ => rfl); intro p; cases p <;> rfl
  · apply subLink h lo (fun p => some (Option.map Sum.inr p)) _ (fun _ => rfl); intro p; cases p <;> rfl
end V7.Block
