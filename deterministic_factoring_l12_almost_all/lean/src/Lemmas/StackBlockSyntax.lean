import Lemmas.BinaryStackModel
namespace V7.Block
abbrev Mem (k : ℕ) := Fin k → List Bool
inductive Cmd (k : ℕ) where
  | nop | push (i : Fin k) (v : Bool)
  | seq (a b : Cmd k)
  | branch (take : Bool) (i : Fin k) (e z o : Cmd k)
  | loop (take : Bool) (i : Fin k) (z o : Cmd k)
inductive I (k : ℕ) (Q : Type) where
  | go (t : Q) | push (i : Fin k) (v : Bool) (t : Q)
  | test (take : Bool) (i : Fin k) (e z o : Q)
def I.map {k Q R} (f : Q → R) : I k Q → I k R
  | .go t => .go (f t) | .push i v t => .push i v (f t)
  | .test d i e z o => .test d i (f e) (f z) (f o)
@[simp] theorem I.map_map {k Q R S} (f : R → S) (g : Q → R) (u : I k Q) : I.map f (I.map g u) = I.map (f ∘ g) u := by cases u <;> rfl
def after {A X : Type} (x : X) (f : A → X) : Option A → X | none => x | some a => f a
def Site {k} : Cmd k → Type
  | .nop | .push .. => Unit
  | .seq a b => Sum (Site a) (Site b)
  | .branch _ _ e z o => Option (Sum (Site e) (Sum (Site z) (Site o)))
  | .loop _ _ z o => Option (Sum (Site z) (Site o))
@[instance_reducible] def siteFinite {k} : (c : Cmd k) → Fintype (Site c)
  | .nop | .push .. => inferInstanceAs (Fintype Unit)
  | .seq a b => by letI := siteFinite a; letI := siteFinite b; exact inferInstanceAs (Fintype (Sum (Site a) (Site b)))
  | .branch _ _ e z o => by letI := siteFinite e; letI := siteFinite z; letI := siteFinite o; exact inferInstanceAs (Fintype (Option (Sum (Site e) (Sum (Site z) (Site o)))))
  | .loop _ _ z o => by letI := siteFinite z; letI := siteFinite o; exact inferInstanceAs (Fintype (Option (Sum (Site z) (Site o))))
def entry {k} : (c : Cmd k) → Site c
  | .nop | .push .. => ()
  | .seq a _ => .inl (entry a)
  | .branch .. | .loop .. => none
def emit {k} : (c : Cmd k) → Site c → I k (Option (Site c))
  | .nop, _ => .go none
  | .push i v, _ => .push i v none
  | .seq a b, .inl t => (emit a t).map (fun p => some (after (.inr (entry b)) Sum.inl p))
  | .seq _ b, .inr t => (emit b t).map (Option.map Sum.inr)
  | .branch d i e z o, none => .test d i (some (some (.inl (entry e)))) (some (some (.inr (.inl (entry z))))) (some (some (.inr (.inr (entry o)))))
  | .branch _ _ e _ _, some (.inl t) => (emit e t).map (Option.map (some ∘ Sum.inl))
  | .branch _ _ _ z _, some (.inr (.inl t)) => (emit z t).map (Option.map (some ∘ Sum.inr ∘ Sum.inl))
  | .branch _ _ _ _ o, some (.inr (.inr t)) => (emit o t).map (Option.map (some ∘ Sum.inr ∘ Sum.inr))
  | .loop d i z o, none => .test d i none (some (some (.inl (entry z)))) (some (some (.inr (entry o))))
  | .loop _ _ z _, some (.inl t) => (emit z t).map (fun p => some (Option.map Sum.inl p))
  | .loop _ _ _ o, some (.inr t) => (emit o t).map (fun p => some (Option.map Sum.inr p))
def lower {k q} (hk : 0 < k) : I k (Fin q) → Op k q
  | .go t => .peek ⟨0,hk⟩ t t t
  | .push i b t => .push i b t
  | .test false i e z o => .peek i e z o
  | .test true i e z o => .pop i e z o
def Linked (P : StackProg) (c : Cmd P.k) (f : Site c → Fin P.q) (x : Fin P.q) := ∀ j, P.op (f j) = lower P.hk ((emit c j).map (after x f))
noncomputable def labels {α : Type} [Fintype α] (s : α) : α ≃ Fin (Fintype.card α) := by
  classical
  let e := Fintype.equivFin α
  exact e.trans (Equiv.swap (e s) ⟨0,Fintype.card_pos_iff.mpr ⟨s⟩⟩)
@[simp] theorem labelStart {α : Type} [Fintype α] (s : α) : (labels s s).val = 0 := by classical simp [labels]
instance labelsFinite {k} (c : Cmd k) : Fintype (Option (Site c)) := by letI := siteFinite c; infer_instance
noncomputable def lab {k} (c : Cmd k) := labels (some (entry c))
noncomputable def program {k} (hk : 0 < k) (c : Cmd k) : StackProg where
  k := k
  q := Fintype.card (Option (Site c))
  hk := hk
  hq := Fintype.card_pos_iff.mpr ⟨none⟩
  op := fun pc => match (lab c).symm pc with
    | none => .halt
    | some j => lower hk ((emit c j).map (lab c))
theorem programLinked {k} (hk : 0 < k) (c : Cmd k) : Linked (program hk c) c (lab c ∘ some) (lab c none) := by
  intro j
  change (match (lab c).symm (lab c (some j)) with | none => Op.halt | some t => lower hk ((emit c t).map (lab c t |> fun _ => lab c))) = _
  rw [Equiv.symm_apply_apply]
  have he : after (lab c none) (lab c ∘ some) = lab c := by funext p; cases p <;> rfl
  exact congrArg (fun F => lower hk ((emit c j).map F)) he.symm
end V7.Block
