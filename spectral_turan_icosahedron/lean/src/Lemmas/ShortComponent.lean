import Lemmas.PathReorder
import Lemmas.IcoBase
open scoped Classical
private def PathIn {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (t : ℕ) := ∃ p : Fin (t+1) ↪ Fin n, (∀ i, p i ∈ S) ∧ ∀ j : Fin t, G.Adj (p j.castSucc) (p j.succ)
private theorem extendPath {n t : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (p : Fin (t+1) ↪ Fin n) (hp : ∀ j : Fin t, G.Adj (p j.castSucc) (p j.succ)) (hs : ∀ i, p i ∈ S) {w : Fin n} (hw : w ∈ S) (hed : G.Adj w (p 0)) (hnew : ∀ i, w ≠ p i) : PathIn G S (t+1) := by
  let q : Fin (t+2) → Fin n := Fin.cons w p
  have qi : Function.Injective q := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp
    · intro he; exact False.elim (hnew _ he)
    · intro he; exact False.elim (hnew _ he.symm)
    · intro he; exact congrArg Fin.succ (p.injective he)
  refine ⟨⟨q,qi⟩, ?_, ?_⟩
  · intro i; cases i using Fin.cases
    · exact hw
    · exact hs _
  · intro j; cases j using Fin.cases
    · exact hed
    · exact hp _

theorem icoShortComponent {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) (hne : S.Nonempty) (h : ¬ ∃ f : Fin 6 ↪ Fin n, ∀ j : Fin 5, G.Adj (f j.castSucc) (f j.succ)) (hd : ∀ v ∈ S, 3 ≤ (S.filter (G.Adj v)).card) : ∃ T ⊆ S, T.Nonempty ∧ T.card ≤ 5 ∧ ∀ v ∈ T, ∀ w ∈ S, G.Adj v w → w ∈ T := by
  classical
  let F := (Finset.range 5).filter (PathIn G S)
  have non : F.Nonempty := by
    obtain ⟨v,hv⟩ := hne
    refine ⟨0, Finset.mem_filter.mpr ⟨by decide, ⟨⟨fun _ => v, fun a b _ => Fin.ext (by omega)⟩,fun _ => hv,fun j => Fin.elim0 j⟩⟩⟩
  let t := F.max' non
  have htF : t ∈ F := F.max'_mem non
  have ht : t < 5 := Finset.mem_range.mp (Finset.mem_filter.mp htF).1
  obtain ⟨p,hps,hpa⟩ := (Finset.mem_filter.mp htF).2
  have cannot : ¬ PathIn G S (t+1) := by
    intro he
    by_cases hlt : t+1 < 5
    · have ha : t+1 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,he⟩
      have hh : t+1 ≤ t := F.le_max' _ ha
      omega
    · have eq : t+1=5 := by omega
      rw [eq] at he
      obtain ⟨f,_,had⟩ := he
      exact h ⟨f,had⟩
  have closed (q : Fin (t+1) ↪ Fin n) (hs : ∀ i, q i ∈ S) (ha : ∀ j : Fin t, G.Adj (q j.castSucc) (q j.succ)) (w : Fin n) (hw : w ∈ S) (he : G.Adj (q 0) w) : ∃ l, q l = w := by
    by_contra! hh
    exact cannot (extendPath q ha hs hw he.symm (fun i => (hh i).symm))
  have first := closed p hps hpa
  let r : Fin (t+1) ↪ Fin n := ⟨p ∘ Fin.rev,p.injective.comp Fin.rev_injective⟩
  have revpath (j : Fin t) : G.Adj (r j.castSucc) (r j.succ) := by simpa [r,Fin.rev_castSucc,Fin.rev_succ] using (hpa j.rev).symm
  have last (w : Fin n) (hw : w ∈ S) (he : G.Adj (p (Fin.last t)) w) : ∃ l, p l = w := by
    obtain ⟨l,hl⟩ := closed r (fun i => hps i.rev) revpath w hw (by simpa [r] using he)
    exact ⟨l.rev,hl⟩
  let A := Finset.univ.filter (fun j : Fin t => G.Adj (p 0) (p j.succ))
  let B := Finset.univ.filter (fun j : Fin t => G.Adj (p (Fin.last t)) (p j.castSucc))
  have haa : S.filter (G.Adj (p 0)) ⊆ A.image (fun j : Fin t => p j.succ) := by
    intro w hw
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hw
    obtain ⟨l,rfl⟩ := first w hs he
    rcases l.eq_zero_or_eq_succ with rfl | ⟨j,rfl⟩
    · exact (he.ne rfl).elim
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩
  have hbb : S.filter (G.Adj (p (Fin.last t))) ⊆ B.image (fun j : Fin t => p j.castSucc) := by
    intro w hw
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hw
    obtain ⟨l,rfl⟩ := last w hs he
    rcases l.eq_castSucc_or_eq_last with ⟨j,rfl⟩ | rfl
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩
    · exact (he.ne rfl).elim
  let T := Finset.univ.map p
  have memT (i) : p i ∈ T := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have less (x : Fin n) (hx : x ∈ T) : ∃ i, p i=x := by obtain ⟨i,_,h⟩ := Finset.mem_map.mp hx; exact ⟨i,h⟩
  refine ⟨T, fun x hx => by obtain ⟨i,rfl⟩ := less x hx; exact hps i, ⟨_,memT 0⟩, by simpa [T] using (show t+1 ≤ 5 by omega), ?_⟩
  intro x hx w hw he
  obtain ⟨i,rfl⟩ := less x hx
  obtain ⟨q,h0,hq,hqpath⟩ := icoShortRotate ht G p hpa ((hd _ (hps 0)).trans ((Finset.card_le_card haa).trans Finset.card_image_le)) ((hd _ (hps _)).trans ((Finset.card_le_card hbb).trans Finset.card_image_le)) i
  have qmem (k) : q k ∈ T := by obtain ⟨l,hl⟩ := hq k; rw [hl]; exact memT l
  obtain ⟨l,rfl⟩ := closed q (fun k => by obtain ⟨m,e⟩ := hq k; rw [e]; exact hps m) hqpath w hw (h0 ▸ he)
  exact qmem l
