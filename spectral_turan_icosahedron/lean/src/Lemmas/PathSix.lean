import Lemmas.ShortComponent
import Lemmas.IcoBase
open scoped Classical
theorem icoPathSixDegreeBound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : ¬ ∃ f : Fin 6 ↪ Fin n, ∀ j : Fin 5, G.Adj (f j.castSucc) (f j.succ)) (S : Finset (Fin n)) : (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ 4*S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    by_cases low : ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 2
    · obtain ⟨v,hv,hvdeg⟩ := low
      let E := S.erase v
      have hind := ih E (Finset.erase_ssubset hv)
      have hvE : v ∉ E := Finset.notMem_erase _ _
      have ins : insert v E = S := Finset.insert_erase hv
      have deg (u : Fin n) : (S.filter (G.Adj u)).card = (E.filter (G.Adj u)).card + (if G.Adj v u then 1 else 0) := by
        rw [← ins,Finset.filter_insert]
        by_cases ha : G.Adj u v
        · simp [ha,ha.symm, hvE]
        · have hb : ¬G.Adj v u := fun h => ha h.symm
          simp [ha,hb]
      have extra : (∑ u ∈ E, if G.Adj v u then 1 else 0) = (E.filter (G.Adj v)).card := Finset.sum_boole ..
      have ev : (E.filter (G.Adj v)).card = (S.filter (G.Adj v)).card := by simpa using (deg v).symm
      have hsum : (∑ u ∈ S, (S.filter (G.Adj u)).card) = (∑ u ∈ E, (E.filter (G.Adj u)).card) + 2*(S.filter (G.Adj v)).card := by
        rw [← S.sum_erase_add (fun u => (S.filter (G.Adj u)).card) hv]
        change (∑ u ∈ E, (S.filter (G.Adj u)).card) + _ = _
        conv_lhs => lhs; enter [2,u]; rw [deg]
        rw [Finset.sum_add_distrib,extra,ev]; omega
      have hc : E.card + 1 = S.card := by rw [← ins,Finset.card_insert_of_notMem hvE]
      omega
    · push Not at low
      obtain ⟨T,hTS,ht,hsmall,hcl⟩ := icoShortComponent G S hne h (fun u hu => by have := low u hu; omega)
      let E := S \ T
      have hind := ih E (Finset.sdiff_ssubset hTS ht)
      have hc : E.card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
      have esame (u : Fin n) (hu : u ∈ E) : S.filter (G.Adj u) = E.filter (G.Adj u) := by
        ext v
        simp only [Finset.mem_filter,Finset.mem_sdiff,E]
        constructor
        · rintro ⟨hs,he⟩; exact ⟨⟨hs,fun ht => (Finset.mem_sdiff.mp hu).2 (hcl _ ht _ (Finset.mem_sdiff.mp hu).1 he.symm)⟩,he⟩
        · tauto
      have tsmall (u : Fin n) (hu : u ∈ T) : (S.filter (G.Adj u)).card ≤ 4 := by
        have hs : S.filter (G.Adj u) ⊆ T.erase u := by
          intro v hv; obtain ⟨hs,he⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_erase.mpr ⟨he.ne.symm,hcl _ hu _ hs he⟩
        have := Finset.card_le_card hs
        rw [Finset.card_erase_of_mem hu] at this
        omega
      have hs := Finset.sum_sdiff (f := fun u => (S.filter (G.Adj u)).card) hTS
      change (∑ u ∈ E, (S.filter (G.Adj u)).card) + _ = _ at hs
      rw [Finset.sum_congr rfl (fun u hu => congrArg Finset.card (esame u hu))] at hs
      have hh : (∑ u ∈ T, (S.filter (G.Adj u)).card) ≤ T.card * 4 := by simpa using Finset.sum_le_sum tsmall
      omega

theorem icoPathSix {n : ℕ} (G : SimpleGraph (Fin n)) (h : ¬ ∃ f : Fin 6 ↪ Fin n, ∀ j : Fin 5, G.Adj (f j.castSucc) (f j.succ)) : icoInt G (fun _ => 0) Finset.univ ≤ 2*n := by
  classical
  have hh := icoPathSixDegreeBound G h Finset.univ
  have hr : (∑ v : Fin n, ((Finset.univ.filter (G.Adj v)).card : ℝ)) ≤ 4*n := by exact_mod_cast (by simpa using hh : (∑ v : Fin n, (Finset.univ.filter (G.Adj v)).card) ≤ 4*n)
  simp [icoInt]; linarith
