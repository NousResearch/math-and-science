import Lemmas.RelQuarticCover
import Lemmas.RelQuarticPivots
import Lemmas.SplitThreeCert
namespace F4Sp3Sp1InstantonComplex.RelQ
open ZRows
noncomputable section
abbrev pk (j : J) := piv j.val % 1048576
private lemma facts' (j : J) : (((((digit (pk j) 0 < digit (pk j) 1 ∧ digit (pk j) 1 < digit (pk j) 2 ∧ digit (pk j) 2 < digit (pk j) 3 ∧ digit (pk j) 3 < 28) ∧ order (pk j) = piv j.val) ∧ (piv j.val < piv (j.val+1) ∨ j.val = 8035)) ∧ checkPivot (bRow j.val) (piv j.val) id = true) ∧ hits (pk j) 21 = (decide (6820 ≤ j.val ∧ j.val < 7416 ∨ 8012 ≤ j.val))) ∧ hits (pk j) 27 = decide (7416 ≤ j.val) := by
  simpa only [goodp,pk,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] using all_pivots j
private def coord (j : J) (l : Fin 4) : U := Fin.ofNat 28 (digit (pk j) l.val)
private lemma co_spec (j:J) (l:Fin 4) : (coord j l).val = digit (pk j) l.val := by
  obtain ⟨h0,h1,h2,h3⟩ := (facts' j).1.1.1.1.1
  change digit (pk j) l.val % 28 = _; apply Nat.mod_eq_of_lt; fin_cases l <;> dsimp only <;> omega
private def tp (j : J) : IncTuple 4 := ⟨coord j,Fin.strictMono_iff_lt_succ.mpr (by intro l; obtain ⟨h0,h1,h2,_⟩ := (facts' j).1.1.1.1.1; change (coord j l.castSucc).val < (coord j l.succ).val; rw [co_spec,co_spec]; fin_cases l <;> assumption)⟩
private lemma pack_spec (j : J) : tk (tp j) = pk j := by
  change 32768*(coord j 0).val+1024*(coord j 1).val+32*(coord j 2).val+(coord j 3).val = pk j
  simp only [co_spec]; have hb : pk j < 1048576 := Nat.mod_lt _ (by decide)
  generalize he : pk j = k at *; dsimp [digit]; omega
private lemma ht (j:J) (d : U) : hasI d (tp j) ↔ hits (pk j) d.val = true := by
  have hk := pack_spec j
  have hd (a b c e : U) : hits (FourSyz.key4 a b c e) d.val = true ↔ a=d ∨ b=d ∨ c=d ∨ e=d := by
    simp only [hits,FourSyz.key4,Bool.or_eq_true,beq_iff_eq,Fin.ext_iff]; have := a.isLt; have := b.isLt; have := c.isLt; have := e.isLt; omega
  rw [←hk]; change (∃ l,coord j l=d) ↔ hits (FourSyz.key4 _ _ _ _) d.val = true; rw [hd]; constructor
  · rintro ⟨l,h⟩; fin_cases l <;> tauto
  · rintro (h|h|h|h); exact ⟨0,h⟩; exact ⟨1,h⟩; exact ⟨2,h⟩; exact ⟨3,h⟩
private lemma adj (i : Fin 8035) : piv i.castSucc.val < piv i.succ.val := by
  have H := (facts' i.castSucc).1.1.1.2; exact H.resolve_right (by change i.val ≠ 8035; omega)
private lemma diag (j:J) : vk j (tp j) ≠ 0 := by
  change val _ (order (tk (tp j))) ≠ 0
  rw [pack_spec,(facts' j).1.1.1.1.2]; exact of_decide_eq_true (Bool.and_eq_true_iff.mp (facts' j).1.1.2).1
private lemma tri (i j : J) (h : i < j) : vk j (tp i) = 0 := by
  have hp : StrictMono (fun a : J => piv a.val) := Fin.strictMono_iff_lt_succ.mpr adj
  change val _ (order (tk (tp i))) = 0
  rw [pack_spec,(facts' i).1.1.1.1.2]; exact C3Sparse.lower_zero _ _ _ (Bool.and_eq_true_iff.mp (facts' j).1.1.2).2 (hp h)
private lemma prop21 (j : {j : J // hasI 21 (tp j)}) : 6820 ≤ j.val.val ∧ j.val.val < 7416 ∨ 8012 ≤ j.val.val := by
  have h : hits (pk j.val) 21 = true := (ht j.val 21).mp j.property; rw [(facts' j.val).1.2] at h; exact of_decide_eq_true h
private lemma prop27 (j : {j : J // hasI 27 (tp j)}) : 7416 ≤ j.val.val := by
  have h : hits (pk j.val) 27 = true := (ht j.val 27).mp j.property; rw [(facts' j.val).2] at h; exact of_decide_eq_true h
private lemma count21 : Fintype.card {j : J // hasI 21 (tp j)} ≤ 620 := by
  let f (j : {j : J // hasI 21 (tp j)}) : Fin 620 := ⟨if j.val.val<7416 then j.val.val-6820 else j.val.val-8012+596,by have := prop21 j; split_ifs <;> omega⟩
  have hf : Function.Injective f := by
    intro a b h; apply Subtype.ext; apply Fin.ext; have e := congrArg Fin.val h; change (if a.val.val<7416 then _ else _) = (if b.val.val<7416 then _ else _) at e
    have := prop21 a; have := prop21 b; split_ifs at e <;> omega
  simpa using Fintype.card_le_of_injective f hf
private lemma count27 : Fintype.card {j : J // hasI 27 (tp j)} ≤ 620 := by
  let f (j : {j : J // hasI 27 (tp j)}) : Fin 620 := ⟨j.val.val-7416,by omega⟩
  have hf : Function.Injective f := by
    intro a b h; apply Subtype.ext; apply Fin.ext; have e := congrArg Fin.val h; change a.val.val-7416=b.val.val-7416 at e
    have := prop27 a; have := prop27 b; omega
  simpa using Fintype.card_le_of_injective f hf
theorem relative_of_rows (h : ∀ i : Fin 9072, rowTest i = true) : ∀ i : U, 2305 ≤ cRank C4a (Pi.single i 1) := quartic_orbit_iff.mpr ⟨filtered_bound 21 vk tp (cover_of_rows h) diag tri count21,filtered_bound 27 vk tp (cover_of_rows h) diag tri count27⟩
end
end F4Sp3Sp1InstantonComplex.RelQ
