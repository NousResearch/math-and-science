import Lemmas.HoleParityLoad
import Lemmas.HoleCanonical
open Finset
open scoped Classical

theorem srHoleConstantLoad {F K : Type} [Field F] [Fintype F] (hq : 5 < Fintype.card F) (a b : Fˣ → K) (h : ∀ i j, a i=a j ∨ b i=b j) : if Even (Fintype.card F) then (Fintype.card F-2)^2 ≤ 2*SRload a b else (Fintype.card F-1)*(Fintype.card F-3) ≤ 4*SRload a b := by
  classical
  have H := srHolePencilCounts a b univ (fun i _ j _ => h i j)
  rw [card_univ] at H
  have hu := Fintype.card_eq_card_units_add_one F
  split_ifs with he
  · apply srHoleBalance he (s:=Fintype.card Fˣ) (t:=0) (by omega) (by simpa using H)
  · exact srHoleOddSize hq (s:=Fintype.card Fˣ) (by omega) H

theorem srHolePlaneAssembly (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (hq : 5 < Fintype.card F) (a b : Fˣ → K) (hg : SRgood F K a b) (dich : (∀ i j, a i=a j) ∨ (∀ i j, b i=b j) ∨ (SRflat F K a ∧ SRflat F K b)) (oddArc : Odd (Fintype.card F) → ∀ f : Fˣ → F, SRarc f → ∃ A B C : F, (∀ u : Fˣ, f u=A*(u:F)^2+B*(u:F)+C) ∨ (∀ u : Fˣ, f u=A*(u:F)+B+C/(u:F))) : if Even (Fintype.card F) then (Fintype.card F-2)^2 ≤ 2*SRload a b else (Fintype.card F-1)*(Fintype.card F-3) ≤ 4*SRload a b := by
  by_cases ha : ∀ i j, a i=a j
  · exact srHoleConstantLoad hq a b (fun i j => Or.inl (ha i j))
  by_cases hb : ∀ i j, b i=b j
  · exact srHoleConstantLoad hq a b (fun i j => Or.inr (hb i j))
  obtain ⟨fa,fb⟩ := (dich.resolve_left ha).resolve_left hb
  obtain ⟨r,x,y,hx,hy,H⟩ := srHoleCanonical hd a b hg fa fb ha hb
  exact srHoleParityLoad hq a b r x y hx hy H oddArc
