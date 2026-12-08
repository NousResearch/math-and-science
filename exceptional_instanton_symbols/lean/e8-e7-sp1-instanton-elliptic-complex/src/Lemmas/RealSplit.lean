import Lemmas.DictSpan
import Lemmas.DictSL
import Lemmas.DictFour
import Lemmas.DictTail
namespace E8E7Sp1InstantonComplex
open Transport.Dict
private theorem family_cover : Cover := by
  intro g
  by_cases h : g.val < 7
  · exact Or.inl (cartan g h)
  by_cases h' : g.val < 63
  · let k : Fin 28 := ⟨(g.val-7)/2, by omega⟩
    let a : G := ⟨7+2*k.val, by have := k.isLt; omega⟩
    let b : G := ⟨8+2*k.val, by have := k.isLt; omega⟩
    refine Or.inr ⟨a,b,1,by norm_num,by dsimp [a,b]; omega,?_,sl28 a b k rfl rfl⟩
    by_cases hm : (g.val-7)%2=0
    · left; apply Fin.ext; dsimp [a,k]; omega
    · right; apply Fin.ext; dsimp [b,k]; omega
  by_cases h'' : g.val < 133
  · let k : Fin 35 := ⟨(g.val-63)/2, by omega⟩
    let a : G := ⟨63+2*k.val, by have := k.isLt; omega⟩
    let b : G := ⟨64+2*k.val, by have := k.isLt; omega⟩
    refine Or.inr ⟨a,b,fourSign k,by rcases sgPM k with hh|hh <;> rw [hh] <;> norm_num,by dsimp [a,b]; omega,?_,four35 a b k rfl rfl⟩
    by_cases hm : (g.val-63)%2=0
    · left; apply Fin.ext; dsimp [a,k]; omega
    · right; apply Fin.ext; dsimp [b,k]; omega
  by_cases h3 : g.val=133
  · have hh : g=(133:G) := Fin.ext h3; exact Or.inl (hh ▸ spTail.1)
  · refine Or.inr ⟨134,135,1,by norm_num,by decide,?_,spTail.2⟩
    have hl := g.isLt
    by_cases h4 : g.val=134
    · exact Or.inl (Fin.ext h4)
    · right; apply Fin.ext; change g.val=135; omega

theorem real_split (h : CompactCongruence) : SplitBridge := toBridge family_cover h
end E8E7Sp1InstantonComplex
