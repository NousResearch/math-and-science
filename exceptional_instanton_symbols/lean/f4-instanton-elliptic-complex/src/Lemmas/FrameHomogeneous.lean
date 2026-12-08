import Lemmas.FrameRational
namespace F4InstantonComplex
namespace FrameCert
def At (h k : ℕ) (v : ℚ) : Prop := v = 0 ∨ h = k
private theorem az {h k} : At h k 0 := Or.inl rfl
private theorem aa {h k x y} (hx : At h k x) (hy : At h k y) : At h k (x+y) := by rcases hx with e|e <;> rcases hy with f|f <;> simp_all [At]
private theorem an {h k x} (hx : At h k x) : At h k (-x) := by rcases hx with e|e <;> simp_all [At]
private theorem am {h k l n x y} (hx : At h k x) (hy : At l n y) : At (h^^^l) (k^^^n) (x*y) := by rcases hx with e|e <;> rcases hy with f|f <;> simp_all [At]
private theorem ac {h k x} (a : ℚ) (hx : At h k x) : At h k (a*x) := by rcases hx with e|e <;> simp_all [At]
private theorem asum {ι} (s : Finset ι) {h k} {f : ι → ℚ} (hf : ∀ i, At h k (f i)) : At h k (∑ i ∈ s, f i) := by
  by_cases e : h=k; exact Or.inr e
  exact Or.inl (Finset.sum_eq_zero fun i _ => (hf i).resolve_right e)
structure Hom (h : ℕ) (X : QA) : Prop where
  a : At h 0 X.a
  b : At h 0 X.b
  c : At h 0 X.c
  x (i : Fin 8) : At h (8+i.val) (X.x i)
  y (i : Fin 8) : At h (16+i.val) (X.y i)
  z (i : Fin 8) : At h (24+i.val) (X.z i)
abbrev OctH (h b : ℕ) (x : Fin 8 → ℚ) := ∀ i, At h (b+i.val) (x i)
private theorem ch {h b x} (hx : OctH h b x) : OctH h b (qc x) := by
  intro i; unfold qc; split <;> rename_i e; subst i; exact hx 0; exact an (hx i)
private theorem dh {h l b x y} (hx : OctH h b x) (hy : OctH l b y) : At (h^^^l) 0 (qd x y) := by
  apply asum; intro i; simpa using am (hx i) (hy i)
private theorem oh {h l b c d x y} (he : ∀ i j k : Fin 8, i.val ^^^ j.val = k.val → (b+i.val) ^^^ (c+j.val) = d+k.val) (hx : OctH h b x) (hy : OctH l c y) : OctH (h^^^l) d (qo x y) := by
  intro k; apply asum; intro i; apply asum; intro j; split
  next e => rw [mul_assoc, ← he i j k e]; exact ac _ (am (hx i) (hy j))
  next => exact az
private theorem xrule : ∀ i j k : Fin 8, i.val ^^^ j.val = k.val → (24+i.val) ^^^ (16+j.val) = 8+k.val := by decide +kernel
private theorem yrule : ∀ i j k : Fin 8, i.val ^^^ j.val = k.val → (8+i.val) ^^^ (24+j.val) = 16+k.val := by decide +kernel
private theorem zrule : ∀ i j k : Fin 8, i.val ^^^ j.val = k.val → (16+i.val) ^^^ (8+j.val) = 24+k.val := by decide +kernel
private theorem mix {h l k a b c r} (z : At (h^^^l) k a) (z' : At (l^^^h) k b) (w : At (h^^^l) k c) (w' : At (l^^^h) k r) : At (h^^^l) k ((a+b+c+r)/2) := by
  rw [Nat.xor_comm l h] at z' w'; rw [div_eq_inv_mul]; exact ac _ (aa (aa (aa z z') w) w')
private theorem dm {h l k a b c} (x : At h 0 a) (y : At h 0 b) (z : At l k c) : At (h^^^l) k ((a+b)*c) := by simpa using am (aa x y) z
theorem hom_qm {h l X Y} (f : Hom h X) (g : Hom l Y) : Hom (h^^^l) (qm X Y) := by
  constructor
  · exact aa (aa (by simpa using am f.a g.a) (dh f.z g.z)) (dh f.y g.y)
  · exact aa (aa (by simpa using am f.b g.b) (dh f.z g.z)) (dh f.x g.x)
  · exact aa (aa (by simpa using am f.c g.c) (dh f.y g.y)) (dh f.x g.x)
  · intro i; exact mix (oh xrule (ch f.z) (ch g.y) i) (oh xrule (ch g.z) (ch f.y) i) (dm f.b f.c (g.x i)) (dm g.b g.c (f.x i))
  · intro i; exact mix (oh yrule (ch f.x) (ch g.z) i) (oh yrule (ch g.x) (ch f.z) i) (dm f.c f.a (g.y i)) (dm g.c g.a (f.y i))
  · intro i; exact mix (oh zrule (ch f.y) (ch g.x) i) (oh zrule (ch g.y) (ch f.x) i) (dm f.a f.b (g.z i)) (dm g.a g.b (f.z i))
end FrameCert
end F4InstantonComplex
