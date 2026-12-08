import Lemmas.DictCartan
namespace E8E7Sp1InstantonComplex.Transport.Dict
noncomputable section
private theorem singleF {g : G} (h : SingleOp g) : kForm g = Complex.I • splitForm g := by
  funext t
  change compactK g (t.1 0) (t.1 1) = _
  rw [compactK,h _ _]; simp [splitForm,Pi.smul_apply,smul_eq_mul]; ring
private theorem pairF {a b : G} {s : ℤ} (h : PairOp a b s) : kForm a = splitForm a - (s:ℂ) • splitForm b ∧ kForm b = Complex.I • (splitForm a + (s:ℂ) • splitForm b) := by
  constructor <;> funext t
  · change compactK a (t.1 0) (t.1 1) = _
    rw [compactK,(h _ _).1]; simp [splitForm,Pi.smul_apply,smul_eq_mul]; ring
  · change compactK b (t.1 0) (t.1 1) = _
    rw [compactK,(h _ _).2]; simp [splitForm,Pi.smul_apply,smul_eq_mul]; ring
private theorem nzmem {M : Type*} [AddCommGroup M] [Module ℂ M] (P : Submodule ℂ M) {c : ℂ} (hc : c ≠ 0) (v : M) : c • v ∈ P ↔ v ∈ P := by
  constructor
  · intro h; simpa [smul_smul,hc] using P.smul_mem c⁻¹ h
  · exact P.smul_mem c
private theorem blockMem (P : Submodule ℂ (CF 2)) {a b : G} {s : ℤ} (hs : s ≠ 0) (hp : PairOp a b s) : (kForm a ∈ P ∧ kForm b ∈ P) ↔ splitForm a ∈ P ∧ splitForm b ∈ P := by
  obtain ⟨ha,hb⟩ := pairF hp
  rw [ha,hb,nzmem P Complex.I_ne_zero]
  constructor
  · rintro ⟨hm,hp'⟩
    have hh : (2:ℂ) • splitForm a = (splitForm a-(s:ℂ)•splitForm b)+(splitForm a+(s:ℂ)•splitForm b) := by rw [two_smul]; abel
    have hx : splitForm a ∈ P := (nzmem P (by norm_num : (2:ℂ)≠0) _).mp (by rw [hh]; exact P.add_mem hm hp')
    have hy : (s:ℂ) • splitForm b ∈ P := by simpa using P.sub_mem hp' hx
    exact ⟨hx,(nzmem P (by exact_mod_cast hs : (s:ℂ)≠0) _).mp hy⟩
  · rintro ⟨hx,hy⟩; exact ⟨P.sub_mem hx (P.smul_mem _ hy),P.add_mem hx (P.smul_mem _ hy)⟩
private def Good (f : Bool) (g : G) := f=false ∨ g.val<133
private def gen (f : Bool) (v : G → CF 2) := Submodule.span ℂ {z | ∃ g : G, Good f g ∧ z=v g}
private theorem gle (f : Bool) (v : G → CF 2) (P : Submodule ℂ (CF 2)) : gen f v ≤ P ↔ ∀ g, Good f g → v g ∈ P := by
  constructor
  · intro h g hg; exact h (Submodule.subset_span ⟨g,hg,rfl⟩)
  · intro h; apply Submodule.span_le.mpr; rintro _ ⟨g,hg,rfl⟩; exact h g hg
def Cover : Prop := ∀ g : G, SingleOp g ∨ ∃ (a b : G) (s : ℤ), s ≠ 0 ∧ (a.val<133 ↔ b.val<133) ∧ (g=a ∨ g=b) ∧ PairOp a b s
private theorem allmem (cover : Cover) (f : Bool) (P : Submodule ℂ (CF 2)) : (∀ g, Good f g → kForm g ∈ P) ↔ (∀ g, Good f g → splitForm g ∈ P) := by
  constructor <;> intro H g hg
  · rcases cover g with h | ⟨a,b,s,hs,hcut,hg',hp⟩
    · have h' := H g hg; rw [singleF h,nzmem P Complex.I_ne_zero] at h'; exact h'
    · have hgood : Good f a ↔ Good f b := by unfold Good; tauto
      rcases hg' with rfl | rfl
      · exact ((blockMem P hs hp).mp ⟨H _ hg,H _ (hgood.mp hg)⟩).1
      · exact ((blockMem P hs hp).mp ⟨H _ (hgood.mpr hg),H _ hg⟩).2
  · rcases cover g with h | ⟨a,b,s,hs,hcut,hg',hp⟩
    · rw [singleF h,nzmem P Complex.I_ne_zero]; exact H g hg
    · have hgood : Good f a ↔ Good f b := by unfold Good; tauto
      rcases hg' with rfl | rfl
      · exact ((blockMem P hs hp).mpr ⟨H _ hg,H _ (hgood.mp hg)⟩).1
      · exact ((blockMem P hs hp).mpr ⟨H _ (hgood.mpr hg),H _ hg⟩).2
private theorem eqgen (cover : Cover) (f : Bool) : gen f kForm = splitIdeal f 2 := by
  change gen f kForm = gen f splitForm
  apply le_antisymm
  · exact (gle _ _ _).mpr ((allmem cover _ _).mpr ((gle _ _ _).mp le_rfl))
  · exact (gle _ _ _).mpr ((allmem cover _ _).mp ((gle _ _ _).mp le_rfl))
private theorem inverseForm (h : CompactCongruence) (g : G) : pull columns.symm 2 (incl (e7sp1Form g)) = (2:ℂ)⁻¹ • kForm g := by
  have H := congrArg (fun z : CF 2 => (pull columns 2).symm z) (pull_kForm h g (Literal.compactK_skew g))
  simp only [LinearEquiv.symm_apply_apply,map_smul] at H
  change (pull columns 2).symm (incl (e7sp1Form g)) = _
  rw [H,smul_smul]; norm_num
private def stage (f : Bool) : Set (Form 2) := {z | ∃ g : G, Good f g ∧ z=e7sp1Form g}
private theorem transportedStage (h : CompactCongruence) (f : Bool) : transported columns.symm (Submodule.span ℝ (stage f)) = gen f kForm := by
  rw [transported,extend_span,Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨_,⟨g,hg,rfl⟩,rfl⟩,rfl⟩
    change pull columns.symm 2 (incl (e7sp1Form g)) ∈ _
    rw [inverseForm h]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g,hg,rfl⟩)
  · apply (gle _ _ _).mpr; intro g hg
    apply (nzmem _ (by norm_num : (2:ℂ)⁻¹≠0) _).mp
    rw [←inverseForm h]; exact Submodule.subset_span ⟨_,⟨_,⟨g,hg,rfl⟩,rfl⟩,rfl⟩
private theorem stage7 : e7Subspace = Submodule.span ℝ (stage true) := by
  unfold e7Subspace; congr 1; ext z; constructor
  · rintro ⟨g,rfl⟩; exact ⟨⟨g.val,by omega⟩,Or.inr g.isLt,rfl⟩
  · rintro ⟨g,hg,rfl⟩; have hk : g.val < 133 := by simpa [Good] using hg
    exact ⟨⟨g.val,hk⟩,rfl⟩
private theorem stageF : e7sp1Subspace = Submodule.span ℝ (stage false) := by
  unfold e7sp1Subspace; congr 1; ext z; constructor
  · rintro ⟨g,rfl⟩; exact ⟨g,Or.inl rfl,rfl⟩
  · rintro ⟨g,_,rfl⟩; exact ⟨g,rfl⟩
theorem toBridge (cover : Cover) (h : CompactCongruence) : SplitBridge := by
  apply bridge_of_degree_two columns.symm
  · rw [stage7,transportedStage h,eqgen cover]
  · rw [stageF,transportedStage h,eqgen cover]
end
end E8E7Sp1InstantonComplex.Transport.Dict
