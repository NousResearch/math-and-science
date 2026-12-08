import Lemmas.Frozen
namespace E6InstantonComplex
noncomputable section
abbrev ACoord := Fin 27 → ℝ
def rawAlbert (u : ACoord) : Albert := ⟨u 0,u 1,u 2,fun i => u ⟨3+i.val,by omega⟩,fun i => u ⟨11+i.val,by omega⟩,fun i => u ⟨19+i.val,by omega⟩⟩
def readAlbert (a : Albert) (i : Fin 27) : ℝ := if i=0 then a.a else if i=1 then a.b else if i=2 then a.c else if h : i.val < 11 then a.x ⟨i.val-3,by omega⟩ else if h : i.val < 19 then a.y ⟨i.val-11,by omega⟩ else a.z ⟨i.val-19,by omega⟩
def chartS (j : Fin 27) (u : ACoord) : ACoord := 2 • readAlbert (jmul (rawAlbert (Pi.single j 1)) (rawAlbert u))
def chartR (j : Fin 27) (u : ACoord) : ACoord := let s := chartS j; s (s (s (s u))) + 6 • s (s (s u)) + 23 • s (s u) + 66 • s u + 96 • u
def chartColumn (k : Fin 27) : ACoord := let e : ACoord := Pi.single 0 1; if k=0 then e else if h : k.val ≤ 16 then chartR ⟨k.val+10,by omega⟩ e else if k.val=17 then chartR 11 (chartR 11 e) else if h : k.val ≤ 25 then chartR 11 (chartR ⟨k.val+1,by omega⟩ e) else chartR 19 (chartR 19 e)
def chartValue (k : Fin 27) (ξ : V) : ℂ := ∑ i : Fin 27, (chartColumn k i : ℂ) * (((ξ ⟨i.val,by omega⟩ : ℝ) : ℂ) - Complex.I * ((ξ ⟨27+i.val,by omega⟩ : ℝ) : ℂ)) / (if i.val < 3 then (Real.sqrt 2 : ℂ) else 1)

private abbrev J := Fin 27
private abbrev O := Fin 8
private def sx (i : O) (x : ℝ) : Octonion := fun j => if j=i then x else 0
private def sg (i : O) : ℝ := if i=0 then 1 else -1
private theorem conj_sx (i : O) (x : ℝ) : oconj (sx i x) = sx i (sg i*x) := by
  ext j; by_cases h : j=i <;> by_cases hj : j=0 <;> by_cases hi : i=0 <;> simp_all [oconj,sx,sg]
private theorem dot_sx (i : O) (x y : ℝ) : odot (sx i x) (sx i y) = x*y := by simp [odot,sx,ite_mul,mul_ite]
private theorem fzero (i : O) : fanoMul 0 i = (1,i) ∧ fanoMul i 0 = (1,i) := by fin_cases i <;> exact ⟨rfl,rfl⟩
private theorem fzeroL (i : O) : fanoMul 0 i = (1,i) := (fzero i).1
private theorem fzeroR (i : O) : fanoMul i 0 = (1,i) := (fzero i).2
private theorem om_sx (i j k : O) (x y : ℝ) : omul (sx i x) (sx j y) k = if (fanoMul i j).2=k then (fanoMul i j).1*x*y else 0 := by
  classical
  unfold omul
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j] <;> simp_all [sx]
  · intro l _ hl; simp [sx,hl]
  · simp
private theorem raw_read (X : Albert) : rawAlbert (readAlbert X) = X := by
  cases X with | mk a b c x y z =>
    unfold rawAlbert
    congr 1 <;> funext i <;> fin_cases i <;> rfl
private def posY (p : O) : J := ⟨11+p.val, by omega⟩
private def posZ (p : O) : J := ⟨19+p.val, by omega⟩
-- Six coordinates suffice for every intermediate vector in the chart words.
private structure W where
 a : ℤ
 b : ℤ
 c : ℤ
 x : ℤ
 y : ℤ
 z : ℤ
 deriving DecidableEq
private def pa (p q : O) (w : W) : Albert := ⟨w.a,w.b,w.c,sx q w.x,sx p w.y,sx q w.z⟩
private def pv (p q : O) (w : W) : ACoord := readAlbert (pa p q w)
private def basisY : W := ⟨0,0,0,0,1,0⟩
private def basisZ : W := ⟨0,0,0,0,0,1⟩
private def basisA : W := ⟨1,0,0,0,0,0⟩
private theorem singleY (p q : O) : rawAlbert (Pi.single (posY p) 1) = pa p q basisY := by
  unfold rawAlbert pa basisY
  congr 1 <;> try funext i
  all_goals simp only [Pi.single_apply, sx, posY, Int.cast_zero, Int.cast_one, Fin.ext_iff, Fin.val_zero,Fin.val_one]; split_ifs <;> first | rfl | omega
private theorem singleZ (p q : O) : rawAlbert (Pi.single (posZ q) 1) = pa p q basisZ := by
  unfold rawAlbert pa basisZ
  congr 1 <;> try funext i
  all_goals simp only [Pi.single_apply, sx, posZ, Int.cast_zero, Int.cast_one, Fin.ext_iff, Fin.val_zero,Fin.val_one]; split_ifs <;> first | rfl | omega
private def sy (q : O) (w : W) : W := let g : ℤ := if q=0 then 1 else -1; ⟨2*w.y,0,2*w.y,g*w.z,w.c+w.a,g*w.x⟩
private def sz (w : W) : W := ⟨2*w.z,2*w.z,0,0,0,w.a+w.b⟩
private theorem sY (p q : O) (w : W) (hw : p=0 ∨ w.x=0 ∧ w.z=0) : chartS (posY p) (pv p q w) = pv p q (sy q w) := by
  funext i; unfold chartS pv; rw [singleY p q,raw_read]
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  unfold readAlbert; split_ifs <;> simp only [pa,basisY,sy,jmul,conj_sx,dot_sx,om_sx]
  all_goals rcases hw with rfl | ⟨hx,hz⟩
  all_goals simp_all [sx,sg,fzeroL,fzeroR,eq_comm]
private theorem sZ (p q : O) (w : W) (hx : w.x=0) (hy : w.y=0) : chartS (posZ q) (pv p q w) = pv p q (sz w) := by
  funext i; unfold chartS pv; rw [singleZ p q,raw_read]
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  unfold readAlbert; split_ifs <;> simp only [pa,basisZ,sz,jmul,conj_sx,dot_sx,om_sx]
  all_goals simp [sx,sg,hx,hy]
private theorem unitA (p q : O) : (Pi.single 0 1 : ACoord) = pv p q basisA := by
  funext i; fin_cases i <;> simp [pv,pa,basisA,readAlbert,sx]
private def combine (d c b a u : W) : W := ⟨d.a+6*c.a+23*b.a+66*a.a+96*u.a,d.b+6*c.b+23*b.b+66*a.b+96*u.b,d.c+6*c.c+23*b.c+66*a.c+96*u.c,d.x+6*c.x+23*b.x+66*a.x+96*u.x,d.y+6*c.y+23*b.y+66*a.y+96*u.y,d.z+6*c.z+23*b.z+66*a.z+96*u.z⟩
private theorem pv_combine (p q : O) (d c b a u : W) : pv p q d + 6 • pv p q c + 23 • pv p q b + 66 • pv p q a + 96 • pv p q u = pv p q (combine d c b a u) := by
  funext i; simp only [Pi.add_apply, nsmul_eq_mul,pv]; unfold readAlbert
  split_ifs <;> simp [pa,combine,sx] <;> split_ifs <;> simp
private def poly (s : W → W) (u : W) : W := let a:=s u; let b:=s a; let c:=s b; combine (s c) c b a u
private theorem rY (p q : O) (w : W) (hw : p=0 ∨ w.x=0 ∧ w.z=0) : chartR (posY p) (pv p q w) = pv p q (poly (sy q) w) := by
  have stable (v : W) (hv : p=0 ∨ v.x=0 ∧ v.z=0) : p=0 ∨ (sy q v).x=0 ∧ (sy q v).z=0 := by rcases hv with h|⟨a,b⟩; exact Or.inl h; right; simp [sy,a,b]
  unfold chartR poly
  simp only [sY p q w hw, sY _ _ _ (stable _ hw), sY _ _ _ (stable _ (stable _ hw)), sY _ _ _ (stable _ (stable _ (stable _ hw)))]
  exact pv_combine ..
private theorem rZ (p q : O) (w : W) (hx : w.x=0) (hy : w.y=0) : chartR (posZ q) (pv p q w) = pv p q (poly sz w) := by
  unfold chartR poly
  simp only [sZ p q w hx hy, sZ p q (sz w) rfl rfl,sZ p q (sz (sz w)) rfl rfl,sZ p q (sz (sz (sz w))) rfl rfl]
  exact pv_combine ..
private inductive Tag where
 | base | y (p : O) | z (q : O) | yy | yz (q : O) | zz
private def tag (k : J) : Tag :=
  if k=0 then .base else if k.val ≤ 8 then .y ⟨(k.val-1)%8,by omega⟩ else if k.val ≤ 16 then .z ⟨(k.val-9)%8,by omega⟩ else if k.val=17 then .yy else if k.val ≤ 25 then .yz ⟨(k.val-18)%8,by omega⟩ else .zz
private def word (t : Tag) : ACoord :=
  let e : ACoord := Pi.single 0 1
  match t with
  | .base => e | .y p => chartR (posY p) e | .z q => chartR (posZ q) e
  | .yy => chartR (posY 0) (chartR (posY 0) e)
  | .yz q => chartR (posY 0) (chartR (posZ q) e)
  | .zz => chartR (posZ 0) (chartR (posZ 0) e)
private lemma chart_word (k : J) : chartColumn k = word (tag k) := by fin_cases k <;> rfl
private def pack : Tag → O × O × W
 | .base => (0,0,basisA)
 | .y p => (p,0,⟨150,0,54,0,90,0⟩)
 | .z q => (0,q,⟨150,54,0,0,0,90⟩)
 | .yy => (0,0,⟨41616,0,32400,0,36720,0⟩)
 | .yz q => (0,q,⟨22500,5184,8100,if q=0 then 6480 else -6480,13500,10800⟩)
 | .zz => (0,0,⟨41616,32400,0,0,0,36720⟩)
private lemma word_pack (t : Tag) : word t = pv (pack t).1 (pack t).2.1 (pack t).2.2 := by
  cases t with
  | base => exact unitA 0 0
  | y p => simp only [word,pack]; rw [unitA p 0, rY p 0 basisA (.inr ⟨rfl,rfl⟩)]; rfl
  | z q => simp only [word,pack]; rw [unitA 0 q,rZ 0 q basisA rfl rfl]; rfl
  | yy => simp only [word,pack]; rw [unitA 0 0, rY 0 0 basisA (.inl rfl),rY 0 0 _ (.inl rfl)]; rfl
  | yz q => simp only [word,pack]; rw [unitA 0 q, rZ 0 q basisA rfl rfl, rY 0 q _ (.inl rfl)]; fin_cases q <;> rfl
  | zz => simp only [word,pack]; rw [unitA 0 0, rZ 0 0 basisA rfl rfl,rZ 0 0 (poly sz basisA) rfl rfl]; rfl
private def entry (p q : O) (w : W) (i : J) : ℤ :=
  if i=0 then w.a else if i=1 then w.b else if i=2 then w.c else if i.val<11 then (if i.val-3=q.val then w.x else 0) else if i.val<19 then (if i.val-11=p.val then w.y else 0) else (if i.val-19=q.val then w.z else 0)
private lemma entry_cast (p q : O) (w : W) (i : J) : pv p q w i = (entry p q w i : ℝ) := by
  fin_cases i <;> simp [pv,pa,readAlbert,entry,sx,Fin.ext_iff,apply_ite] <;> split_ifs <;> simp_all
private def C : Matrix J J ℤ := fun k i => let (p,q,w):=pack (tag k); entry p q w i
private lemma chart_cast (k i : J) : chartColumn k i = (C k i : ℝ) := by
  rw [chart_word, word_pack]; exact entry_cast ..
-- A sparse integer left inverse, with common denominator cleared.
private def L : Matrix J J ℤ := fun i k =>
  let s (j : ℕ) (c : ℤ) := if k.val=j then c else 0
  if i=0 then s 0 51840
  else if i=1 then s 0 97920+s 9 (-2040)+s 26 5
  else if i=2 then s 0 97920+s 1 (-2040)+s 17 5
  else if i=3 then s 0 163584+s 1 (-1200)+s 9 (-1368)+s 18 8+s 26 1
  else if i.val ≤ 10 then s 0 (-163584)+s 1 1200+s 9 408+s (i.val+6) 960+s (i.val+15) (-8)+s 26 (-1)
  else if i.val ≤ 18 then s 0 (-145152)+s 1 1224+s (i.val-10) 576+s 17 (-3)
  else s 0 (-145152)+s 9 1224+s (i.val-10) 576+s 26 (-3)
set_option maxHeartbeats 1500000 in
private lemma inverse_cert : L*C = (51840 : ℤ) • (1 : Matrix J J ℤ) := by
  have t : ∀ i j : J, ∑ k : J, L i k * C k j = (if i=j then 51840 else 0) := by decide +kernel
  ext i j; simpa only [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero] using t i j
private def den (i : J) : ℂ := if i.val < 3 then (Real.sqrt 2 : ℂ) else 1
private def hol (ξ : V) (i : J) : ℂ := (((ξ ⟨i.val,by omega⟩ : ℝ) : ℂ) - Complex.I * ((ξ ⟨27+i.val,by omega⟩ : ℝ) : ℂ)) / den i
private lemma hol_inj (ξ : V) (h : hol ξ = 0) : ξ=0 := by
  have hz (i : J) : (((ξ ⟨i.val,by omega⟩ : ℝ) : ℂ) - Complex.I * ((ξ ⟨27+i.val,by omega⟩ : ℝ) : ℂ)) = 0 := by
    have H := congrFun h i
    change _ / den i = 0 at H
    exact (div_eq_zero_iff.mp H).resolve_right (by unfold den; split_ifs <;> norm_num)
  ext j
  change ξ j = 0
  by_cases hj : j.val < 27
  · simpa using congrArg Complex.re (hz ⟨j.val,hj⟩)
  · let i : J := ⟨j.val-27, by omega⟩
    have he : (⟨27+i.val,by omega⟩ : Fin 54) = j := by apply Fin.ext; dsimp [i]; omega
    simpa [he] using congrArg Complex.im (hz i)
theorem atlasCover (ξ : V) (hx : ξ ≠ 0) : ∃ k, chartValue k ξ ≠ 0 := by
  classical
  by_contra! h
  let f := Int.castRingHom ℂ
  have hc' : (C.map f).mulVec (hol ξ) = 0 := by
    ext k
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, f, hol, den, chartValue, chart_cast, mul_div_assoc] using h k
  have hr : L.map f * C.map f = (51840 : ℂ) • (1 : Matrix J J ℂ) := by
    rw [← Matrix.map_mul, inverse_cert]; ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    split_ifs <;> norm_num [f]
  have := congrArg (fun v => (L.map f).mulVec v) hc'
  rw [Matrix.mulVec_mulVec, hr, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact hx (hol_inj ξ ((smul_eq_zero.mp this).resolve_left (by norm_num)))
end
end E6InstantonComplex
