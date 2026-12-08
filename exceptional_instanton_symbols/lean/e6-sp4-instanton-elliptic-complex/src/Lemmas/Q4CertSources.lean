import Lemmas.Q4CertProfile
namespace E6Sp4InstantonComplex
abbrev Q4Raw := Fin 42 × Fin 42 × Fin 36
def q4Pack (w : Q4Weight) : ℤ := 729*w 0 + 81*w 1 + 9*w 2 + w 3
lemma q4Pack_add (w v : Q4Weight) : q4Pack (w+v) = q4Pack w + q4Pack v := by simp [q4Pack]; ring
def q4Vars : List ℤ := [820,818,802,800,658,656,640,638,-638,-640,-656,-658,-800,-802,-818,-820,810,648,-648,-810,738,720,-720,-738,730,728,-728,-730,90,72,-72,-90,82,80,-80,-82,10,8,-8,-10,0,0]
def q4Gens : List ℤ := [1458,0,810,648,738,720,730,728,-1458,-648,-810,-720,-738,-728,-730,162,0,90,72,82,80,-162,-72,-90,-80,-82,18,0,10,8,-18,-8,-10,2,0,-2]
set_option maxRecDepth 8192
private lemma vtab : ∀ i : Fin 42, q4Vars.getD i.val 0 = q4Pack (q4Var i) := by decide +kernel
private lemma gtab : ∀ g : Fin 36, q4Gens.getD g.val 0 = q4Pack (q4Gen g) := by decide +kernel
private lemma bounds : ∀ i : Fin 42, -820 ≤ q4Vars.getD i.val 0 ∧ q4Vars.getD i.val 0 ≤ 820 := by decide +kernel
def q4VT := (List.finRange 42).map (fun i => (i,q4Vars.getD i.val 0))
def q4GT := (List.finRange 36).map (fun i => (i,q4Gens.getD i.val 0))
def q4Find (w : ℤ) := q4GT.flatMap fun (g,c) => if c-1640 ≤ w ∧ w ≤ c+1640 then q4VT.flatMap fun (i,a) => if a+c-820 ≤ w ∧ w ≤ a+c+820 then q4VT.filterMap (fun (j,b) => if i<j ∧ a+b+c=w then some ((i,j,g) : Q4Raw) else none) else [] else []
theorem q4_src_cover (p : Q4Ix) (w : Q4Weight) (h : q4Source p = w) : (p.1.val 0,p.1.val 1,p.2) ∈ q4Find (q4Pack w) := by
  let i := p.1.val 0; let j := p.1.val 1; let g := p.2; let a := q4Vars.getD i.val 0; let b := q4Vars.getD j.val 0; let c := q4Gens.getD g.val 0
  have hw : a+b+c=q4Pack w := by subst w; simp only [q4Source,q4Pack_add]; dsimp only [a,b,c,i,j,g]; rw [vtab,vtab,gtab]
  have ij : i < j := p.1.property (by decide : (0 : Fin 2)<1)
  have hg : (g,c) ∈ q4GT := List.mem_map.mpr ⟨g,List.mem_finRange _,rfl⟩
  have hi : (i,a) ∈ q4VT := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have hj : (j,b) ∈ q4VT := List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  have ha : -820 ≤ a ∧ a ≤ 820 := bounds i; have hb : -820 ≤ b ∧ b ≤ 820 := bounds j
  have h1 : c-1640 ≤ q4Pack w ∧ q4Pack w ≤ c+1640 := by omega
  have h2 : a+c-820 ≤ q4Pack w ∧ q4Pack w ≤ a+c+820 := by omega
  apply List.mem_flatMap.mpr; refine ⟨_,hg,?_⟩; dsimp only; rw [ite_eq_left h1]; apply List.mem_flatMap.mpr; refine ⟨_,hi,?_⟩; dsimp only; rw [ite_eq_left h2]; apply List.mem_filterMap.mpr; exact ⟨_,hj,by simp [ij,hw,i,j,g]⟩
def q4Unraw (x : Q4Raw) (h : x.1 < x.2.1) : Q4Ix := (⟨![x.1,x.2.1],Fin.strictMono_iff_lt_succ.mpr (by intro j; fin_cases j; exact h)⟩,x.2.2)
def q4SrcOK (w : Q4Weight) (xs : List Q4Raw) := xs.all fun x => decide (x.1 < x.2.1 ∧ q4Var x.1 + q4Var x.2.1 + q4Gen x.2.2 = w)
theorem q4_image_eq (w : Q4Weight) (xs : List Q4Raw) (hx : q4Find (q4Pack w) = xs) (hv : q4SrcOK w xs = true) : (fun p : Q4Ix => (p.1.val 0,p.1.val 1,p.2)) '' {p | q4Source p = w} = {x | x ∈ xs} := by
  ext x; constructor
  · rintro ⟨p,hp,rfl⟩; rw [←hx]; exact q4_src_cover p w hp
  · intro hm; have h := of_decide_eq_true (List.all_eq_true.mp hv x hm); exact ⟨q4Unraw x h.1,h.2,by rfl⟩
end E6Sp4InstantonComplex
