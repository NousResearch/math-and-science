import Lemmas.QcRank693
import Lemmas.QcD671Start
namespace E7Su8InstantonComplex.QcPacked.D671
open LowRankCert LowRankCert.Packed
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
set_option Elab.async false

def alive (q : ℕ × ℤ) : Bool := R693.lutGet R693.upTree q.1 % 70 != 0
def restrict (r : Row) : Row := r.filter alive
private theorem mapFilter {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.filter (fun a => p (f a))).map f = (xs.map f).filter p := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p (f a) <;> simp [List.filter, h, ih]
private theorem wideRow (r : Row) : R693.up (restrict r) = CubicCert.clipCode (R693.up r) :=
  mapFilter (fun p : ℕ × ℤ => (R693.lutGet R693.upTree p.1, p.2)) (fun p : ℕ × ℤ => p.1 % 70 != 0) r

def rs := R693.short.map restrict
private theorem wideList (xs : List Row) : (xs.map restrict).map R693.up = (xs.map R693.up).map CubicCert.clipCode := by
  simp only [List.map_map, Function.comp_def, wideRow]
theorem wide : rs.map R693.up = R693.mat.map CubicCert.clipCode :=
  (wideList R693.short).trans (congrArg (List.map CubicCert.clipCode) R693.wide)
theorem inv : ∀ r ∈ rs, ∀ q ∈ r, R693.lutGet R693.downTree (R693.lutGet R693.upTree q.1) = q.1 := by
  intro r hr q hq
  change r ∈ R693.short.map restrict at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  change q ∈ x.filter alive at hq
  have hX : R693.invOK x = true := List.all_eq_true.mp R693.inv x hx
  exact eq_of_beq (List.all_eq_true.mp hX q (List.mem_filter.mp hq).1)
private theorem fastRows (xs : List QcRaw) : xs.map (fast true) = (xs.map (fast false)).map CubicCert.clipCode := by
  change xs.map (CubicCert.clipCode ∘ fast false) = (xs.map (fast false)).map CubicCert.clipCode
  rw [List.map_map]
theorem block : Module.finrank ℂ (qcBlock true R693.w) = Module.finrank ℂ (space rs) := by
  have he := (fastRows R693.xs).trans (congrArg (List.map CubicCert.clipCode) R693.matrix_eq)
  have hr := remap_finrank rs (R693.lutGet R693.upTree) (R693.lutGet R693.downTree) inv
  change Module.finrank ℂ (space (rs.map R693.up)) = Module.finrank ℂ (space rs) at hr
  exact (block_finrank_space R693.w R693.xs true R693.source_eq R693.source_valid).trans
    ((congrArg (fun m : List Row => Module.finrank ℂ (space m)) (he.trans wide.symm)).trans hr)

def tagged (r : Row) : D := tag (restrict r)
theorem mapTagged (xs : List Row) : (xs.map restrict).map tag = xs.map tagged := by
  change (xs.map restrict).map tag = xs.map (tag ∘ restrict)
  rw [List.map_map]
private theorem firstRows : R693.sh0.map restrict = Del671.s0 := by decide +kernel
theorem t0 : R693.sh0.map tagged = Del671.b0.map Prod.fst :=
  (mapTagged R693.sh0).symm.trans ((congrArg (List.map tag) firstRows).trans Del671.t0)

macro "d671_cert_batch " j:num s:ident b:ident h:ident : command => `(section
  noncomputable def $b : List (D × Plan) := eval% (((Del671.inp.zip Del671.cs).drop ($j * 100)).take 100)
  theorem $h : List.map tagged $s = List.map Prod.fst $b := by decide +kernel
  end)
open R693 (sh1 sh2 sh3 sh4)
d671_cert_batch 1 sh1 b1 t1
d671_cert_batch 2 sh2 b2 t2
d671_cert_batch 3 sh3 b3 t3
d671_cert_batch 4 sh4 b4 t4
end E7Su8InstantonComplex.QcPacked.D671
