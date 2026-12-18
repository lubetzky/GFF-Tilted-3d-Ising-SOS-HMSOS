-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourGas
public import TiltedIsing.Impl.Ising.FiberMarginal
public import TiltedIsing.Impl.Erasure.StepsCount

import Mathlib.Tactic

/-!
# Configuration map for the one-sheet contour gas

The source constructs the K=1 fiber map by adding zero-end contour fillings modulo two to the
interface (§6.6.1 [`sec:ising-bubbles`]). This module establishes the boundary-preserving
configuration map; the source-facing bijection and partition identity also require the component
decomposition and are not asserted here.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris
open scoped symmDiff

/-- Add a list of contour fillings modulo two. The empty family contributes the zero cochain. -/
@[expose] noncomputable def contourListFilling (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (L : List (IsingContour n Θ₁ Θ₂ M)) : Cube → Bool :=
  L.foldr (fun γ τ c => contourFilling n Θ₁ Θ₂ M γ c ^^ τ c) (fun _ => false)

/-- The support obtained by taking the symmetric difference of a list of contour supports. -/
@[expose] def contourListSupport {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (L : List (IsingContour n Θ₁ Θ₂ M)) : Set Bond :=
  L.foldr (fun γ S => γ.1 ∆ S) ∅

/-- Disagreement support turns pointwise addition modulo two into symmetric difference
(§6.6.1 [`sec:ising-bubbles`]). -/
theorem disagreementBonds_xor (τ ρ : Cube → Bool) :
    disagreementBonds (fun c => τ c ^^ ρ c) =
      disagreementBonds τ ∆ disagreementBonds ρ := by
  ext ⟨c, i⟩
  simp only [disagreementBonds, Set.mem_setOf_eq, Set.mem_symmDiff]
  cases hτ : τ c <;> cases hτ' : τ (c + TiltedIsing.unitVec i) <;>
    cases hρ : ρ c <;> cases hρ' : ρ (c + TiltedIsing.unitVec i) <;> simp_all

/-- The disagreement set of the sum of a finite contour list is the symmetric difference of its
contour supports. -/
theorem contourListFilling_disagreementBonds (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (L : List (IsingContour n Θ₁ Θ₂ M)) :
    disagreementBonds (contourListFilling n Θ₁ Θ₂ M L) = contourListSupport L := by
  induction L with
  | nil => simp [contourListFilling, contourListSupport, disagreementBonds]
  | cons γ L ih =>
      change disagreementBonds
        (fun c => contourFilling n Θ₁ Θ₂ M γ c ^^ contourListFilling n Θ₁ Θ₂ M L c) =
        γ.1 ∆ contourListSupport L
      rw [disagreementBonds_xor, ih, (contourFilling_spec n Θ₁ Θ₂ M γ).2.1]

/-- Configurations in the source's one-sheet erasure fiber: the erasure is the fixed interface
and the end-separating plaquette-component count is one (eq. (6.39) [`eq:ising-U-size`]). -/
abbrev OneSheetErasureFiber (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M) :=
  {σ : ErasureCylinderConfig n Θ₁ Θ₂ M //
    erasureInterfaceOfConfig n Θ₁ Θ₂ M σ = I ∧
      TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ = 1}

/-- A compatible contour family avoids the fixed interface, as required in the right side of
`eq:ising-one-sheet-gas` (eq. (6.39) [`eq:ising-U-size`]). -/
abbrev InterfaceCompatibleContourFamily (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M) :=
  {F : Finset (IsingContour n Θ₁ Θ₂ M) //
    IsCompatibleContourFamily F ∧
      ∀ γ ∈ F, ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1)}

/-- The finite relative Boltzmann sum over configurations in the one-sheet fiber, namely the
left side of `eq:ising-one-sheet-gas` (eq. (6.39) [`eq:ising-U-size`]). -/
@[expose] noncomputable def oneSheetErasurePartitionFunction (β : ℝ)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M) : ℝ := by
  classical
  letI : Finite (ErasureCylinderConfig n Θ₁ Θ₂ M) :=
    Set.finite_coe_iff.mp (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M)
  letI : Finite (OneSheetErasureFiber n Θ₁ Θ₂ M I) := Finite.of_injective
    (fun σ : OneSheetErasureFiber n Θ₁ Θ₂ M I => σ.1) Subtype.val_injective
  letI : Fintype (OneSheetErasureFiber n Θ₁ Θ₂ M I) := Fintype.ofFinite _
  exact ∑ σ : OneSheetErasureFiber n Θ₁ Θ₂ M I,
    Real.exp (-β * ((TiltedIsing.isingEnergy n σ.1.1 : ℝ) -
      (TiltedIsing.isingEnergy n I.1.1 : ℝ)))

/-- The hard-core contour partition function restricted to families compatible with the fixed
interface (eq. (6.39) [`eq:ising-U-size`]). -/
@[expose] noncomputable def interfaceCompatibleContourPartitionFunction (β : ℝ)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M) : ℝ := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  exact ∑ F : Finset (IsingContour n Θ₁ Θ₂ M),
    if IsCompatibleContourFamily F ∧
        ∀ γ ∈ F, ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1) then
      ∏ γ ∈ F, contourActivity n Θ₁ Θ₂ M β γ else 0

/-- Restricting the unrestricted contour gas to families avoiding the fixed interface cannot
increase its partition function (§6.6.1 [`sec:ising-bubbles`]). -/
theorem interfaceCompatibleContourPartitionFunction_le_closedContourPartitionFunction
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M) :
    interfaceCompatibleContourPartitionFunction β n Θ₁ Θ₂ M I ≤
      closedContourPartitionFunction n Θ₁ Θ₂ M β := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  unfold interfaceCompatibleContourPartitionFunction closedContourPartitionFunction
  apply Finset.sum_le_sum
  intro F hF
  by_cases hcompat : IsCompatibleContourFamily F
  · by_cases hI : ∀ γ ∈ F, ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1)
    · have hBoth : IsCompatibleContourFamily F ∧
          ∀ γ ∈ F, ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1) :=
        ⟨hcompat, hI⟩
      rw [if_pos hBoth, if_pos hcompat]
    · have hprod : 0 ≤ ∏ γ ∈ F, contourActivity n Θ₁ Θ₂ M β γ := by
        apply Finset.prod_nonneg
        intro γ hγ
        exact Real.exp_nonneg _
      have hNo : ¬ (IsCompatibleContourFamily F ∧
          ∀ γ ∈ F, ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1)) := by
        rintro ⟨_, hI'⟩
        exact hI hI'
      simp only [if_neg hNo, if_pos hcompat]
      exact hprod
  · have hNo : ¬ (IsCompatibleContourFamily F ∧
        ∀ γ ∈ F, ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1)) := by
      rintro ⟨hcompat', _⟩
      exact hcompat hcompat'
    simp only [if_neg hNo, if_neg hcompat]
    exact le_rfl

private theorem samePlaquetteComponent_transfer_selected
    (n Θ₁ Θ₂ : ℕ+) (σ τ : Cube → Bool) (b x y : Bond)
    (hselected : ∀ b',
      τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
        TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b')
    (hxy : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ x y)
    (hx : τ x.1 ≠ τ (x.1 + TiltedIsing.unitVec x.2)) :
    TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ τ x y := by
  have hbx := hselected x |>.mp hx
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a a' p hstep ih =>
      have hba := hbx.trans p
      have hba' := hba.trans (.single hstep)
      exact Relation.ReflTransGen.tail ih
        ⟨(hselected a).mpr hba, (hselected a').mpr hba', hstep.2.2⟩

/-- Turn a plaquette component cochain into the unique zero-end filling of a closed contour.
The hypothesis that the two ends carry the same phase is precisely the zero end-parity condition
used for off-path edges (§6.6.1 [`sec:ising-bubbles`]). -/
private theorem contour_of_zero_end_component_cochain
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ τ : Cube → Bool)
    (hperiod : ∀ c : Cube,
      τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
      τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c)
    (hb : ∀ c d, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
      TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d → τ c = τ d)
    (ht : ∀ c d, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
      TiltedIsing.InTopSlab n Θ₁ Θ₂ M d → τ c = τ d)
    (hbase : τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true)
    (hends : τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) =
      τ (0, 0, (M : ℤ) + 1))
    (b : Bond)
    (hcomponent : ∀ b',
      τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) ↔
        TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b') :
    ∃ γ : IsingContour n Θ₁ Θ₂ M,
      γ.1 = disagreementBonds (fun c => !τ c) := by
  let ρ : Cube → Bool := fun c => !τ c
  let lo : Cube := (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi : Cube := (0, 0, (M : ℤ) + 1)
  have hlo : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M lo := by
    exact TiltedIsing.Impl.lowerEnd_inBottomSlab n Θ₁ Θ₂ M
  have hhi : TiltedIsing.InTopSlab n Θ₁ Θ₂ M hi := by
    exact TiltedIsing.Impl.upperEnd_inTopSlab n Θ₁ Θ₂ M
  have hτloValue : τ lo = true := hbase
  have hτhiValue : τ hi = true := by
    calc
      τ hi = τ lo := by simpa [lo, hi] using hends.symm
      _ = true := hτloValue
  have hclosed : IsClosedContourConfig n Θ₁ Θ₂ M ρ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c
      constructor <;> simp [ρ, hperiod c]
    · intro c hc
      have hct : τ c = true := by
        calc
          τ c = τ lo := hb c lo hc hlo
          _ = true := hτloValue
      simp [ρ, hct]
    · intro c hc
      have hct : τ c = true := by
        calc
          τ c = τ hi := ht c hi hc hhi
          _ = true := hτhiValue
      simp [ρ, hct]
    · intro c d hc hd
      have hct : τ c = true := by
        calc
          τ c = τ lo := hb c lo hc hlo
          _ = true := hτloValue
      have hdt : τ d = true := by
        calc
          τ d = τ hi := ht d hi hd hhi
          _ = true := hτhiValue
      simp [ρ, hct, hdt]
  have hcomponentρ : ∀ b',
      ρ b'.1 ≠ ρ (b'.1 + TiltedIsing.unitVec b'.2) ↔
        TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b' := by
    intro b'
    simpa [ρ] using hcomponent b'
  have hsupport : IsContourSupport n Θ₁ Θ₂ M (disagreementBonds ρ) := by
    refine ⟨ρ, hclosed, rfl, ?_, ?_⟩
    · refine ⟨b, ?_⟩
      change ρ b.1 ≠ ρ (b.1 + TiltedIsing.unitVec b.2)
      exact hcomponentρ b |>.mpr .refl
    · intro x hx y hy
      change ρ x.1 ≠ ρ (x.1 + TiltedIsing.unitVec x.2) at hx
      change ρ y.1 ≠ ρ (y.1 + TiltedIsing.unitVec y.2) at hy
      have hbx : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b x :=
        (hcomponentρ x).mp hx
      have hby : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b y :=
        (hcomponentρ y).mp hy
      have hxy : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ x y :=
        (TiltedIsing.Impl.Erasure.samePlaquetteComponent_symm n Θ₁ Θ₂ σ hbx).trans hby
      exact samePlaquetteComponent_transfer_selected n Θ₁ Θ₂ σ ρ b x y
        hcomponentρ hxy hx
  exact ⟨⟨disagreementBonds ρ, hsupport⟩, rfl⟩

/-- Add the fillings of a finite contour family modulo two. -/
@[expose] noncomputable def contourFamilyFilling (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (F : Finset (IsingContour n Θ₁ Θ₂ M)) : Cube → Bool :=
  contourListFilling n Θ₁ Θ₂ M F.toList

private theorem xor_closedContourConfig (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (τ ρ : Cube → Bool)
    (hτ : IsClosedContourConfig n Θ₁ Θ₂ M τ)
    (hρ : IsClosedContourConfig n Θ₁ Θ₂ M ρ) :
    IsClosedContourConfig n Θ₁ Θ₂ M (fun c => τ c ^^ ρ c) := by
  rcases hτ with ⟨hτper, hτbot, hτtop, hτends⟩
  rcases hρ with ⟨hρper, hρbot, hρtop, hρends⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    constructor <;> simp [hτper c, hρper c]
  · intro c hc
    simp [hτbot c hc, hρbot c hc]
  · intro c hc
    simp [hτtop c hc, hρtop c hc]
  · intro c d hc hd
    simp [hτends c d hc hd, hρends c d hc hd]

private theorem contourListFilling_closed (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (L : List (IsingContour n Θ₁ Θ₂ M)) :
    IsClosedContourConfig n Θ₁ Θ₂ M (contourListFilling n Θ₁ Θ₂ M L) := by
  induction L with
  | nil =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c
        exact ⟨rfl, rfl⟩
      · intro c hc
        rfl
      · intro c hc
        rfl
      · intro c d hc hd
        rfl
  | cons γ L ih =>
      change IsClosedContourConfig n Θ₁ Θ₂ M
        (fun c => contourFilling n Θ₁ Θ₂ M γ c ^^ contourListFilling n Θ₁ Θ₂ M L c)
      exact xor_closedContourConfig n Θ₁ Θ₂ M _ _
        (contourFilling_spec n Θ₁ Θ₂ M γ).1 ih

/-- A finite contour family added to an interface preserves tilted periods and the occupied and
vacant end values (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] noncomputable def contourFamilyToggle (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (F : Finset (IsingContour n Θ₁ Θ₂ M)) : Cube → Bool :=
  fun c => σ c ^^ contourFamilyFilling n Θ₁ Θ₂ M F c

/-- Toggling a finite family of closed contour fillings preserves the finite-cylinder
configuration carrier. -/
theorem contourFamilyToggle_mem_tiltedConfigs (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (F : Finset (IsingContour n Θ₁ Θ₂ M)) :
    contourFamilyToggle n Θ₁ Θ₂ M σ F ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  rcases hσ with ⟨hper, hbot, htop⟩
  rcases contourListFilling_closed n Θ₁ Θ₂ M F.toList with
    ⟨hFper, hFbot, hFtop, _⟩
  change
    (∀ c : Cube,
      contourFamilyToggle n Θ₁ Θ₂ M σ F
          (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
        contourFamilyToggle n Θ₁ Θ₂ M σ F c ∧
      contourFamilyToggle n Θ₁ Θ₂ M σ F
          (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
        contourFamilyToggle n Θ₁ Θ₂ M σ F c) ∧
    (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
      contourFamilyToggle n Θ₁ Θ₂ M σ F c = true) ∧
    (∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
      contourFamilyToggle n Θ₁ Θ₂ M σ F c = false)
  refine ⟨?_, ?_, ?_⟩
  · intro c
    constructor <;> simp [contourFamilyToggle, contourFamilyFilling,
      hper c, hFper c]
  · intro c hc
    simp [contourFamilyToggle, hbot c hc, contourFamilyFilling, hFbot c hc]
  · intro c hc
    simp [contourFamilyToggle, htop c hc, contourFamilyFilling, hFtop c hc]

/-- The fundamental-cell disagreement bonds used to index plaquette components. This is a
finite carrier for the quotient plaquette components of a finite-cylinder configuration
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def gasCellDisagreementSet (n : ℕ+) (σ : Cube → Bool) : Set Bond :=
  {b | 0 ≤ b.1.1 ∧ b.1.1 < ((n : ℕ) : ℤ) ∧ 0 ≤ b.1.2.1 ∧
    b.1.2.1 < ((n : ℕ) : ℤ) ∧ σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)}

@[expose] noncomputable def gasCellDisagreements (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ErasureCylinderConfig n Θ₁ Θ₂ M) : Finset Bond := by
  classical
  have hfinite : (gasCellDisagreementSet n σ.1).Finite := by
    exact TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M σ.1 σ.2
  exact hfinite.toFinset

/-- The phase-graph edge carried by a bond. The phase tree has one edge for each plaquette
component (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def gasPhaseEdge (n Θ₁ Θ₂ : ℕ+) (σ : Cube → Bool) (b : Bond) :
    Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ)) :=
  s(Quot.mk _ b.1, Quot.mk _ (b.1 + TiltedIsing.unitVec b.2))

/-- The finite set of phase-graph edges represented by fundamental-cell disagreement bonds. -/
@[expose] noncomputable def gasPhaseEdges (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ErasureCylinderConfig n Θ₁ Θ₂ M) :
    Finset (Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1))) := by
  classical
  exact (gasCellDisagreements n Θ₁ Θ₂ M σ).image (gasPhaseEdge n Θ₁ Θ₂ σ.1)

/-- Every disagreement plaquette has a representative in the fundamental horizontal cell,
without changing its phase-graph edge. -/
theorem gasPhaseEdge_mem (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ErasureCylinderConfig n Θ₁ Θ₂ M) (b : Bond)
    (hb : σ.1 b.1 ≠ σ.1 (b.1 + TiltedIsing.unitVec b.2)) :
    gasPhaseEdge n Θ₁ Θ₂ σ.1 b ∈ gasPhaseEdges n Θ₁ Θ₂ M σ := by
  classical
  obtain ⟨d, hperiod, hx0, hxn, hy0, hyn⟩ :=
    TiltedIsing.Impl.exists_fundamental_cube n Θ₁ Θ₂ b.1
  let b' : Bond := (d, b.2)
  have hstart := TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M σ.1 σ.2 hperiod
  have hendperiod : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
      (d + TiltedIsing.unitVec b.2 - (b.1 + TiltedIsing.unitVec b.2)) := by
    have hcoord : d + TiltedIsing.unitVec b.2 - (b.1 + TiltedIsing.unitVec b.2) = d - b.1 := by
      abel
    rw [hcoord]
    exact hperiod
  have hend := TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M σ.1 σ.2 hendperiod
  have hb' : σ.1 b'.1 ≠ σ.1 (b'.1 + TiltedIsing.unitVec b'.2) := by
    change σ.1 d ≠ σ.1 (d + TiltedIsing.unitVec b.2)
    rw [← hstart, ← hend]
    exact hb
  have hcellMem : b' ∈ gasCellDisagreementSet n σ.1 := by
    change 0 ≤ d.1 ∧ d.1 < ((n : ℕ) : ℤ) ∧ 0 ≤ d.2.1 ∧
      d.2.1 < ((n : ℕ) : ℤ) ∧
      σ.1 d ≠ σ.1 (d + TiltedIsing.unitVec b.2)
    exact ⟨hx0, hxn, hy0, hyn, hb'⟩
  have hfinite : (gasCellDisagreementSet n σ.1).Finite :=
    TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M σ.1 σ.2
  have hcell : b' ∈ gasCellDisagreements n Θ₁ Θ₂ M σ := by
    exact hfinite.mem_toFinset.mpr hcellMem
  have hleft : Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) b.1 = Quot.mk _ d :=
    Quot.sound (TiltedIsing.Impl.sameSpinComponent_period n Θ₁ Θ₂ M σ.1 σ.2 hperiod)
  have hrightperiod : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
      (d + TiltedIsing.unitVec b.2 - (b.1 + TiltedIsing.unitVec b.2)) := hendperiod
  have hright : Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1)
      (b.1 + TiltedIsing.unitVec b.2) = Quot.mk _ (d + TiltedIsing.unitVec b.2) :=
    Quot.sound (TiltedIsing.Impl.sameSpinComponent_period n Θ₁ Θ₂ M σ.1 σ.2 hrightperiod)
  apply Finset.mem_image.mpr
  exact ⟨b', hcell, by
    dsimp [gasPhaseEdge, b']
    rw [hleft, hright]⟩

/-- Bonds representing the same quotient plaquette belong to one plaquette component. -/
private theorem gas_samePlaquetteComponent_of_sameCylinderPlaquette
    (n Θ₁ Θ₂ : ℕ+) (σ : Cube → Bool) (b b' : Bond)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (hb' : σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2))
    (h : SameCylinderPlaquette n Θ₁ Θ₂ b b') :
    TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b' := by
  rcases h with ⟨δ, hδ, rfl⟩
  have hnegative : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
      (b'.1 - (translateBond δ b').1) := by
    have heq : b'.1 - (translateBond δ b').1 = -δ := by
      simp [translateBond]
    rw [heq]
    exact TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hδ
  exact Relation.ReflTransGen.single ⟨hb, hb', Or.inr ⟨rfl, hnegative⟩⟩

/-- Quotient-adjacent plaquettes belong to one plaquette component. -/
private theorem gas_samePlaquetteComponent_of_cylinderPlaquetteAdj
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (b b' : Bond)
    (hb : σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2))
    (hb' : σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2))
    (h : CylinderPlaquetteAdj n Θ₁ Θ₂ b b') :
    TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b b' := by
  rcases h with ⟨δ, hδ, hadj⟩
  let bshift := translateBond δ b'
  have hstartPeriod : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (bshift.1 - b'.1) := by
    simpa [bshift, translateBond] using hδ
  have hendPeriod : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
      (bshift.1 + TiltedIsing.unitVec bshift.2 -
        (b'.1 + TiltedIsing.unitVec b'.2)) := by
    have heq : bshift.1 + TiltedIsing.unitVec bshift.2 -
        (b'.1 + TiltedIsing.unitVec b'.2) = bshift.1 - b'.1 := by
      simp [bshift, translateBond]
    rw [heq]
    exact hstartPeriod
  have hstart := TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M σ hσ hstartPeriod
  have hend := TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M σ hσ hendPeriod
  have hbshift : σ bshift.1 ≠ σ (bshift.1 + TiltedIsing.unitVec bshift.2) := by
    rw [← hstart, ← hend]
    exact hb'
  have hleft : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ b bshift :=
    Relation.ReflTransGen.single ⟨hb, hbshift, Or.inl hadj⟩
  have hnegative : TiltedIsing.InPeriodLattice n Θ₁ Θ₂
      (b'.1 - bshift.1) := by
    have heq : b'.1 - bshift.1 = -(bshift.1 - b'.1) := by abel
    rw [heq]
    exact TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hstartPeriod
  have hright : TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ bshift b' :=
    Relation.ReflTransGen.single ⟨hbshift, hb', Or.inr ⟨rfl, hnegative⟩⟩
  exact Relation.ReflTransGen.trans hleft hright

/-- When there is one end-separating component, the middle edge is the unique edge between the
two end vertices (§6.6.1 [`sec:ising-bubbles`]). -/
theorem gasMiddleEdge_eq_ends (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ErasureCylinderConfig n Θ₁ Θ₂ M)
    (hK : TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ = 1) :
    TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ =
      (Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1),
        Quot.mk _ (0, 0, (M : ℤ) + 1)) := by
  let lo : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
    Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi : Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) :=
    Quot.mk _ (0, 0, (M : ℤ) + 1)
  let htree := (TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2).2.2.1
  let p := Classical.choose (htree.existsUnique_path lo hi)
  have hlen : p.length = 1 := by
    simpa only [TiltedIsing.Impl.Erasure.endSeparatingCount_eq_path_length] using hK
  have hp0 : p.getVert 0 = lo := by simp [p]
  have hp1 : p.getVert 1 = hi := by
    have hpend : p.getVert p.length = hi := by simp [p]
    simpa [hlen] using hpend
  change (p.getVert ((p.length - 1) / 2), p.getVert ((p.length + 1) / 2)) = (lo, hi)
  rw [hlen]
  exact Prod.ext hp0 hp1

/-- Recover a spin-component path from equality in its quotient carrier. -/
private theorem gasSameSpinComponent_of_quot_eq (n Θ₁ Θ₂ : ℕ+)
    (σ : Cube → Bool) {c d : Cube}
    (h : Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ) c = Quot.mk _ d) :
    TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ c d := by
  letI : Setoid Cube := {
    r := TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ
    iseqv := {
      refl := fun _ => Relation.ReflTransGen.refl
      symm := by
        intro a b hab
        exact TiltedIsing.Impl.sameSpinComponent_symm n Θ₁ Θ₂ σ hab
      trans := by
        intro a b c hab hbc
        exact Relation.ReflTransGen.trans hab hbc
    }
  }
  change Quotient.mk _ c = Quotient.mk _ d at h
  exact Quotient.exact h

private theorem gas_not_ne_not_bool (a b : Bool) :
    Bool.not a ≠ Bool.not b ↔ a ≠ b := by
  cases a <;> cases b <;> simp

/-- Every phase-graph edge other than the one-sheet interface edge determines a unique zero-end
contour, namely the complement of its phase-tree cochain. -/
theorem contour_of_off_interface_edge (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ErasureCylinderConfig n Θ₁ Θ₂ M)
    (hK : TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ = 1)
    (e : Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1)))
    (he : e ∈ gasPhaseEdges n Θ₁ Θ₂ M σ)
    (hoff : e ≠ s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
      (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2)) :
    ∃ γ : IsingContour n Θ₁ Θ₂ M,
      γ.1 = {b' | σ.1 b'.1 ≠ σ.1 (b'.1 + TiltedIsing.unitVec b'.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1 b' = e} := by
  classical
  let b := Classical.choose (Finset.mem_image.mp he)
  have hbmem : b ∈ gasCellDisagreements n Θ₁ Θ₂ M σ :=
    (Classical.choose_spec (Finset.mem_image.mp he)).1
  have hbe : gasPhaseEdge n Θ₁ Θ₂ σ.1 b = e :=
    (Classical.choose_spec (Finset.mem_image.mp he)).2
  have hcellFinite : (gasCellDisagreementSet n σ.1).Finite :=
    TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M σ.1 σ.2
  have hbmemSet : b ∈ gasCellDisagreementSet n σ.1 := hcellFinite.mem_toFinset.mp hbmem
  rcases hbmemSet with ⟨_, _, _, _, hb⟩
  obtain ⟨τ, hτ, _huniq⟩ :=
    TiltedIsing.Impl.Tetris.phaseTree_torus_cochain_spin_and_incidence
      n Θ₁ Θ₂ M σ.1 σ.2 b hb
  let lo : Cube := (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi : Cube := (0, 0, (M : ℤ) + 1)
  let mid := TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ
  have hmid : mid = (Quot.mk _ lo, Quot.mk _ hi) := by
    simpa [lo, hi, mid] using gasMiddleEdge_eq_ends n Θ₁ Θ₂ M σ hK
  obtain ⟨bstar, hbstar, hbstarMid⟩ :=
    TiltedIsing.Impl.Erasure.erasureMiddleEdge_has_disagreement_bond n Θ₁ Θ₂ M
      σ
  have hbstarEdge : gasPhaseEdge n Θ₁ Θ₂ σ.1 bstar = s(mid.1, mid.2) := by
    rcases hbstarMid with h | h
    · simpa [gasPhaseEdge] using congrArg (fun p => s(p.1, p.2)) h
    · calc
        gasPhaseEdge n Θ₁ Θ₂ σ.1 bstar = s(mid.2, mid.1) := by
          simpa [gasPhaseEdge] using congrArg (fun p => s(p.2, p.1)) h
        _ = s(mid.1, mid.2) := Sym2.eq_swap
  have hnotcomp : ¬ TiltedIsing.SamePlaquetteComponent n Θ₁ Θ₂ σ.1 b bstar := by
    intro hcomp
    have hedge := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
      n Θ₁ Θ₂ M σ.1 σ.2 b bstar hb hbstar).mp hcomp
    apply hoff
    calc
      e = gasPhaseEdge n Θ₁ Θ₂ σ.1 b := hbe.symm
      _ = gasPhaseEdge n Θ₁ Θ₂ σ.1 bstar := hedge
      _ = s(mid.1, mid.2) := hbstarEdge
  have hτbstar : τ bstar.1 = τ (bstar.1 + TiltedIsing.unitVec bstar.2) := by
    by_contra hneq
    exact hnotcomp ((hτ.2.1 bstar).mp hneq)
  have hends : τ lo = τ hi := by
    rcases hbstarMid with h | h
    · have hp : (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) bstar.1,
        Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1)
          (bstar.1 + TiltedIsing.unitVec bstar.2)) =
          (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) lo,
            Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) hi) := by
        simpa [mid] using h.trans hmid
      rcases Prod.mk.inj hp with ⟨hstartEq, hendEq⟩
      have hstart := gasSameSpinComponent_of_quot_eq n Θ₁ Θ₂ σ.1 hstartEq
      have hend := gasSameSpinComponent_of_quot_eq n Θ₁ Θ₂ σ.1 hendEq
      calc
        τ lo = τ bstar.1 := (hτ.2.2.2.1 _ _ hstart).symm
        _ = τ (bstar.1 + TiltedIsing.unitVec bstar.2) := hτbstar
        _ = τ hi := hτ.2.2.2.1 _ _ hend
    · have hp : (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1)
        (bstar.1 + TiltedIsing.unitVec bstar.2),
          Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) bstar.1) =
          (Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) lo,
            Quot.mk (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1) hi) := by
        simpa [mid] using h.trans hmid
      rcases Prod.mk.inj hp with ⟨hendEq, hstartEq⟩
      have hend := gasSameSpinComponent_of_quot_eq n Θ₁ Θ₂ σ.1 hendEq
      have hstart := gasSameSpinComponent_of_quot_eq n Θ₁ Θ₂ σ.1 hstartEq
      calc
        τ lo = τ (bstar.1 + TiltedIsing.unitVec bstar.2) :=
          (hτ.2.2.2.1 _ _ hend).symm
        _ = τ bstar.1 := hτbstar.symm
        _ = τ hi := hτ.2.2.2.1 _ _ hstart
  have hphase := TiltedIsing.phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2
  have hbottom : ∀ c d, TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c →
      TiltedIsing.InBottomSlab n Θ₁ Θ₂ M d → τ c = τ d := by
    intro c d hc hd
    have hclo := hphase.1 c hc
    have hdlo := hphase.1 d hd
    exact hτ.2.2.2.1 _ _ (hclo.trans
      (TiltedIsing.Impl.sameSpinComponent_symm n Θ₁ Θ₂ σ.1 hdlo))
  have htop : ∀ c d, TiltedIsing.InTopSlab n Θ₁ Θ₂ M c →
      TiltedIsing.InTopSlab n Θ₁ Θ₂ M d → τ c = τ d := by
    intro c d hc hd
    have chi := hphase.2.1 c hc
    have dhi := hphase.2.1 d hd
    exact hτ.2.2.2.1 _ _ (chi.trans
      (TiltedIsing.Impl.sameSpinComponent_symm n Θ₁ Θ₂ σ.1 dhi))
  have hlo : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M lo := by
    exact TiltedIsing.Impl.lowerEnd_inBottomSlab n Θ₁ Θ₂ M
  have hhi : TiltedIsing.InTopSlab n Θ₁ Θ₂ M hi := by
    exact TiltedIsing.Impl.upperEnd_inTopSlab n Θ₁ Θ₂ M
  have hbase : τ lo = true := by simpa [lo] using hτ.2.2.1
  obtain ⟨γ, hγ⟩ := contour_of_zero_end_component_cochain n Θ₁ Θ₂ M σ.1 τ
    hτ.1 hbottom htop hbase hends b hτ.2.1
  refine ⟨γ, ?_⟩
  ext b'
  constructor
  · intro hbγ
    have hτneg : Bool.not (τ b'.1) ≠
        Bool.not (τ (b'.1 + TiltedIsing.unitVec b'.2)) := by
      rw [hγ] at hbγ
      change Bool.not (τ b'.1) ≠ Bool.not (τ (b'.1 + TiltedIsing.unitVec b'.2)) at hbγ
      exact hbγ
    have hτdiff : τ b'.1 ≠ τ (b'.1 + TiltedIsing.unitVec b'.2) :=
      (gas_not_ne_not_bool _ _).mp hτneg
    have hcomp := (hτ.2.1 b').mp hτdiff
    have hb' := TiltedIsing.Impl.samePlaquetteComponent_disagreement
      n Θ₁ Θ₂ σ.1 hb hcomp
    have hedge := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
      n Θ₁ Θ₂ M σ.1 σ.2 b b' hb hb').mp hcomp
    exact ⟨hb', hedge.symm.trans hbe⟩
  · rintro ⟨hb', hedge⟩
    have hcomp := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
      n Θ₁ Θ₂ M σ.1 σ.2 b b' hb hb').mpr (hbe.trans hedge.symm)
    have hτdiff := (hτ.2.1 b').mpr hcomp
    have hτneg : Bool.not (τ b'.1) ≠
        Bool.not (τ (b'.1 + TiltedIsing.unitVec b'.2)) :=
      (gas_not_ne_not_bool _ _).mpr hτdiff
    rw [hγ]
    change Bool.not (τ b'.1) ≠ Bool.not (τ (b'.1 + TiltedIsing.unitVec b'.2))
    exact hτneg

/-- Choose the unique contour carried by a non-interface phase-tree edge. -/
@[expose] noncomputable def gasContourForOffEdge (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ErasureCylinderConfig n Θ₁ Θ₂ M)
    (hK : TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ = 1)
    (e : {e : Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1)) //
      e ∈ gasPhaseEdges n Θ₁ Θ₂ M σ ∧
        e ≠ s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
          (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2)}) :
    IsingContour n Θ₁ Θ₂ M :=
  Classical.choose (contour_of_off_interface_edge n Θ₁ Θ₂ M σ hK e.1 e.2.1 e.2.2)

/-- The reverse map extracts the closed contours indexed by the phase-tree edges away from the
unique end-separating interface (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] noncomputable def oneSheetContourFamily (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I) : Finset (IsingContour n Θ₁ Θ₂ M) := by
  classical
  let E := (gasPhaseEdges n Θ₁ Θ₂ M σ.1).filter (fun e =>
    e ≠ s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
      (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2))
  exact E.attach.image (fun e => gasContourForOffEdge n Θ₁ Θ₂ M σ.1 σ.2.2
    ⟨e.1, (Finset.mem_filter.mp e.2).1, by simpa [E] using (Finset.mem_filter.mp e.2).2⟩)

/-- The contour chosen for a phase edge has exactly the disagreement bonds of that plaquette
component. -/
theorem gasContourForOffEdge_spec (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ErasureCylinderConfig n Θ₁ Θ₂ M)
    (hK : TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ M σ = 1)
    (e : {e : Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1)) //
      e ∈ gasPhaseEdges n Θ₁ Θ₂ M σ ∧
        e ≠ s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
          (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2)}) :
    (gasContourForOffEdge n Θ₁ Θ₂ M σ hK e).1 =
      {b' | σ.1 b'.1 ≠ σ.1 (b'.1 + TiltedIsing.unitVec b'.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1 b' = e.1} := by
  exact Classical.choose_spec (contour_of_off_interface_edge n Θ₁ Θ₂ M σ hK
    e.1 e.2.1 e.2.2)

/-- Every member of the extracted reverse family is the contour of a unique phase edge away from
the interface edge. -/
theorem oneSheetContourFamily_mem_spec (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I)
    {γ : IsingContour n Θ₁ Θ₂ M}
    (hγ : γ ∈ oneSheetContourFamily n Θ₁ Θ₂ M I σ) :
    ∃ e : Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1.1)),
      e ∈ gasPhaseEdges n Θ₁ Θ₂ M σ.1 ∧
      e ≠ s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
        (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2) ∧
      γ.1 = {b' | σ.1.1 b'.1 ≠ σ.1.1 (b'.1 + TiltedIsing.unitVec b'.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b' = e} := by
  classical
  let E := (gasPhaseEdges n Θ₁ Θ₂ M σ.1).filter (fun e =>
    e ≠ s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
      (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2))
  rw [oneSheetContourFamily, Finset.mem_image] at hγ
  obtain ⟨e, _he, hγEq⟩ := hγ
  have hefilter := Finset.mem_filter.mp e.2
  let ek : {e : Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1.1)) //
      e ∈ gasPhaseEdges n Θ₁ Θ₂ M σ.1 ∧
        e ≠ s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
          (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2)} :=
    ⟨e.1, hefilter.1, hefilter.2⟩
  refine ⟨e.1, hefilter.1, hefilter.2, ?_⟩
  rw [← hγEq]
  exact gasContourForOffEdge_spec n Θ₁ Θ₂ M σ.1 σ.2.2 ek

/-- Every off-interface phase edge contributes its chosen contour to the extracted family. -/
theorem oneSheetContourFamily_contains_offEdge (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I)
    (e : Sym2 (Quot (TiltedIsing.SameSpinComponent n Θ₁ Θ₂ σ.1.1)))
    (he : e ∈ gasPhaseEdges n Θ₁ Θ₂ M σ.1)
    (heoff : e ≠ s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
      (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2)) :
    gasContourForOffEdge n Θ₁ Θ₂ M σ.1 σ.2.2 ⟨e, he, heoff⟩ ∈
      oneSheetContourFamily n Θ₁ Θ₂ M I σ := by
  classical
  rw [oneSheetContourFamily]
  apply Finset.mem_image.mpr
  refine ⟨⟨e, Finset.mem_filter.mpr ⟨he, heoff⟩⟩, Finset.mem_attach _ _, ?_⟩
  rfl

/-- The binary symmetric difference of disjoint component supports is their union. -/
private theorem mem_contourListUnion_iff {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (L : List (IsingContour n Θ₁ Θ₂ M)) (b : Bond) :
    b ∈ L.foldr (fun γ S => γ.1 ∪ S) ∅ ↔ ∃ γ ∈ L, b ∈ γ.1 := by
  induction L with
  | nil => simp
  | cons γ L ih =>
      change (b ∈ γ.1 ∪ L.foldr (fun δ S => δ.1 ∪ S) ∅) ↔
        ∃ δ ∈ γ :: L, b ∈ δ.1
      rw [Set.mem_union, ih]
      constructor
      · rintro (hb | ⟨δ, hδ, hbδ⟩)
        · exact ⟨γ, by simp, hb⟩
        · exact ⟨δ, by simp [hδ], hbδ⟩
      · rintro ⟨δ, hδ, hbδ⟩
        simp only [List.mem_cons] at hδ
        rcases hδ with rfl | hδ
        · exact Or.inl hbδ
        · exact Or.inr ⟨δ, hδ, hbδ⟩

private theorem contourListSupport_eq_union_of_pairwise_disjoint
    {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (L : List (IsingContour n Θ₁ Θ₂ M))
    (hnodup : L.Nodup)
    (hdisj : ∀ γ ∈ L, ∀ δ ∈ L, γ ≠ δ → Disjoint γ.1 δ.1) :
    contourListSupport L = L.foldr (fun γ S => γ.1 ∪ S) ∅ := by
  revert hnodup hdisj
  induction L with
  | nil => intro hnodup hdisj; rfl
  | cons γ L ih =>
      intro hnodup hdisj
      have htail : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint a.1 b.1 := by
        intro a ha b hb hab
        exact hdisj a (by simp [ha]) b (by simp [hb]) hab
      have hγtail : ∀ δ ∈ L, Disjoint γ.1 δ.1 := by
        intro δ hδ
        apply hdisj γ (by simp) δ (by simp [hδ]) (by
          intro heq
          subst δ
          exact (List.nodup_cons.mp hnodup).1 hδ)
      have hdisjUnion : Disjoint γ.1 (L.foldr (fun δ S => δ.1 ∪ S) ∅) := by
        apply Set.disjoint_left.mpr
        intro b hb htailMem
        obtain ⟨δ, hδ, hbδ⟩ := (mem_contourListUnion_iff L b).mp htailMem
        exact (Set.disjoint_left.mp (hγtail δ hδ)) hb hbδ
      have hsymm : γ.1 ∆ (L.foldr (fun δ S => δ.1 ∪ S) ∅) =
          γ.1 ∪ L.foldr (fun δ S => δ.1 ∪ S) ∅ := by
        ext b
        rw [Set.mem_symmDiff, Set.mem_union]
        constructor
        · rintro (⟨hbγ, _⟩ | ⟨hbrest, _⟩)
          · exact Or.inl hbγ
          · exact Or.inr hbrest
        · intro hb
          rcases hb with hbγ | hbrest
          · exact Or.inl ⟨hbγ, fun hbrest =>
              (Set.disjoint_left.mp hdisjUnion) hbγ hbrest⟩
          · exact Or.inr ⟨hbrest, fun hbγ =>
              (Set.disjoint_left.mp hdisjUnion) hbγ hbrest⟩
      change γ.1 ∆ contourListSupport L =
        γ.1 ∪ L.foldr (fun δ S => δ.1 ∪ S) ∅
      rw [ih (List.nodup_cons.mp hnodup).2 htail, hsymm]

/-- A compatible family has pairwise disjoint plaquette supports. -/
private theorem compatible_family_supports_disjoint {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (F : Finset (IsingContour n Θ₁ Θ₂ M))
    (hF : IsCompatibleContourFamily F) :
    ∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → Disjoint γ.1 δ.1 := by
  intro γ hγ δ hδ hne
  apply Set.disjoint_left.mpr
  intro b hbγ hbδ
  have hperiod : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (0, 0, 0) :=
    ⟨0, 0, by simp⟩
  have hsame : SameCylinderPlaquette n Θ₁ Θ₂ b b := by
    refine ⟨(0, 0, 0), hperiod, ?_⟩
    rcases b with ⟨c, i⟩
    rcases c with ⟨x, y, z⟩
    simp [translateBond]
  have hbad : contoursIncompatible γ δ := ⟨b, hbγ, b, hbδ, Or.inl hsame⟩
  exact (hF γ hγ δ hδ hne hbad).elim

/-- Convert a pairwise disjoint contour family to the union of its plaquette supports. -/
theorem contourFamilySupport_eq_union {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (F : Finset (IsingContour n Θ₁ Θ₂ M))
    (hF : IsCompatibleContourFamily F) :
    contourListSupport F.toList = F.toList.foldr (fun γ S => γ.1 ∪ S) ∅ :=
  contourListSupport_eq_union_of_pairwise_disjoint F.toList
    (Finset.nodup_toList F)
    (by
      intro γ hγ δ hδ hne
      exact compatible_family_supports_disjoint F hF γ (Finset.mem_toList.mp hγ)
        δ (Finset.mem_toList.mp hδ) hne)

/-- Distinct members of the extracted family are pairwise compatible. -/
theorem oneSheetContourFamily_compatible (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I) :
    IsCompatibleContourFamily (oneSheetContourFamily n Θ₁ Θ₂ M I σ) := by
  intro γ hγ δ hδ hne
  obtain ⟨e, he, heoff, hγsupport⟩ :=
    oneSheetContourFamily_mem_spec n Θ₁ Θ₂ M I σ hγ
  obtain ⟨f, hf, hfoff, hδsupport⟩ :=
    oneSheetContourFamily_mem_spec n Θ₁ Θ₂ M I σ hδ
  have hef : e ≠ f := by
    intro hef
    apply hne
    apply Subtype.ext
    calc
      γ.1 = {b' | σ.1.1 b'.1 ≠ σ.1.1 (b'.1 + TiltedIsing.unitVec b'.2) ∧
          gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b' = e} := hγsupport
      _ = {b' | σ.1.1 b'.1 ≠ σ.1.1 (b'.1 + TiltedIsing.unitVec b'.2) ∧
          gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b' = f} := by simpa [hef]
      _ = δ.1 := hδsupport.symm
  intro hbad
  rcases hbad with ⟨b, hbmem, b', hb'mem, hsame | hadj⟩
  · have hbe : σ.1.1 b.1 ≠ σ.1.1 (b.1 + TiltedIsing.unitVec b.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b = e := by
      rw [hγsupport] at hbmem
      exact hbmem
    have hbf : σ.1.1 b'.1 ≠ σ.1.1 (b'.1 + TiltedIsing.unitVec b'.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b' = f := by
      rw [hδsupport] at hb'mem
      exact hb'mem
    have hcomp := gas_samePlaquetteComponent_of_sameCylinderPlaquette n Θ₁ Θ₂
      σ.1.1 b b' hbe.1 hbf.1 hsame
    have hedge := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
      n Θ₁ Θ₂ M σ.1.1 σ.1.2 b b' hbe.1 hbf.1).mp hcomp
    apply hef
    calc
      e = gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b := hbe.2.symm
      _ = gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b' := hedge
      _ = f := hbf.2
  · have hbe : σ.1.1 b.1 ≠ σ.1.1 (b.1 + TiltedIsing.unitVec b.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b = e := by
      rw [hγsupport] at hbmem
      exact hbmem
    have hbf : σ.1.1 b'.1 ≠ σ.1.1 (b'.1 + TiltedIsing.unitVec b'.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b' = f := by
      rw [hδsupport] at hb'mem
      exact hb'mem
    have hcomp := gas_samePlaquetteComponent_of_cylinderPlaquetteAdj n Θ₁ Θ₂ M
      σ.1.1 σ.1.2 b b' hbe.1 hbf.1 hadj
    have hedge := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
      n Θ₁ Θ₂ M σ.1.1 σ.1.2 b b' hbe.1 hbf.1).mp hcomp
    apply hef
    calc
      e = gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b := hbe.2.symm
      _ = gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b' := hedge
      _ = f := hbf.2

/-- The erased interface consists precisely of the plaquette component carried by the middle
phase-tree edge. -/
private theorem gas_erasureBonds_phaseEdge (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ErasureCylinderConfig n Θ₁ Θ₂ M) (b : Bond) :
    b ∈ TiltedIsing.Impl.Tetris.disagreementBonds
        (TiltedIsing.isingErasure n Θ₁ Θ₂ M σ) ↔
      σ.1 b.1 ≠ σ.1 (b.1 + TiltedIsing.unitVec b.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1 b =
          s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
            (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2) := by
  classical
  let bstarPair := TiltedIsing.Impl.Erasure.erasureMiddleEdge_has_disagreement_bond
    n Θ₁ Θ₂ M σ
  obtain ⟨bstar, hbstar, hbstarMid⟩ := bstarPair
  have hbstarEdge : gasPhaseEdge n Θ₁ Θ₂ σ.1 bstar =
      s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
        (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2) := by
    rcases hbstarMid with h | h
    · simpa [gasPhaseEdge] using congrArg (fun p => s(p.1, p.2)) h
    · calc
        gasPhaseEdge n Θ₁ Θ₂ σ.1 bstar =
            s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2,
              (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1) := by
          simpa [gasPhaseEdge] using congrArg (fun p => s(p.2, p.1)) h
        _ = s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
            (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2) := Sym2.eq_swap
  have hcut := TiltedIsing.Impl.Erasure.bubble_free_cut n Θ₁ Θ₂ M σ
  constructor
  · intro hbI
    have hIsErasure : TiltedIsing.IsErasureBond n Θ₁ Θ₂ M σ b := by
      exact (hcut.2.1 b).mp hbI
    have hcomp := (TiltedIsing.Impl.Erasure.isErasureBond_iff_selectedComponent
      n Θ₁ Θ₂ M σ bstar hbstar hbstarMid b).mp hIsErasure
    have hb := TiltedIsing.Impl.samePlaquetteComponent_disagreement
      n Θ₁ Θ₂ σ.1 hbstar hcomp
    have hedge := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
      n Θ₁ Θ₂ M σ.1 σ.2 bstar b hbstar hb).mp hcomp
    refine ⟨hb, ?_⟩
    calc
      gasPhaseEdge n Θ₁ Θ₂ σ.1 b = gasPhaseEdge n Θ₁ Θ₂ σ.1 bstar := hedge.symm
      _ = s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).1,
        (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ).2) := hbstarEdge
  · rintro ⟨hb, hedge⟩
    have hcomp := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
      n Θ₁ Θ₂ M σ.1 σ.2 bstar b hbstar hb).mpr (hbstarEdge.trans hedge.symm)
    have hIsErasure := (TiltedIsing.Impl.Erasure.isErasureBond_iff_selectedComponent
      n Θ₁ Θ₂ M σ bstar hbstar hbstarMid b).mpr hcomp
    have hbI := (hcut.2.1 b).mpr hIsErasure
    change TiltedIsing.isingErasure n Θ₁ Θ₂ M σ b.1 ≠
      TiltedIsing.isingErasure n Θ₁ Θ₂ M σ (b.1 + TiltedIsing.unitVec b.2)
    exact hbI

/-- The extracted closed contours avoid the erased interface and therefore form a restricted
hard-core gas family (§6.6.1 [`sec:ising-bubbles`]). -/
theorem oneSheetContourFamily_avoidsInterface (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I) :
    ∀ γ ∈ oneSheetContourFamily n Θ₁ Θ₂ M I σ,
      ¬ contourIncompatibleWithInterface γ
        (TiltedIsing.Impl.Tetris.disagreementBonds I.1.1) := by
  intro γ hγ hincompatible
  obtain ⟨e, he, heoff, hγsupport⟩ :=
    oneSheetContourFamily_mem_spec n Θ₁ Θ₂ M I σ hγ
  rcases hincompatible with ⟨b, hbγ, b', hbI, hsame | hadj⟩
  · have hbe : σ.1.1 b.1 ≠ σ.1.1 (b.1 + TiltedIsing.unitVec b.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b = e := by
      rw [hγsupport] at hbγ
      exact hbγ
    have hbI' : b' ∈ TiltedIsing.Impl.Tetris.disagreementBonds
        (TiltedIsing.isingErasure n Θ₁ Θ₂ M σ.1) := by
      have hIeq := congrArg (fun J : ErasureInterface n Θ₁ Θ₂ M => J.1.1) σ.2.1
      have hIconfig : I.1.1 = TiltedIsing.isingErasure n Θ₁ Θ₂ M σ.1 := by
        calc
          I.1.1 = (erasureInterfaceOfConfig n Θ₁ Θ₂ M σ.1).1.1 := hIeq.symm
          _ = TiltedIsing.isingErasure n Θ₁ Θ₂ M σ.1 := rfl
      rw [hIconfig] at hbI
      exact hbI
    have hbi := (gas_erasureBonds_phaseEdge n Θ₁ Θ₂ M σ.1 b').mp hbI'
    have hcomp := gas_samePlaquetteComponent_of_sameCylinderPlaquette n Θ₁ Θ₂
      σ.1.1 b b' hbe.1 hbi.1 hsame
    have hedge := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
      n Θ₁ Θ₂ M σ.1.1 σ.1.2 b b' hbe.1 hbi.1).mp hcomp
    apply heoff
    calc
      e = gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b := hbe.2.symm
      _ = gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b' := hedge
      _ = s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
        (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2) := hbi.2
  · have hbe : σ.1.1 b.1 ≠ σ.1.1 (b.1 + TiltedIsing.unitVec b.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b = e := by
      rw [hγsupport] at hbγ
      exact hbγ
    have hbI' : b' ∈ TiltedIsing.Impl.Tetris.disagreementBonds
        (TiltedIsing.isingErasure n Θ₁ Θ₂ M σ.1) := by
      have hIeq := congrArg (fun J : ErasureInterface n Θ₁ Θ₂ M => J.1.1) σ.2.1
      have hIconfig : I.1.1 = TiltedIsing.isingErasure n Θ₁ Θ₂ M σ.1 := by
        calc
          I.1.1 = (erasureInterfaceOfConfig n Θ₁ Θ₂ M σ.1).1.1 := hIeq.symm
          _ = TiltedIsing.isingErasure n Θ₁ Θ₂ M σ.1 := rfl
      rw [hIconfig] at hbI
      exact hbI
    have hbi := (gas_erasureBonds_phaseEdge n Θ₁ Θ₂ M σ.1 b').mp hbI'
    have hcomp := gas_samePlaquetteComponent_of_cylinderPlaquetteAdj n Θ₁ Θ₂ M
      σ.1.1 σ.1.2 b b' hbe.1 hbi.1 hadj
    have hedge := (TiltedIsing.Impl.Erasure.plaquette_component_iff_phase_edge_eq
      n Θ₁ Θ₂ M σ.1.1 σ.1.2 b b' hbe.1 hbi.1).mp hcomp
    apply heoff
    calc
      e = gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b := hbe.2.symm
      _ = gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b' := hedge
      _ = s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
        (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2) := hbi.2

private theorem oneSheetContourFamily_support_eq_offMiddle (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I) :
    contourListSupport (oneSheetContourFamily n Θ₁ Θ₂ M I σ).toList =
      {b | σ.1.1 b.1 ≠ σ.1.1 (b.1 + TiltedIsing.unitVec b.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b ≠
          s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
            (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2)} := by
  let F := oneSheetContourFamily n Θ₁ Θ₂ M I σ
  have hcompat : IsCompatibleContourFamily F :=
    oneSheetContourFamily_compatible n Θ₁ Θ₂ M I σ
  rw [contourFamilySupport_eq_union F hcompat]
  ext b
  rw [mem_contourListUnion_iff]
  constructor
  · rintro ⟨γ, hγ, hbγ⟩
    obtain ⟨e, he, heoff, hsupport⟩ :=
      oneSheetContourFamily_mem_spec n Θ₁ Θ₂ M I σ (Finset.mem_toList.mp hγ)
    rw [hsupport] at hbγ
    exact ⟨hbγ.1, by rw [hbγ.2]; exact heoff⟩
  · rintro ⟨hb, heoff⟩
    have he := gasPhaseEdge_mem n Θ₁ Θ₂ M σ.1 b hb
    let γ := gasContourForOffEdge n Θ₁ Θ₂ M σ.1 σ.2.2 ⟨
      gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b, he, heoff⟩
    have hγ : γ ∈ F := by
      dsimp [γ, F]
      exact oneSheetContourFamily_contains_offEdge n Θ₁ Θ₂ M I σ
        (gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b) he heoff
    have hbγ : b ∈ γ.1 := by
      rw [gasContourForOffEdge_spec]
      exact ⟨hb, rfl⟩
    exact ⟨γ, Finset.mem_toList.mpr hγ, hbγ⟩

private theorem oneSheetFiber_interface_disagreement_spec (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I) (b : Bond) :
    b ∈ disagreementBonds I.1.1 ↔
      σ.1.1 b.1 ≠ σ.1.1 (b.1 + TiltedIsing.unitVec b.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b =
          s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
            (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2) := by
  have hIeq := congrArg (fun J : ErasureInterface n Θ₁ Θ₂ M => J.1.1) σ.2.1
  have hconfig : I.1.1 = TiltedIsing.isingErasure n Θ₁ Θ₂ M σ.1 := by
    calc
      I.1.1 = (erasureInterfaceOfConfig n Θ₁ Θ₂ M σ.1).1.1 := hIeq.symm
      _ = TiltedIsing.isingErasure n Θ₁ Θ₂ M σ.1 := rfl
  rw [hconfig]
  exact gas_erasureBonds_phaseEdge n Θ₁ Θ₂ M σ.1 b

private theorem oneSheetFiber_decomposition (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I) :
    disagreementBonds σ.1.1 ∆ disagreementBonds I.1.1 =
      contourListSupport (oneSheetContourFamily n Θ₁ Θ₂ M I σ).toList := by
  have hfamily := oneSheetContourFamily_support_eq_offMiddle n Θ₁ Θ₂ M I σ
  ext b
  have hI := oneSheetFiber_interface_disagreement_spec n Θ₁ Θ₂ M I σ b
  have hI' : I.1.1 b.1 ≠ I.1.1 (b.1 + TiltedIsing.unitVec b.2) ↔
      σ.1.1 b.1 ≠ σ.1.1 (b.1 + TiltedIsing.unitVec b.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b =
          s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
            (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2) := by
    simpa [disagreementBonds] using hI
  have hF : b ∈ contourListSupport (oneSheetContourFamily n Θ₁ Θ₂ M I σ).toList ↔
      σ.1.1 b.1 ≠ σ.1.1 (b.1 + TiltedIsing.unitVec b.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b ≠
          s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
            (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2) := by
    simpa [Set.mem_setOf_eq] using congrArg (fun S : Set Bond => b ∈ S) hfamily
  simp only [Set.mem_symmDiff, disagreementBonds, Set.mem_setOf_eq]
  rw [hI', hF]
  tauto

/-- Reconstruct a one-sheet configuration from its extracted zero-end contour family by adding
the contour fillings modulo two to the interface (§6.6.1 [`sec:ising-bubbles`]). -/
theorem oneSheetContourFamily_reconstruct (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I) :
    contourFamilyToggle n Θ₁ Θ₂ M I.1.1
      (oneSheetContourFamily n Θ₁ Θ₂ M I σ) = σ.1.1 := by
  have htoggle : disagreementBonds
      (contourFamilyToggle n Θ₁ Θ₂ M I.1.1
        (oneSheetContourFamily n Θ₁ Θ₂ M I σ)) = disagreementBonds σ.1.1 := by
    change disagreementBonds
      (fun c => I.1.1 c ^^ contourListFilling n Θ₁ Θ₂ M
        (oneSheetContourFamily n Θ₁ Θ₂ M I σ).toList c) = _
    rw [disagreementBonds_xor, contourListFilling_disagreementBonds,
      ← oneSheetFiber_decomposition]
    ext b
    simp only [Set.mem_symmDiff]
    tauto
  let lo : Cube := (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  refine TiltedIsing.Impl.binary_eq_of_same_disagreements _ _ ?_ lo ?_
  · intro c i
    have hpoint := congrArg (fun S : Set Bond => (c, i) ∈ S) htoggle
    simpa [disagreementBonds] using hpoint
  ·
    have hlo := TiltedIsing.Impl.lowerEnd_inBottomSlab n Θ₁ Θ₂ M
    have hσlo := σ.1.2.2.1 _ hlo
    have hIlo := I.1.2.2.1 _ hlo
    have hfill := (contourListFilling_closed n Θ₁ Θ₂ M
      (oneSheetContourFamily n Θ₁ Θ₂ M I σ).toList).2.1 lo hlo
    simpa [contourFamilyToggle, contourFamilyFilling, hσlo, hIlo, hfill, lo]

private def gasCellSupportSet (n : ℕ+) (S : Set Bond) : Set Bond :=
  {b | 0 ≤ b.1.1 ∧ b.1.1 < ((n : ℕ) : ℤ) ∧
    0 ≤ b.1.2.1 ∧ b.1.2.1 < ((n : ℕ) : ℤ) ∧ b ∈ S}

private def contourFamilyCellSupportSet (n : ℕ+)
    {Θ₁ Θ₂ : ℕ+} {M : ℕ} (F : Finset (IsingContour n Θ₁ Θ₂ M)) : Set Bond :=
  {b | ∃ γ : IsingContour n Θ₁ Θ₂ M, γ ∈ F ∧
    b ∈ gasCellSupportSet n γ.1}

private theorem isingEnergy_eq_gasCellSupportSet (n : ℕ+) (τ : Cube → Bool) :
    TiltedIsing.isingEnergy n τ =
      (gasCellSupportSet n (disagreementBonds τ)).ncard := by
  unfold TiltedIsing.isingEnergy gasCellSupportSet disagreementBonds TiltedIsing.unitVec
  rfl

private theorem contourArea_eq_gasCellSupportSet (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) :
    contourArea n Θ₁ Θ₂ M γ =
      (gasCellSupportSet n γ.1).ncard := by
  unfold contourArea
  rw [isingEnergy_eq_gasCellSupportSet]
  rw [(contourFilling_spec n Θ₁ Θ₂ M γ).2.1]

private theorem contourFamilyCellSupportSet_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (F : Finset (IsingContour n Θ₁ Θ₂ M))
    (hfinite : ∀ γ ∈ F, (gasCellSupportSet n γ.1).Finite) :
    (contourFamilyCellSupportSet n F).Finite := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [contourFamilyCellSupportSet]
  | @insert γ F hγnot ih =>
      have htail : ∀ δ ∈ F, (gasCellSupportSet n δ.1).Finite := by
        intro δ hδ
        exact hfinite δ (by simp [hδ])
      have hunion : contourFamilyCellSupportSet n (insert γ F) =
          gasCellSupportSet n γ.1 ∪ contourFamilyCellSupportSet n F := by
        ext b
        simp [contourFamilyCellSupportSet, hγnot]
      rw [hunion]
      exact (hfinite γ (by simp)).union (ih htail)

private theorem contourFamilyCellSupportSet_ncard (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (F : Finset (IsingContour n Θ₁ Θ₂ M))
    (hF : IsCompatibleContourFamily F)
    (hfinite : ∀ γ ∈ F, (gasCellSupportSet n γ.1).Finite) :
    (contourFamilyCellSupportSet n F).ncard =
      ∑ γ ∈ F, (gasCellSupportSet n γ.1).ncard := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [contourFamilyCellSupportSet]
  | @insert γ F hγnot ih =>
      have htail : ∀ δ ∈ F, (gasCellSupportSet n δ.1).Finite := by
        intro δ hδ
        exact hfinite δ (by simp [hδ])
      have hFtail : IsCompatibleContourFamily F := by
        intro δ hδ η hη hne hbad
        exact hF δ (by simp [hδ]) η (by simp [hη]) hne hbad
      have hunion : contourFamilyCellSupportSet n (insert γ F) =
          gasCellSupportSet n γ.1 ∪ contourFamilyCellSupportSet n F := by
        ext b
        simp [contourFamilyCellSupportSet, hγnot]
      have hdisj : Disjoint (gasCellSupportSet n γ.1)
          (contourFamilyCellSupportSet n F) := by
        apply Set.disjoint_left.mpr
        intro b hbγ hbrest
        change ∃ δ : IsingContour n Θ₁ Θ₂ M, δ ∈ F ∧
          b ∈ gasCellSupportSet n δ.1 at hbrest
        obtain ⟨δ, hδ, hbδ⟩ := hbrest
        have hne : γ ≠ δ := by
          intro heq
          subst δ
          exact hγnot hδ
        have hsame : SameCylinderPlaquette n Θ₁ Θ₂ b b := by
          refine ⟨(0, 0, 0), ⟨0, 0, by simp⟩, ?_⟩
          rcases b with ⟨c, i⟩
          rcases c with ⟨x, y, z⟩
          simp [translateBond]
        have hbad : contoursIncompatible γ δ :=
          ⟨b, hbγ.2.2.2.2, b, hbδ.2.2.2.2, Or.inl hsame⟩
        exact (hF γ (by simp) δ (by simp [hδ]) hne hbad).elim
      rw [hunion, Set.ncard_union_eq hdisj (hfinite γ (by simp))
        (contourFamilyCellSupportSet_finite n Θ₁ Θ₂ M F htail),
        Finset.sum_insert hγnot, ih hFtail htail]

private theorem oneSheetFiber_disagreement_union (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I) :
    disagreementBonds σ.1.1 = disagreementBonds I.1.1 ∪
      contourListSupport (oneSheetContourFamily n Θ₁ Θ₂ M I σ).toList := by
  have hfamily := oneSheetContourFamily_support_eq_offMiddle n Θ₁ Θ₂ M I σ
  ext b
  have hI := oneSheetFiber_interface_disagreement_spec n Θ₁ Θ₂ M I σ b
  have hI' : I.1.1 b.1 ≠ I.1.1 (b.1 + TiltedIsing.unitVec b.2) ↔
      σ.1.1 b.1 ≠ σ.1.1 (b.1 + TiltedIsing.unitVec b.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b =
          s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
            (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2) := by
    simpa [disagreementBonds] using hI
  have hF : b ∈ contourListSupport (oneSheetContourFamily n Θ₁ Θ₂ M I σ).toList ↔
      σ.1.1 b.1 ≠ σ.1.1 (b.1 + TiltedIsing.unitVec b.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b ≠
          s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
            (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2) := by
    simpa [Set.mem_setOf_eq] using congrArg (fun S : Set Bond => b ∈ S) hfamily
  simp only [disagreementBonds, Set.mem_setOf_eq, Set.mem_union]
  rw [hI', hF]
  tauto

private theorem oneSheetFiber_cell_support_union (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I) :
    gasCellSupportSet n (disagreementBonds σ.1.1) =
      gasCellSupportSet n (disagreementBonds I.1.1) ∪
        contourFamilyCellSupportSet n
          (oneSheetContourFamily n Θ₁ Θ₂ M I σ) := by
  let F := oneSheetContourFamily n Θ₁ Θ₂ M I σ
  have hcompat : IsCompatibleContourFamily F :=
    oneSheetContourFamily_compatible n Θ₁ Θ₂ M I σ
  have hfamily := oneSheetContourFamily_support_eq_offMiddle n Θ₁ Θ₂ M I σ
  ext b
  have hI := oneSheetFiber_interface_disagreement_spec n Θ₁ Θ₂ M I σ b
  have hI' : I.1.1 b.1 ≠ I.1.1 (b.1 + TiltedIsing.unitVec b.2) ↔
      σ.1.1 b.1 ≠ σ.1.1 (b.1 + TiltedIsing.unitVec b.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b =
          s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
            (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2) := by
    simpa [disagreementBonds] using hI
  have hF : b ∈ contourFamilyCellSupportSet n F ↔
      0 ≤ b.1.1 ∧ b.1.1 < ((n : ℕ) : ℤ) ∧
      0 ≤ b.1.2.1 ∧ b.1.2.1 < ((n : ℕ) : ℤ) ∧
      σ.1.1 b.1 ≠ σ.1.1 (b.1 + TiltedIsing.unitVec b.2) ∧
        gasPhaseEdge n Θ₁ Θ₂ σ.1.1 b ≠
          s((TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).1,
            (TiltedIsing.erasureMiddleEdge n Θ₁ Θ₂ M σ.1).2) := by
    simp only [contourFamilyCellSupportSet, gasCellSupportSet, Set.mem_setOf_eq]
    constructor
    · rintro ⟨γ, hγ, ⟨hcell₁, hcell₂, hcell₃, hcell₄, hbγ⟩⟩
      have hbUnion : b ∈ F.toList.foldr (fun δ S => δ.1 ∪ S) ∅ :=
        (mem_contourListUnion_iff F.toList b).2
          ⟨γ, Finset.mem_toList.mpr hγ, hbγ⟩
      have hbSupport : b ∈ contourListSupport F.toList := by
        rw [contourFamilySupport_eq_union F hcompat]
        exact hbUnion
      have hbOff := (Set.ext_iff.mp hfamily b).mp hbSupport
      exact ⟨hcell₁, hcell₂, hcell₃, hcell₄, hbOff.1, hbOff.2⟩
    · rintro ⟨hcell₁, hcell₂, hcell₃, hcell₄, hb, heoff⟩
      have hbSupport : b ∈ contourListSupport F.toList := by
        apply (Set.ext_iff.mp hfamily b).2
        exact ⟨hb, heoff⟩
      have hbUnion : b ∈ F.toList.foldr (fun δ S => δ.1 ∪ S) ∅ := by
        rw [contourFamilySupport_eq_union F hcompat] at hbSupport
        exact hbSupport
      obtain ⟨γ, hγ, hbγ⟩ := (mem_contourListUnion_iff F.toList b).mp hbUnion
      exact ⟨γ, Finset.mem_toList.mp hγ, ⟨hcell₁, hcell₂, hcell₃, hcell₄, hbγ⟩⟩
  simp only [gasCellSupportSet, Set.mem_setOf_eq, Set.mem_union,
    disagreementBonds]
  rw [hI', hF]
  tauto

/-- The one-sheet energy splits into the interface energy and the sum of the areas of the
extracted closed contours (§6.6.1 [`sec:ising-bubbles`]). -/
theorem oneSheetContourFamily_energy_decomposition (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I) :
    TiltedIsing.isingEnergy n σ.1.1 =
      TiltedIsing.isingEnergy n I.1.1 +
        ∑ γ ∈ oneSheetContourFamily n Θ₁ Θ₂ M I σ,
          contourArea n Θ₁ Θ₂ M γ := by
  classical
  let F := oneSheetContourFamily n Θ₁ Θ₂ M I σ
  have hfamily : IsCompatibleContourFamily F :=
    oneSheetContourFamily_compatible n Θ₁ Θ₂ M I σ
  have hσfin : (gasCellSupportSet n (disagreementBonds σ.1.1)).Finite := by
    have hset : gasCellSupportSet n (disagreementBonds σ.1.1) =
        gasCellDisagreementSet n σ.1.1 := by
      ext b
      simp [gasCellSupportSet, gasCellDisagreementSet, disagreementBonds]
    rw [hset]
    exact TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M σ.1.1 σ.1.2
  have hIfin : (gasCellSupportSet n (disagreementBonds I.1.1)).Finite := by
    apply hσfin.subset
    intro b hb
    have hspec := oneSheetFiber_interface_disagreement_spec n Θ₁ Θ₂ M I σ b
    rcases hb with ⟨h₁, h₂, h₃, h₄, hbI⟩
    exact ⟨h₁, h₂, h₃, h₄, (hspec.mp hbI).1⟩
  have hfinite : ∀ γ ∈ F, (gasCellSupportSet n γ.1).Finite := by
    intro γ hγ
    apply hσfin.subset
    intro b hb
    have hspec := oneSheetContourFamily_mem_spec n Θ₁ Θ₂ M I σ
      hγ
    rcases hspec with ⟨e, he, heoff, hsupport⟩
    rw [hsupport] at hb
    rcases hb with ⟨h₁, h₂, h₃, h₄, hbσ, _⟩
    exact ⟨h₁, h₂, h₃, h₄, hbσ⟩
  have hdisj : Disjoint (gasCellSupportSet n (disagreementBonds I.1.1))
      (contourFamilyCellSupportSet n F) := by
    apply Set.disjoint_left.mpr
    intro b hbI hbF
    change ∃ γ : IsingContour n Θ₁ Θ₂ M, γ ∈ F ∧
      b ∈ gasCellSupportSet n γ.1 at hbF
    obtain ⟨γ, hγ, hbγ⟩ := hbF
    have hI := oneSheetFiber_interface_disagreement_spec n Θ₁ Θ₂ M I σ b
    have hF := oneSheetContourFamily_mem_spec n Θ₁ Θ₂ M I σ
      hγ
    rcases hF with ⟨e, he, heoff, hsupport⟩
    rw [hsupport] at hbγ
    rcases hbI with ⟨_, _, _, _, hbI⟩
    rcases hbγ with ⟨_, _, _, _, _, hedge⟩
    exact heoff (hedge.symm.trans (hI.mp hbI).2)
  rw [isingEnergy_eq_gasCellSupportSet, isingEnergy_eq_gasCellSupportSet,
    oneSheetFiber_cell_support_union n Θ₁ Θ₂ M I σ,
    Set.ncard_union_eq hdisj hIfin
      (contourFamilyCellSupportSet_finite n Θ₁ Θ₂ M F hfinite),
    contourFamilyCellSupportSet_ncard n Θ₁ Θ₂ M F hfamily hfinite]
  apply congrArg (fun k : ℕ => k)
  rw [Finset.sum_congr rfl]
  intro γ hγ
  exact (contourArea_eq_gasCellSupportSet n Θ₁ Θ₂ M γ).symm

end TiltedIsing.Impl.Ising

end
