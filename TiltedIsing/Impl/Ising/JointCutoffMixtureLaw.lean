-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.JointCutoffMixtureTV
public import TiltedIsing.Impl.Ising.JointCutoffWindowSum
public import TiltedIsing.Impl.Ising.JointCutoffRemoveMultipleSurfacesFinal
public import TiltedIsing.Impl.Ising.JointCutoffNormalization
import Mathlib.Tactic

/-! # The `K = 1` joint law as a mixture over erased interfaces

`prop:ising-joint-cutoff#joint-window` (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). The annealed
contour-family window law is a finite mixture, over the erased interfaces `I` of the cylinder, of
the window laws `isingErasureInterfaceWindowLaw` carried by the rooted interface of `I`, with
weights proportional to `e^{-βE(I)} Ξ_I`. This module proves the mixture identity on the atoms
and the identification of the root marginal.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open MeasureTheory TiltedIsing.Impl
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- The rooted interface of an erased interface. -/
def isingErasureInterfaceRoot {n Θ₁ Θ₂ : ℕ+} {N : ℕ} (I : ErasureInterface n Θ₁ Θ₂ N) :
    PhysicalInterfaceRoot n Θ₁ Θ₂ :=
  physicalInterfaceRootOf (physicalInterfaceBandInclusion I)

/-- The vertical height of the physical root of an erased interface. -/
def isingErasureInterfaceRootHeight {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (I : ErasureInterface n Θ₁ Θ₂ N) : ℤ :=
  physicalInterfaceRootHeight (physicalInterfaceBandInclusion I)

/-- The Boltzmann weight `e^{-βE(I)}` of the erased interface. -/
def isingErasureInterfaceBoltzmann (β : ℝ) {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (I : ErasureInterface n Θ₁ Θ₂ N) : ℝ :=
  Real.exp (-β * (TiltedIsing.isingEnergy n I.1.1 : ℝ))

/-- The total weight of the compatible contour families over the erased interface `I`. -/
def isingErasureFiberMass (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ N) : ℝ :=
  ∑' F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I,
    isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N I F

/-- The total mass of the annealed mixture. -/
def isingErasureTotalMass (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (N : ℕ) : ℝ :=
  ∑' I : ErasureInterface n Θ₁ Θ₂ N,
    isingErasureInterfaceBoltzmann β I * isingErasureFiberMass β n Θ₁ Θ₂ N I

theorem isingErasureInterface_finite (n Θ₁ Θ₂ : ℕ+) (N : ℕ) :
    Finite (ErasureInterface n Θ₁ Θ₂ N) := by
  have : Finite (ErasureCylinderConfig n Θ₁ Θ₂ N) :=
    Set.finite_coe_iff.mp (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ N)
  exact Finite.of_injective (fun I : ErasureInterface n Θ₁ Θ₂ N => I.1) Subtype.val_injective

theorem isingInterfaceCompatibleContourFamily_finite (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ N) :
    Finite (InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I) := by
  have : Finite (IsingContour n Θ₁ Θ₂ N) := isingContours_finite n Θ₁ Θ₂ N
  exact Finite.of_injective
    (fun F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I => F.1) Subtype.val_injective

theorem isingInterfaceContourFamilyWeight_pos (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ N) (F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I) :
    0 < isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N I F := by
  unfold isingInterfaceContourFamilyWeight
  apply Finset.prod_pos
  intro γ _
  simp [contourActivity]
  exact Real.exp_pos _

private theorem isingOneSheetFiberRelativeWeight_eq_contourFamilyWeight'
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (σ : OneSheetErasureFiber n Θ₁ Θ₂ M I) :
    isingOneSheetFiberRelativeWeight β n Θ₁ Θ₂ M I σ =
      isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ M I
        (oneSheetFiberContourEquiv n Θ₁ Θ₂ M I σ) := by
  let F := oneSheetFiberContourEquiv n Θ₁ Θ₂ M I σ
  have henergy := oneSheetContourFamily_energy_decomposition n Θ₁ Θ₂ M I σ
  have harea : (TiltedIsing.isingEnergy n σ.1.1 : ℝ) -
      (TiltedIsing.isingEnergy n I.1.1 : ℝ) =
      ∑ γ ∈ F.1, (contourArea n Θ₁ Θ₂ M γ : ℝ) := by
    have h := congrArg (fun z : ℕ => (z : ℝ)) henergy
    have hF : F.1 = oneSheetContourFamily n Θ₁ Θ₂ M I σ := rfl
    rw [hF]
    push_cast at h
    linarith
  rw [isingOneSheetFiberRelativeWeight, isingInterfaceContourFamilyWeight,
    harea, Finset.mul_sum, Real.exp_sum]
  have hF : F.1 = oneSheetContourFamily n Θ₁ Θ₂ M I σ := rfl
  rw [hF]
  simp [contourActivity]

/-- The total weight of the compatible contour families over `I` is the finite one-sheet fiber
partition function (`eq:ising-one-sheet-gas`, Proposition 6.23 [`prop:ising-one-sheet-contours`]). -/
theorem isingErasureFiberMass_eq (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ N) :
    isingErasureFiberMass β n Θ₁ Θ₂ N I = oneSheetErasurePartitionFunction β n Θ₁ Θ₂ N I := by
  classical
  have hfin : Finite (OneSheetErasureFiber n Θ₁ Θ₂ N I) := by
    have : Finite (ErasureCylinderConfig n Θ₁ Θ₂ N) :=
      Set.finite_coe_iff.mp (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ N)
    exact Finite.of_injective
      (fun σ : OneSheetErasureFiber n Θ₁ Θ₂ N I => σ.1) Subtype.val_injective
  let e := oneSheetFiberContourEquiv n Θ₁ Θ₂ N I
  unfold isingErasureFiberMass
  rw [← e.tsum_eq]
  have hw : ∀ σ, isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N I (e σ) =
      Real.exp (-β * ((TiltedIsing.isingEnergy n σ.1.1 : ℝ) -
        (TiltedIsing.isingEnergy n I.1.1 : ℝ))) := fun σ =>
    (isingOneSheetFiberRelativeWeight_eq_contourFamilyWeight' β n Θ₁ Θ₂ N I σ).symm
  simp_rw [hw]
  let _ : Fintype (OneSheetErasureFiber n Θ₁ Θ₂ N I) := Fintype.ofFinite _
  rw [tsum_fintype]
  unfold oneSheetErasurePartitionFunction
  congr

theorem isingErasureFiberMass_pos (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ N) :
    0 < isingErasureFiberMass β n Θ₁ Θ₂ N I := by
  rw [isingErasureFiberMass_eq]
  exact oneSheetErasurePartitionFunction_pos β n Θ₁ Θ₂ N I

theorem isingErasureFiberMass_le (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ N) :
    isingErasureFiberMass β n Θ₁ Θ₂ N I ≤ closedContourPartitionFunction n Θ₁ Θ₂ N β := by
  rw [isingErasureFiberMass_eq,
    oneSheetErasurePartitionFunction_eq_interfaceCompatibleContourPartitionFunction]
  exact interfaceCompatibleContourPartitionFunction_le_closedContourPartitionFunction
    β n Θ₁ Θ₂ N I

theorem isingErasureInterfaceBoltzmann_pos (β : ℝ) {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (I : ErasureInterface n Θ₁ Θ₂ N) : 0 < isingErasureInterfaceBoltzmann β I :=
  Real.exp_pos _

theorem isingErasureTotalMass_pos (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (N : ℕ) :
    0 < isingErasureTotalMass β n Θ₁ Θ₂ N := by
  have := isingErasureInterface_finite n Θ₁ Θ₂ N
  obtain ⟨σ, hσ, hNB⟩ := tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ N
  let I₀ : ErasureInterface n Θ₁ Θ₂ N := ⟨⟨σ, hσ⟩, hNB⟩
  unfold isingErasureTotalMass
  refine lt_of_lt_of_le ?_ (Summable.le_tsum Summable.of_finite I₀ (fun I _ =>
    (mul_pos (isingErasureInterfaceBoltzmann_pos β I)
      (isingErasureFiberMass_pos β n Θ₁ Θ₂ N I)).le))
  exact mul_pos (isingErasureInterfaceBoltzmann_pos β I₀)
    (isingErasureFiberMass_pos β n Θ₁ Θ₂ N I₀)

/-- The window law of an erased interface is a probability measure. -/
instance isingErasureInterfaceWindowLaw_isProbabilityMeasure (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ N) (A : Finset Cube) (h : ℤ) :
    IsProbabilityMeasure (isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ N I A h) := by
  have : Finite (InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I) :=
    isingInterfaceCompatibleContourFamily_finite n Θ₁ Θ₂ N I
  unfold isingErasureInterfaceWindowLaw
  exact isingLawOfWeights_probability _ _
    (fun F => (isingInterfaceContourFamilyWeight_pos β n Θ₁ Θ₂ N I F).le)
    Summable.of_finite (isingErasureFiberMass_pos β n Θ₁ Θ₂ N I)

theorem isingErasureInterfaceWindowLaw_real_apply (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ N) (A : Finset Cube) (h : ℤ) (w : A → Bool) :
    (isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ N I A h).real {w} =
      (∑' F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I,
          if (fun a : A => contourFamilyToggle n Θ₁ Θ₂ N I.1.1 F.1 (a.1 + (0, 0, h))) = w
          then isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N I F else 0) /
        isingErasureFiberMass β n Θ₁ Θ₂ N I := by
  have : Finite (InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I) :=
    isingInterfaceCompatibleContourFamily_finite n Θ₁ Θ₂ N I
  unfold isingErasureInterfaceWindowLaw
  rw [isingLawOfWeights_real_apply _ _ _ (measurableSet_singleton w)
    (fun F => (isingInterfaceContourFamilyWeight_pos β n Θ₁ Θ₂ N I F).le) Summable.of_finite]
  unfold isingErasureFiberMass
  congr 1
  apply tsum_congr
  intro F
  simp [Set.indicator_apply]

/-- **Mixture identity on the atoms.** The annealed `K = 1` joint law has atoms
`∑_I [root I = J] c_I Q_I{w}` with `c_I = e^{-βE(I)} Ξ_I / ∑_{I'} e^{-βE(I')} Ξ_{I'}` and `Q_I` the
window law of the compatible contour families of `I`, read at the height of the root of `I`
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem isingContourFamilyJointWindowLaw_real_atom (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (A : Finset Cube) (J : PhysicalInterfaceRoot n Θ₁ Θ₂) (w : A → Bool) :
    (isingContourFamilyCylinderJointWindowLaw β n Θ₁ Θ₂ N A).real {(J, w)} =
      ∑' I : ErasureInterface n Θ₁ Θ₂ N,
        if isingErasureInterfaceRoot I = J then
          (isingErasureInterfaceBoltzmann β I * isingErasureFiberMass β n Θ₁ Θ₂ N I /
              isingErasureTotalMass β n Θ₁ Θ₂ N) *
            (isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ N I A
              (isingErasureInterfaceRootHeight I)).real {w}
        else 0 := by
  classical
  have hI := isingErasureInterface_finite n Θ₁ Θ₂ N
  have hFam : ∀ I : ErasureInterface n Θ₁ Θ₂ N,
      Finite (InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I) :=
    fun I => isingInterfaceCompatibleContourFamily_finite n Θ₁ Θ₂ N I
  have hW0 : ∀ p : (Σ I : ErasureInterface n Θ₁ Θ₂ N,
      InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I),
      0 ≤ isingErasureInterfaceBoltzmann β p.1 *
        isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N p.1 p.2 := fun p =>
    mul_nonneg (isingErasureInterfaceBoltzmann_pos β p.1).le
      (isingInterfaceContourFamilyWeight_pos β n Θ₁ Θ₂ N p.1 p.2).le
  have hWs : Summable (fun p : (Σ I : ErasureInterface n Θ₁ Θ₂ N,
      InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I) =>
      isingErasureInterfaceBoltzmann β p.1 *
        isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N p.1 p.2) := Summable.of_finite
  change (isingLawOfWeights
    (fun p : (Σ I : ErasureInterface n Θ₁ Θ₂ N,
        InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I) =>
      isingErasureInterfaceBoltzmann β p.1 *
        isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N p.1 p.2)
    (fun p => (physicalInterfaceRootOf (physicalInterfaceBandInclusion p.1),
      A.restrict (interfaceVerticalTranslate
        (contourFamilyToggle n Θ₁ Θ₂ N p.1.1 p.2.1)
        (-physicalInterfaceRootHeight (physicalInterfaceBandInclusion p.1)))))).real {(J, w)} = _
  rw [isingLawOfWeights_real_apply _ _ _ (measurableSet_singleton _) hW0 hWs]
  have hden : (∑' p : (Σ I : ErasureInterface n Θ₁ Θ₂ N,
      InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I),
      isingErasureInterfaceBoltzmann β p.1 *
        isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N p.1 p.2) =
      isingErasureTotalMass β n Θ₁ Θ₂ N := by
    rw [Summable.tsum_sigma' (fun I => Summable.of_finite) hWs]
    unfold isingErasureTotalMass isingErasureFiberMass
    apply tsum_congr
    intro I
    dsimp only
    rw [tsum_mul_left]
  rw [hden]
  have hs := isingErasureTotalMass_pos β n Θ₁ Θ₂ N
  have hnum : (∑' p : (Σ I : ErasureInterface n Θ₁ Θ₂ N,
      InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I),
      ((fun p : (Σ I : ErasureInterface n Θ₁ Θ₂ N,
          InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I) =>
        (physicalInterfaceRootOf (physicalInterfaceBandInclusion p.1),
          A.restrict (interfaceVerticalTranslate
            (contourFamilyToggle n Θ₁ Θ₂ N p.1.1 p.2.1)
            (-physicalInterfaceRootHeight (physicalInterfaceBandInclusion p.1))))) ⁻¹'
          {(J, w)}).indicator
        (fun p : (Σ I : ErasureInterface n Θ₁ Θ₂ N,
            InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I) =>
          isingErasureInterfaceBoltzmann β p.1 *
            isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N p.1 p.2) p) =
      ∑' I : ErasureInterface n Θ₁ Θ₂ N,
        if isingErasureInterfaceRoot I = J then
          isingErasureInterfaceBoltzmann β I *
            ∑' F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I,
              (if (fun a : A => contourFamilyToggle n Θ₁ Θ₂ N I.1.1 F.1
                (a.1 + (0, 0, isingErasureInterfaceRootHeight I))) = w
                then isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N I F else 0)
        else 0 := by
    rw [Summable.tsum_sigma' (fun I => Summable.of_finite) (Summable.of_finite)]
    apply tsum_congr
    intro I
    have hwin : ∀ F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I,
        (A.restrict (interfaceVerticalTranslate
          (contourFamilyToggle n Θ₁ Θ₂ N I.1.1 F.1)
          (-physicalInterfaceRootHeight (physicalInterfaceBandInclusion I)))) =
          (fun a : A => contourFamilyToggle n Θ₁ Θ₂ N I.1.1 F.1
            (a.1 + (0, 0, isingErasureInterfaceRootHeight I))) := by
      intro F
      funext a
      simp [Finset.restrict, interfaceVerticalTranslate, isingErasureInterfaceRootHeight]
    have hpt : ∀ F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I,
        ((fun p : (Σ I : ErasureInterface n Θ₁ Θ₂ N,
            InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I) =>
          (physicalInterfaceRootOf (physicalInterfaceBandInclusion p.1),
            A.restrict (interfaceVerticalTranslate
              (contourFamilyToggle n Θ₁ Θ₂ N p.1.1 p.2.1)
              (-physicalInterfaceRootHeight (physicalInterfaceBandInclusion p.1))))) ⁻¹'
            {(J, w)}).indicator
          (fun p : (Σ I : ErasureInterface n Θ₁ Θ₂ N,
              InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I) =>
            isingErasureInterfaceBoltzmann β p.1 *
              isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N p.1 p.2) ⟨I, F⟩ =
        if isingErasureInterfaceRoot I = J then
          isingErasureInterfaceBoltzmann β I *
            (if (fun a : A => contourFamilyToggle n Θ₁ Θ₂ N I.1.1 F.1
                (a.1 + (0, 0, isingErasureInterfaceRootHeight I))) = w
              then isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N I F else 0)
        else 0 := by
      intro F
      simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
        hwin F]
      change (if isingErasureInterfaceRoot I = J ∧ _ = w then _ else 0) = _
      by_cases h1 : isingErasureInterfaceRoot I = J <;>
        by_cases h2 : (fun a : A => contourFamilyToggle n Θ₁ Θ₂ N I.1.1 F.1
            (a.1 + (0, 0, isingErasureInterfaceRootHeight I))) = w <;> simp [h1, h2]
    simp_rw [hpt]
    by_cases hr : isingErasureInterfaceRoot I = J
    · simp only [hr, ite_true]
      rw [tsum_mul_left]
    · simp [hr]
  have hnum' : ∀ I : ErasureInterface n Θ₁ Θ₂ N,
      isingErasureInterfaceBoltzmann β I *
        ∑' F : InterfaceCompatibleContourFamily n Θ₁ Θ₂ N I,
          (if (fun a : A => contourFamilyToggle n Θ₁ Θ₂ N I.1.1 F.1
            (a.1 + (0, 0, isingErasureInterfaceRootHeight I))) = w
            then isingInterfaceContourFamilyWeight β n Θ₁ Θ₂ N I F else 0) =
      (isingErasureInterfaceBoltzmann β I * isingErasureFiberMass β n Θ₁ Θ₂ N I) *
        (isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ N I A
          (isingErasureInterfaceRootHeight I)).real {w} := by
    intro I
    rw [isingErasureInterfaceWindowLaw_real_apply]
    have hz := (isingErasureFiberMass_pos β n Θ₁ Θ₂ N I).ne'
    field_simp
  rw [hnum, ← tsum_div_const]
  apply tsum_congr
  intro I
  by_cases hr : isingErasureInterfaceRoot I = J
  · simp only [hr, ite_true]
    rw [hnum' I]
    ring
  · simp [hr]

/-! ### Reindexing the erased interfaces by their physical roots and vertical shifts -/

theorem isingErasureInterfaceRoot_band {n Θ₁ Θ₂ : ℕ+} {N : ℕ} (J : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (k : PhysicalInterfaceBandShifts J N) :
    isingErasureInterfaceRoot (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) =
      J := by
  have h := (physicalInterfaceBandEquiv n Θ₁ Θ₂ N).apply_symm_apply ⟨J, k⟩
  exact congrArg Sigma.fst h

theorem isingErasureInterfaceRootHeight_band {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (J : PhysicalInterfaceRoot n Θ₁ Θ₂) (k : PhysicalInterfaceBandShifts J N) :
    isingErasureInterfaceRootHeight
        (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) = k.1 := by
  have h := (physicalInterfaceBandEquiv n Θ₁ Θ₂ N).apply_symm_apply ⟨J, k⟩
  exact congrArg (fun p : (Σ J' : PhysicalInterfaceRoot n Θ₁ Θ₂, PhysicalInterfaceBandShifts J' N) =>
    (p.2 : ℤ)) h

theorem isingErasureInterfaceBoltzmann_band (β : ℝ) {n Θ₁ Θ₂ : ℕ+} {N : ℕ}
    (J : PhysicalInterfaceRoot n Θ₁ Θ₂) (k : PhysicalInterfaceBandShifts J N) :
    isingErasureInterfaceBoltzmann β
        (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) =
      Real.exp (-β * (TiltedIsing.isingEnergy n J.1.1 : ℝ)) := by
  unfold isingErasureInterfaceBoltzmann
  rw [show (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)).1.1 =
    interfaceVerticalTranslate J.1.1 k.1 from rfl, physicalInterface_area_vertical]

/-- Sum over the erased interfaces, reindexed by the physical root and the fitting shift. -/
theorem tsum_erasureInterface_eq_roots (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (f : ErasureInterface n Θ₁ Θ₂ N → ℝ) :
    ∑' I, f I = ∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂,
      ∑ k : PhysicalInterfaceBandShifts J N,
        f (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) := by
  classical
  let e := physicalInterfaceBandEquiv n Θ₁ Θ₂ N
  have hfin : Finite (Σ J : PhysicalInterfaceRoot n Θ₁ Θ₂, PhysicalInterfaceBandShifts J N) :=
    have := isingErasureInterface_finite n Θ₁ Θ₂ N
    Finite.of_equiv _ e
  rw [← e.symm.tsum_eq f, Summable.tsum_sigma' (fun J => Summable.of_finite) Summable.of_finite]
  apply tsum_congr
  intro J
  rw [tsum_fintype]
  rfl

/-- The sum over the erased interfaces with a given physical root is the sum over the fitting
shifts. -/
theorem tsum_erasureInterface_root_eq (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (f : ErasureInterface n Θ₁ Θ₂ N → ℝ) (J₀ : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    ∑' I, (if isingErasureInterfaceRoot I = J₀ then f I else 0) =
      ∑ k : PhysicalInterfaceBandShifts J₀ N,
        f (physicalBandErasureInterface (physicalInterfaceBandOfShift J₀ k)) := by
  classical
  rw [tsum_erasureInterface_eq_roots]
  rw [tsum_eq_single J₀]
  · apply Finset.sum_congr rfl
    intro k _
    simp [isingErasureInterfaceRoot_band J₀ k]
  · intro J hJ
    apply Finset.sum_eq_zero
    intro k _
    have : isingErasureInterfaceRoot
        (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) ≠ J₀ := by
      rw [isingErasureInterfaceRoot_band]; exact hJ
    simp [this]

/-! ### The mixture weights and the one-sheet cutoff weights -/

/-- The common factor `2N Z⁰_Λ e^{-βN₀}` that is cancelled in the source's rooted weight
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
def isingRootedMixtureScale (β : ℝ) (n Θ₁ Θ₂ N : ℕ+) : ℝ :=
  2 * ((N : ℕ) : ℝ) * closedContourPartitionFunction n Θ₁ Θ₂ (N : ℕ) β *
    Real.exp (-β * (torusArea n Θ₁ Θ₂ : ℝ))

theorem isingRootedMixtureScale_pos (β : ℝ) (n Θ₁ Θ₂ N : ℕ+) :
    0 < isingRootedMixtureScale β n Θ₁ Θ₂ N := by
  unfold isingRootedMixtureScale
  have hN : (0 : ℝ) < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
  have hZ := closedContourPartitionFunction_pos β n Θ₁ Θ₂ (N : ℕ)
  positivity

/-- The mass of the erased interfaces with the physical root `J` is the common factor times the
rooted one-sheet cutoff weight of `J`. -/
theorem isingErasureMass_fiber_eq (β : ℝ) (n Θ₁ Θ₂ N : ℕ+)
    (J : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    ∑ k : PhysicalInterfaceBandShifts J N,
        isingErasureInterfaceBoltzmann β
            (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) *
          isingErasureFiberMass β n Θ₁ Θ₂ N
            (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) =
      isingRootedMixtureScale β n Θ₁ Θ₂ N * isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N J := by
  classical
  have hZ := (closedContourPartitionFunction_pos β n Θ₁ Θ₂ (N : ℕ)).ne'
  have hN : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  unfold isingRootedOneSheetCutoffWeight isingRootedMixtureScale
  rw [mul_div_assoc', Finset.mul_sum]
  rw [eq_div_iff (by positivity)]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [isingErasureInterfaceBoltzmann_band, isingErasureFiberMass_eq]
  have hArea : TiltedIsing.isingEnergy n (physicalInterfaceBandOfShift J k).1.1 =
      TiltedIsing.isingEnergy n J.1.1 := by
    rw [physicalInterfaceBandOfShift_val]
    exact physicalInterface_area_vertical n J.1.1 k.1
  rw [hArea]
  have hexp : Real.exp (-β * (torusArea n Θ₁ Θ₂ : ℝ)) *
      Real.exp (-β * ((TiltedIsing.isingEnergy n J.1.1 : ℝ) - (torusArea n Θ₁ Θ₂ : ℝ))) =
      Real.exp (-β * (TiltedIsing.isingEnergy n J.1.1 : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hexp]
  field_simp

theorem isingErasureTotalMass_eq (β : ℝ) (n Θ₁ Θ₂ N : ℕ+) :
    isingErasureTotalMass β n Θ₁ Θ₂ (N : ℕ) =
      isingRootedMixtureScale β n Θ₁ Θ₂ N *
        ∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N J := by
  unfold isingErasureTotalMass
  rw [tsum_erasureInterface_eq_roots, ← tsum_mul_left]
  apply tsum_congr
  intro J
  exact isingErasureMass_fiber_eq β n Θ₁ Θ₂ N J

theorem isingRootedOneSheetCutoffWeight_sum_pos (β : ℝ) (n Θ₁ Θ₂ N : ℕ+) :
    0 < ∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N J := by
  have h := isingErasureTotalMass_pos β n Θ₁ Θ₂ (N : ℕ)
  rw [isingErasureTotalMass_eq] at h
  exact pos_of_mul_pos_right h (isingRootedMixtureScale_pos β n Θ₁ Θ₂ N).le

/-- The root marginal of the mixture: the erased interfaces with root `J` carry the normalized
one-sheet cutoff mass of `J`. -/
theorem isingMixtureRootWeight_eq (β : ℝ) (n Θ₁ Θ₂ N : ℕ+)
    (J : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    ∑' I : ErasureInterface n Θ₁ Θ₂ (N : ℕ),
        (if isingErasureInterfaceRoot I = J then
          isingErasureInterfaceBoltzmann β I * isingErasureFiberMass β n Θ₁ Θ₂ (N : ℕ) I /
            isingErasureTotalMass β n Θ₁ Θ₂ (N : ℕ) else 0) =
      isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N J /
        ∑' J' : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N J' := by
  classical
  rw [tsum_erasureInterface_root_eq n Θ₁ Θ₂ (N : ℕ)
    (fun I => isingErasureInterfaceBoltzmann β I * isingErasureFiberMass β n Θ₁ Θ₂ (N : ℕ) I /
      isingErasureTotalMass β n Θ₁ Θ₂ (N : ℕ)) J]
  rw [← Finset.sum_div, isingErasureMass_fiber_eq, isingErasureTotalMass_eq]
  have h := (isingRootedMixtureScale_pos β n Θ₁ Θ₂ N).ne'
  field_simp

/-! ### The decorated law and the error of the mixture -/

open ProbabilityTheory in
/-- The spin kernel `J ↦ 𝒦_Γ(J)|_A`: the periodic local-limit window law at the reference of the
rooted interface `J` (Proposition 6.25 [`prop:ising-contour-kernel`]; Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
def isingRootedInterfaceWindowKernel (β : ℝ)
    (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (A : Finset Cube) :
    Kernel (PhysicalInterfaceRoot n Θ₁ Θ₂) (A → Bool) :=
  Kernel.ofFunOfCountable fun J =>
    matchingSectorLocalLimitPlanarPullbackWindowMeasure β hβ n Θ₁ Θ₂ M
      (isingRootedInterfaceReference J M) A

open ProbabilityTheory in
instance isingRootedInterfaceWindowKernel_markov (β : ℝ)
    (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (A : Finset Cube) :
    IsMarkovKernel (isingRootedInterfaceWindowKernel β hβ n Θ₁ Θ₂ M A) :=
  ⟨fun J => by
    unfold isingRootedInterfaceWindowKernel
    change IsProbabilityMeasure (matchingSectorLocalLimitPlanarPullbackWindowMeasure β hβ n Θ₁ Θ₂ M
      (isingRootedInterfaceReference J M) A)
    infer_instance⟩

open ProbabilityTheory in
/-- A law on rooted interfaces decorated by the kernel `𝒦_Γ(J)|_A`, as a law on the rooted
interface and the spin window (Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
def isingDecoratedRootLaw (β : ℝ)
    (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (A : Finset Cube)
    (q : Measure (PhysicalInterfaceRoot n Θ₁ Θ₂)) : Measure (IsingRootedSpinWindow n Θ₁ Θ₂ A) :=
  q ⊗ₘ isingRootedInterfaceWindowKernel β hβ n Θ₁ Θ₂ M A

instance isingDecoratedRootLaw_isProbabilityMeasure (β : ℝ)
    (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (A : Finset Cube)
    (q : Measure (PhysicalInterfaceRoot n Θ₁ Θ₂)) [IsProbabilityMeasure q] :
    IsProbabilityMeasure (isingDecoratedRootLaw β hβ n Θ₁ Θ₂ M A q) := by
  unfold isingDecoratedRootLaw
  infer_instance

theorem isingDecoratedRootLaw_real_atom (β : ℝ)
    (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (A : Finset Cube)
    (q : Measure (PhysicalInterfaceRoot n Θ₁ Θ₂)) [IsProbabilityMeasure q]
    (J : PhysicalInterfaceRoot n Θ₁ Θ₂) (w : A → Bool) :
    (isingDecoratedRootLaw β hβ n Θ₁ Θ₂ M A q).real {(J, w)} =
      q.real {J} * (matchingSectorLocalLimitPlanarPullbackWindowMeasure β hβ n Θ₁ Θ₂ M
        (isingRootedInterfaceReference J M) A).real {w} := by
  unfold isingDecoratedRootLaw
  rw [← Set.singleton_prod_singleton, Measure.real,
    Measure.compProd_apply_prod (measurableSet_singleton J) (measurableSet_singleton w),
    lintegral_singleton, ENNReal.toReal_mul, mul_comm]
  rfl

theorem jointLimitTV_nonneg' {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ jointLimitTV μ ν := tsum_nonneg (fun _ => abs_nonneg _)

/-- **The error sum of the mixture.** If, for every rooted interface `J`, the total-variation
distances of the translate window laws from `𝒦_Γ(J)|_A` sum to at most `C_A` (the translate
sum), then the `c`-averaged error of the mixture is at most `C_A Z₀ / (2 N W_M)`, where
`Z₀ = ∑_J e^{-β(E(J)-N₀)}` and `W_M` is the total rooted one-sheet cutoff weight
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem isingMixtureErrorSum_le (β : ℝ)
    (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
    (n Θ₁ Θ₂ N : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (A : Finset Cube)
    (CA : ℝ)
    (hCA : ∀ J : PhysicalInterfaceRoot n Θ₁ Θ₂,
      ∑ k : PhysicalInterfaceBandShifts J N,
        jointLimitTV (isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ N
          (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) A k.1)
          (matchingSectorLocalLimitPlanarPullbackWindowMeasure β hβ n Θ₁ Θ₂ M
            (isingRootedInterfaceReference J M) A) ≤ CA)
    (hsum : Summable (fun J : PhysicalInterfaceRoot n Θ₁ Θ₂ => isingRootedUnperturbedWeight β J)) :
    ∑' I : ErasureInterface n Θ₁ Θ₂ (N : ℕ),
        (isingErasureInterfaceBoltzmann β I * isingErasureFiberMass β n Θ₁ Θ₂ (N : ℕ) I /
            isingErasureTotalMass β n Θ₁ Θ₂ (N : ℕ)) *
          jointLimitTV (isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ (N : ℕ) I A
              (isingErasureInterfaceRootHeight I))
            (matchingSectorLocalLimitPlanarPullbackWindowMeasure β hβ n Θ₁ Θ₂ M
              (isingRootedInterfaceReference (isingErasureInterfaceRoot I) M) A) ≤
      CA * (∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedUnperturbedWeight β J) /
        (2 * ((N : ℕ) : ℝ) *
          ∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N J) := by
  classical
  let Zc := closedContourPartitionFunction n Θ₁ Θ₂ (N : ℕ) β
  let tot := isingErasureTotalMass β n Θ₁ Θ₂ (N : ℕ)
  let WM := ∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N J
  have hZc : 0 < Zc := closedContourPartitionFunction_pos β n Θ₁ Θ₂ (N : ℕ)
  have htot : 0 < tot := isingErasureTotalMass_pos β n Θ₁ Θ₂ (N : ℕ)
  have hWM : 0 < WM := isingRootedOneSheetCutoffWeight_sum_pos β n Θ₁ Θ₂ N
  have hN : (0 : ℝ) < ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
  have hCA0 : 0 ≤ CA := by
    obtain ⟨σ, hσ, hNB⟩ := tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ (N : ℕ)
    let I₀ : ErasureInterface n Θ₁ Θ₂ (N : ℕ) := ⟨⟨σ, hσ⟩, hNB⟩
    exact le_trans (Finset.sum_nonneg (fun k _ => jointLimitTV_nonneg' _ _))
      (hCA (isingErasureInterfaceRoot I₀))
  have hexp : ∀ J : PhysicalInterfaceRoot n Θ₁ Θ₂,
      Real.exp (-β * (TiltedIsing.isingEnergy n J.1.1 : ℝ)) =
        Real.exp (-β * (torusArea n Θ₁ Θ₂ : ℝ)) * isingRootedUnperturbedWeight β J := by
    intro J
    unfold isingRootedUnperturbedWeight
    rw [← Real.exp_add]
    congr 1
    ring
  let T : (J : PhysicalInterfaceRoot n Θ₁ Θ₂) → PhysicalInterfaceBandShifts J N → ℝ :=
    fun J k => jointLimitTV (isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ (N : ℕ)
      (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) A k.1)
      (matchingSectorLocalLimitPlanarPullbackWindowMeasure β hβ n Θ₁ Θ₂ M
        (isingRootedInterfaceReference J M) A)
  let f : ErasureInterface n Θ₁ Θ₂ (N : ℕ) → ℝ := fun I =>
    (isingErasureInterfaceBoltzmann β I * isingErasureFiberMass β n Θ₁ Θ₂ (N : ℕ) I / tot) *
      jointLimitTV (isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ (N : ℕ) I A
          (isingErasureInterfaceRootHeight I))
        (matchingSectorLocalLimitPlanarPullbackWindowMeasure β hβ n Θ₁ Θ₂ M
          (isingRootedInterfaceReference (isingErasureInterfaceRoot I) M) A)
  change ∑' I, f I ≤ _
  have hf0 : ∀ I, 0 ≤ f I := fun I =>
    mul_nonneg (div_nonneg (mul_nonneg (isingErasureInterfaceBoltzmann_pos β I).le
      (isingErasureFiberMass_pos β n Θ₁ Θ₂ (N : ℕ) I).le) htot.le) (jointLimitTV_nonneg' _ _)
  have hterm : ∀ (J : PhysicalInterfaceRoot n Θ₁ Θ₂) (k : PhysicalInterfaceBandShifts J N),
      f (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) ≤
        (Real.exp (-β * (TiltedIsing.isingEnergy n J.1.1 : ℝ)) * Zc / tot) * T J k := by
    intro J k
    change (isingErasureInterfaceBoltzmann β (physicalBandErasureInterface
        (physicalInterfaceBandOfShift J k)) * _ / tot) * jointLimitTV
        (isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ (N : ℕ) _ A
          (isingErasureInterfaceRootHeight (physicalBandErasureInterface
            (physicalInterfaceBandOfShift J k)))) _ ≤ _
    rw [isingErasureInterfaceRootHeight_band, isingErasureInterfaceRoot_band,
      isingErasureInterfaceBoltzmann_band]
    refine mul_le_mul_of_nonneg_right ?_ (jointLimitTV_nonneg' _ _)
    refine div_le_div_of_nonneg_right ?_ htot.le
    exact mul_le_mul_of_nonneg_left (isingErasureFiberMass_le β n Θ₁ Θ₂ (N : ℕ) _)
      (Real.exp_pos _).le
  have hcoef : ∀ J : PhysicalInterfaceRoot n Θ₁ Θ₂,
      0 ≤ Real.exp (-β * (TiltedIsing.isingEnergy n J.1.1 : ℝ)) * Zc / tot * CA := fun J =>
    mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le hZc.le) htot.le) hCA0
  have hg : Summable (fun J : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      Real.exp (-β * (TiltedIsing.isingEnergy n J.1.1 : ℝ)) * Zc / tot * CA) := by
    have := hsum.mul_left (Real.exp (-β * (torusArea n Θ₁ Θ₂ : ℝ)) * Zc / tot * CA)
    refine this.congr (fun J => ?_)
    rw [hexp J]
    ring
  rw [tsum_erasureInterface_eq_roots]
  have hJ : ∀ J : PhysicalInterfaceRoot n Θ₁ Θ₂,
      ∑ k : PhysicalInterfaceBandShifts J N,
          f (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) ≤
        Real.exp (-β * (TiltedIsing.isingEnergy n J.1.1 : ℝ)) * Zc / tot * CA := by
    intro J
    calc
      ∑ k : PhysicalInterfaceBandShifts J N,
          f (physicalBandErasureInterface (physicalInterfaceBandOfShift J k))
          ≤ ∑ k : PhysicalInterfaceBandShifts J N,
            (Real.exp (-β * (TiltedIsing.isingEnergy n J.1.1 : ℝ)) * Zc / tot) * T J k :=
        Finset.sum_le_sum (fun k _ => hterm J k)
      _ = (Real.exp (-β * (TiltedIsing.isingEnergy n J.1.1 : ℝ)) * Zc / tot) *
            ∑ k : PhysicalInterfaceBandShifts J N, T J k := by rw [Finset.mul_sum]
      _ ≤ (Real.exp (-β * (TiltedIsing.isingEnergy n J.1.1 : ℝ)) * Zc / tot) * CA :=
        mul_le_mul_of_nonneg_left (hCA J) (div_nonneg (mul_nonneg (Real.exp_pos _).le hZc.le) htot.le)
  have hsumJ : Summable (fun J : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      ∑ k : PhysicalInterfaceBandShifts J N,
        f (physicalBandErasureInterface (physicalInterfaceBandOfShift J k))) :=
    Summable.of_nonneg_of_le (fun J => Finset.sum_nonneg (fun k _ => hf0 _)) hJ hg
  refine le_trans (hsumJ.tsum_le_tsum hJ hg) ?_
  have hsumexp : ∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂,
      Real.exp (-β * (TiltedIsing.isingEnergy n J.1.1 : ℝ)) * Zc / tot * CA =
      (Real.exp (-β * (torusArea n Θ₁ Θ₂ : ℝ)) * Zc / tot * CA) *
        ∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedUnperturbedWeight β J := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro J
    rw [hexp J]
    ring
  rw [hsumexp]
  have htot_eq : tot = isingRootedMixtureScale β n Θ₁ Θ₂ N * WM :=
    isingErasureTotalMass_eq β n Θ₁ Θ₂ N
  rw [htot_eq]
  unfold isingRootedMixtureScale
  apply le_of_eq
  have hE := (Real.exp_pos (-β * (torusArea n Θ₁ Θ₂ : ℝ))).ne'
  have h1 : closedContourPartitionFunction n Θ₁ Θ₂ (N : ℕ) β ≠ 0 := hZc.ne'
  have h2 : (∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂,
    isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N J) ≠ 0 := hWM.ne'
  have h3 : ((N : ℕ) : ℝ) ≠ 0 := hN.ne'
  field_simp
  simp only [Zc, WM]
  ring

/-- **The `K = 1` joint law against a decorated rooted law.**  The `ℓ¹` distance of the
annealed `K = 1` joint law from `q ⊗ 𝒦_Γ(·)|_A` is at most the `ℓ¹` distance of the normalized
rooted one-sheet cutoff masses from `q`, plus `C_A Z₀ / (2 N W_M)`, where `C_A` bounds the
translate sum for every rooted interface (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem isingOneSheetJointWindow_tv_le_aux (β : ℝ)
    (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
    (n Θ₁ Θ₂ N : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (A : Finset Cube)
    (CA : ℝ)
    (hCA : ∀ J : PhysicalInterfaceRoot n Θ₁ Θ₂,
      ∑ k : PhysicalInterfaceBandShifts J N,
        jointLimitTV (isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ N
          (physicalBandErasureInterface (physicalInterfaceBandOfShift J k)) A k.1)
          (matchingSectorLocalLimitPlanarPullbackWindowMeasure β hβ n Θ₁ Θ₂ M
            (isingRootedInterfaceReference J M) A) ≤ CA)
    (hsum : Summable (fun J : PhysicalInterfaceRoot n Θ₁ Θ₂ => isingRootedUnperturbedWeight β J))
    (q : Measure (PhysicalInterfaceRoot n Θ₁ Θ₂)) [IsProbabilityMeasure q] :
    jointLimitTV (isingOneSheetCylinderJointWindowLaw β n Θ₁ Θ₂ (N : ℕ) A)
        (isingDecoratedRootLaw β hβ n Θ₁ Θ₂ M A q) ≤
      (∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂,
          |isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N J /
            (∑' J' : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N J')
            - q.real {J}|) +
        CA * (∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedUnperturbedWeight β J) /
          (2 * ((N : ℕ) : ℝ) *
            ∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N J) := by
  classical
  have hI := isingErasureInterface_finite n Θ₁ Θ₂ (N : ℕ)
  let _ : Fintype (ErasureInterface n Θ₁ Θ₂ (N : ℕ)) := Fintype.ofFinite _
  have hμ := isingJointCutoff_oneSheetCylinderJointWindowLaw_eq_contourFamilyLaw β n Θ₁ Θ₂
    (N : ℕ) A
  have key := jointLimitTV_mixture_le
    (r := fun I : ErasureInterface n Θ₁ Θ₂ (N : ℕ) => isingErasureInterfaceRoot I)
    (c := fun I : ErasureInterface n Θ₁ Θ₂ (N : ℕ) =>
      isingErasureInterfaceBoltzmann β I * isingErasureFiberMass β n Θ₁ Θ₂ (N : ℕ) I /
        isingErasureTotalMass β n Θ₁ Θ₂ (N : ℕ))
    (fun I => div_nonneg (mul_nonneg (isingErasureInterfaceBoltzmann_pos β I).le
      (isingErasureFiberMass_pos β n Θ₁ Θ₂ (N : ℕ) I).le)
      (isingErasureTotalMass_pos β n Θ₁ Θ₂ (N : ℕ)).le)
    (fun I : ErasureInterface n Θ₁ Θ₂ (N : ℕ) =>
      isingErasureInterfaceWindowLaw β n Θ₁ Θ₂ (N : ℕ) I A (isingErasureInterfaceRootHeight I))
    q (fun J => matchingSectorLocalLimitPlanarPullbackWindowMeasure β hβ n Θ₁ Θ₂ M
      (isingRootedInterfaceReference J M) A)
    (isingOneSheetCylinderJointWindowLaw β n Θ₁ Θ₂ (N : ℕ) A)
    (isingDecoratedRootLaw β hβ n Θ₁ Θ₂ M A q)
    (fun J w => by
      rw [hμ, isingContourFamilyJointWindowLaw_real_atom, tsum_fintype]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      congr)
    (fun J w => isingDecoratedRootLaw_real_atom β hβ n Θ₁ Θ₂ M A q J w)
  refine key.trans ?_
  have h1 : ∀ J : PhysicalInterfaceRoot n Θ₁ Θ₂,
      (∑ i : ErasureInterface n Θ₁ Θ₂ (N : ℕ), if isingErasureInterfaceRoot i = J then
        isingErasureInterfaceBoltzmann β i * isingErasureFiberMass β n Θ₁ Θ₂ (N : ℕ) i /
          isingErasureTotalMass β n Θ₁ Θ₂ (N : ℕ) else 0) =
        isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N J /
          ∑' J' : PhysicalInterfaceRoot n Θ₁ Θ₂, isingRootedOneSheetCutoffWeight β n Θ₁ Θ₂ N J' := by
    intro J
    have h := isingMixtureRootWeight_eq β n Θ₁ Θ₂ N J
    rw [tsum_fintype] at h
    exact h
  refine add_le_add (le_of_eq ?_) ?_
  · apply tsum_congr
    intro J
    rw [← h1 J]
    congr 2
    refine Finset.sum_congr rfl (fun I _ => ?_)
    congr
  · have h2 := isingMixtureErrorSum_le β hβ n Θ₁ Θ₂ N M A CA hCA hsum
    rw [tsum_fintype] at h2
    exact h2

/- Statement — `isingOneSheetJointWindow_tv_le_aux` (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).
Unconditional (the translate-sum bound `hCA` and the summability `hsum` of the unperturbed rooted
weights are the dependencies, supplied by `isingJointWindow_translateSum_le` and the 
`physicalInterfaceRoot_unperturbed_summable`): the `ℓ¹` distance of the annealed `K = 1` joint law
from `q ⊗ 𝒦_Γ(·)|_A` is at most the `ℓ¹` distance of the normalized rooted one-sheet cutoff masses
from `q`, plus `C_A Z₀ / (2 N W_M)`. The mixture identity is
`isingContourFamilyJointWindowLaw_real_atom`; the abstract bound is `jointLimitTV_mixture_le`. -/

end TiltedIsing.Impl.Ising

end
