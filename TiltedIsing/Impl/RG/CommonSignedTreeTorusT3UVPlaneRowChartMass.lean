-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRootsDiffMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarOrderedWord
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChart
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import Mathlib.Tactic

/-! # The chart mass of the difference of two image rows

For two families of children `Ua`, `Ub` the difference of the readback rows
`uvFieldPlanarTaggedImageRow` at a first-leg-pinned receiving coordinate is bounded in `ℝ≥0∞`
by the sum over the images and the roots of the norms of the difference of the tagged roots, with no
summability hypothesis (`uvPlane_enorm_tsum_sub_tsum_le`). Summing over all anchored coordinates
with the chart weight, the images, the labels and the quotient positions inject into the pinned
words of the datum bounds (`uvPlane_tsum_pinnedImages_le`), and the chart weight is the
coefficient `uvPlaneChartCoef` times the pinned weight (`uvPlane_chartWeight_le`):
`uvPlaneRows_chartMass_le` bounds the chart mass of the difference by
`∑' n, uvPlaneChartCoef ρ s n * uvPlaneRootsDiffMassFam … (pin = 0) 0 k`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- The difference of two sums, with no summability hypothesis. -/
theorem uvPlane_enorm_tsum_sub_tsum_le {ι : Type*} (f g : ι → ℂ) :
    ‖(∑' i, f i) - ∑' i, g i‖ₑ ≤ ∑' i, ‖f i - g i‖ₑ := by
  by_cases h : ∑' i, ‖f i - g i‖ₑ = ⊤
  · rw [h]
    exact le_top
  have hs : Summable (fun i => f i - g i) :=
    Summable.of_norm (tsum_enorm_ne_top_iff_summable_norm.mp h)
  by_cases hg : Summable g
  · have hf : Summable f := by simpa using hs.add hg
    rw [← hf.tsum_sub hg]
    exact enorm_tsum_le_tsum_enorm
  · have hf : ¬ Summable f := fun hf => hg (by simpa using hf.sub hs)
    rw [tsum_eq_zero_of_not_summable hf, tsum_eq_zero_of_not_summable hg]
    simp

/-- The flavour phases of the readback rows have unit modulus. -/
theorem uvPlane_flavorPhase_norm_eq_one {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (a : Fin 4) (γ : Γ[T]) :
    ‖finiteVolumeBBFGridRowPhase Γ[T] (G.flavorTwist D) a γ‖ = 1 :=
  finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ[T] D.shell.p _
    (fun x => by simp [torusFirstStepOrientationCharacter_norm]) a γ

/-- The pinned lift of an image: the first leg at the origin, the others at the lifts of the
quotient positions `q` shifted by the period vectors `u₁`. -/
@[expose] noncomputable def uvPlanePinnedImage {Γ : AddSubgroup Pt} {n : ℕ}
    (q : Fin (n+1) → Pt ⧸ Γ) (u₁ : Fin (n+1) → Γ) : Fin (n+2) → Pt :=
  Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ _ (q, u₁))

theorem uvPlanePinnedImage_injective {Γ : AddSubgroup Pt} {n : ℕ} :
    Function.Injective (fun w : (Fin (n+1) → Pt ⧸ Γ) × (Fin (n+1) → Γ) =>
      (uvPlanePinnedImage w.1 w.2 : Fin (n+2) → Pt)) := by
  intro w w' h
  have h1 : (finiteVolumeRelativeImageEquiv Γ _ (w.1, w.2) : Fin (n+1) → Pt) =
      finiteVolumeRelativeImageEquiv Γ _ (w'.1, w'.2) := by
    funext i
    exact congrFun h i.succ
  exact (finiteVolumeRelativeImageEquiv Γ _).injective h1

/-- The quotient class of the pinned lift. -/
theorem uvPlanePinnedImage_quotient {Γ : AddSubgroup Pt} {n : ℕ}
    (q : Fin (n+1) → Pt ⧸ Γ) (u₁ : Fin (n+1) → Γ) :
    (fun i => ((uvPlanePinnedImage q u₁ i : Pt) : Pt ⧸ Γ)) = Fin.cons 0 q := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [uvPlanePinnedImage]
  · have h := infraredTorusImageEquiv_quotient Γ (q k) (u₁ k)
    simpa [uvPlanePinnedImage, finiteVolumeRelativeImageEquiv] using h

/-- Injective reindexing of the images, labels and quotient positions into the pinned words. -/
theorem uvPlane_tsum_pinnedImages_le {Γ : AddSubgroup Pt} (n : ℕ)
    (F : (Fin (n+2) → JetLeg) → (Fin (n+2) → Pt) → ℝ≥0∞) :
    ∑' w : (Fin (n+2) → JetLeg) × (Fin (n+1) → Pt ⧸ Γ),
        ∑' u₁ : Fin (n+1) → Γ, F w.1 (uvPlanePinnedImage w.2 u₁) ≤
      ∑' y : {y : Fin (n+2) → JetLeg × Pt // (y 0).2 = 0},
        F (Prod.fst ∘ y.val) (Prod.snd ∘ y.val) := by
  rw [← ENNReal.tsum_prod' (α := (Fin (n+2) → JetLeg) × (Fin (n+1) → Pt ⧸ Γ))
    (β := Fin (n+1) → Γ) (f := fun z => F z.1.1 (uvPlanePinnedImage z.1.2 z.2))]
  let φ : ((Fin (n+2) → JetLeg) × (Fin (n+1) → Pt ⧸ Γ)) × (Fin (n+1) → Γ) →
      {y : Fin (n+2) → JetLeg × Pt // (y 0).2 = 0} := fun w =>
    ⟨fun i => (w.1.1 i, uvPlanePinnedImage w.1.2 w.2 i), by simp [uvPlanePinnedImage]⟩
  have hφ : Function.Injective φ := by
    intro w w' h
    have h1 : (fun i => (w.1.1 i, uvPlanePinnedImage w.1.2 w.2 i)) =
        fun i => (w'.1.1 i, uvPlanePinnedImage w'.1.2 w'.2 i) := congrArg Subtype.val h
    have ha : w.1.1 = w'.1.1 := funext fun i => congrArg Prod.fst (congrFun h1 i)
    have hp : (uvPlanePinnedImage w.1.2 w.2 : Fin (n+2) → Pt) =
        uvPlanePinnedImage w'.1.2 w'.2 := funext fun i => congrArg Prod.snd (congrFun h1 i)
    have hq := uvPlanePinnedImage_injective (Γ := Γ) (n := n)
      (a₁ := (w.1.2, w.2)) (a₂ := (w'.1.2, w'.2)) hp
    obtain ⟨hq1, hq2⟩ := Prod.mk.inj hq
    exact Prod.ext (Prod.ext ha hq1) hq2
  exact ENNReal.tsum_comp_le_tsum_of_injective hφ
    (fun y : {y : Fin (n+2) → JetLeg × Pt // (y 0).2 = 0} =>
      F (Prod.fst ∘ y.val) (Prod.snd ∘ y.val))

end TiltedIsing.Impl.RG.Packet3
