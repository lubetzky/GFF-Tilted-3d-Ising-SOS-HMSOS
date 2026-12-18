-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRootedPositiveFibre
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedNativePositiveRead
public import TiltedIsing.Impl.RG.RouteBReferenceMixedContractionDiagonal
import Mathlib.Tactic

/-! # The positive mixed probe on the selected shell-zero words -/

public section

open Filter MeasureTheory PowerSeries
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow.TwoRun

/-- Orient the two incoming weights relative to the tested chirality. -/
theorem routeB_mixedProbe_calibration (D : AdaptedInfraredCutoffData) (g : ℝ)
    (j : ℕ) (c : Fin 2 → ℂ) (t : Fin 2) (read : ℤˣ → ℂ) :
    let ω := referenceLatticeOrientedFlavor D t
    let w := packet7C3Chirality ω
    let d := nativeDivisor D g (j+1)
    let u (χ : Bool) : ℤˣ := if χ then 1 else -1
    let edgeFactor (χ : Bool) := -c (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) /
      packet9InitialDensity D g (u χ)
    let opposite := c (referenceLatticeOrientedFlavor D (referenceLatticeFlavorSwap ω)) * d /
      packet7C3ComplexOutgoingDensity D g 0 (-w)
    (-(d * edgeFactor false)) * read (u false) + (-(d * edgeFactor true)) * read (u true) =
      (c t * d / packet7C3ComplexOutgoingDensity D g 0 w) * read w +
        opposite * read (-w) := by
  intro ω w d u edgeFactor opposite
  have hω := referenceLatticeOrientedFlavor_involutive D t
  have hcases : ω = 0 ∨ ω = 1 := by
    rcases Fin.eq_zero_or_eq_succ ω with h | ⟨k,h⟩
    · exact Or.inl h
    · exact Or.inr (h.trans (congrArg Fin.succ (Fin.eq_zero k)))
  rcases hcases with h | h
  · have hor₀ : referenceLatticeOrientedFlavor D ω = t := hω
    have hor : referenceLatticeOrientedFlavor D 0 = t := by simpa only [h] using hor₀
    have hw : w = 1 := by simp [w, packet7C3Chirality, h]
    simp only [edgeFactor, opposite, u, Bool.false_eq_true, ite_false, ite_true,
      h, referenceLatticeFlavorSwap_zero, hw, hor, packet9InitialDensity,
      packet7C3ComplexOutgoingDensity_real]
    ring
  · have hor₀ : referenceLatticeOrientedFlavor D ω = t := hω
    have hor : referenceLatticeOrientedFlavor D 1 = t := by simpa only [h] using hor₀
    have hw : w = -1 := by simp [w, packet7C3Chirality, h]
    simp only [edgeFactor, opposite, u, Bool.false_eq_true, ite_false, ite_true,
      h, referenceLatticeFlavorSwap_one, hw, neg_neg, hor, packet9InitialDensity,
      packet7C3ComplexOutgoingDensity_real]
    ring

private theorem mixedPositiveRead_of_weightedFibres
    {I : Fin 2 → Type*} (L : Bool → NativePositionWordLabels I)
    (V : ∀ χ, NativePositionWords (L χ))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (a : ℂ)
    (edgeFactor : Bool → ℂ) (order : ℕ → ℂ) (read : Bool → ℝ → ℂ)
    (hDegree : ∀ χ l, (L false).degree 0 l = (L χ).degree 0 l)
    (hColors : ∀ χ l, HEq ((L false).colors 0 l) ((L χ).colors 0 l))
    (hDirs : ∀ χ l, HEq ((L false).directions 0 l) ((L χ).directions 0 l))
    (hWords : ∀ χ l, HEq (V false 0 l) (V χ 0 l)) :
    let d := nativeDivisor D g 1
    (∀ χ, (∑' n, ∑' p, routeBRootedPositiveTest (L χ) (V χ)
      D g w 0 (n+1) a (fun z => ‖z‖ₑ) p) < ⊤) →
    (∀ χ, Tendsto (read χ) atTop
      (𝓝 (∑' n, ∑' p, routeBRootedPositiveTest (L χ) (V χ) D g w 0 (n+1) a id p))) →
    (∀ n, Summable (fun p =>
      routeBRootedPositiveTest (routeBMixedRootLabels L) (routeBMixedRootWords V)
        D g w 0 (n+1) a (fun z => ‖edgeFactor p.1.1 * z‖) p) →
      HasSum (fun p => (-(d * edgeFactor p.1.1)) *
        routeBRootedPositiveTest (routeBMixedRootLabels L) (routeBMixedRootWords V)
          D g w 0 (n+1) a id p) (order (n+1))) →
    Tendsto (fun T => (-(d * edgeFactor false)) * read false T +
      (-(d * edgeFactor true)) * read true T) atTop (𝓝 (∑' n, order (n+1))) := by
  intro d hMass hRead hFibre
  refine routeB_mixedPositiveProbe_tendsto_of_signedFibres L V D g w 0 a
    (fun χ => -(d * edgeFactor χ)) order read hDegree hColors hDirs hWords hMass hRead ?_
  intro n
  exact hFibre n (routeBRootedPositiveTest_summable_weightedNorm L V D g w 0 (n+1)
    a edgeFactor hDegree hColors hDirs hWords (fun χ => ENNReal.lt_top_of_tsum_ne_top (hMass χ).ne n))

private theorem selectedPositiveColumn_ordinary_eq
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (v v' : ℤˣ)
    (l : NativeCenteredZeroIndex) :
    let L := routeBSelectedPositiveColumnLabels (packet7C3SelectedChart P i)
    let V := routeBSelectedPositiveColumnWords P i g
    (L v).degree 0 l = (L v').degree 0 l ∧
    HEq ((L v).colors 0 l) ((L v').colors 0 l) ∧
    HEq ((L v).directions 0 l) ((L v').directions 0 l) ∧
    HEq (V v 0 l) (V v' 0 l) := by
  intro L V
  refine ⟨rfl, HEq.rfl, HEq.rfl, ?_⟩
  exact heq_of_eq ((routeBSelectedPositiveColumnWord_zero P i g v l).trans
    (routeBSelectedPositiveColumnWord_zero P i g v' l).symm)

private theorem selectedPositiveRead_mixed_at_of_columnLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
    (edgeFactor : Bool → ℂ) (order : ℕ → ℂ) :
    let D := packet7C3SelectedChart P i
    let a := routeBSelectedPositiveAmplitude D
    let u (χ : Bool) : ℤˣ := if χ then 1 else -1
    let L (χ : Bool) := routeBSelectedPositiveColumnLabels D (u χ)
    let V (χ : Bool) := routeBSelectedPositiveColumnWords P i g (u χ)
    let d := nativeDivisor D g 1
    (∀ χ, (∑' n, ∑' p, routeBRootedPositiveTest (L χ) (V χ)
      D g w 0 (n+1) a (fun z => ‖z‖ₑ) p) < ⊤) →
    (∀ χ, Tendsto (routeBSelectedNativePositiveRead D g w (u χ)) atTop
      (𝓝 (∑' n, ∑' p, routeBRootedPositiveTest (L χ) (V χ) D g w 0 (n+1) a id p))) →
    (∀ n, Summable (fun p =>
      routeBRootedPositiveTest (routeBMixedRootLabels L) (routeBMixedRootWords V)
        D g w 0 (n+1) a (fun z => ‖edgeFactor p.1.1 * z‖) p) →
      HasSum (fun p => (-(d * edgeFactor p.1.1)) *
        routeBRootedPositiveTest (routeBMixedRootLabels L) (routeBMixedRootWords V)
          D g w 0 (n+1) a id p) (order (n+1))) →
    Tendsto (fun T =>
      (-(d * edgeFactor false)) * routeBSelectedNativePositiveRead D g w (u false) T +
      (-(d * edgeFactor true)) * routeBSelectedNativePositiveRead D g w (u true) T)
      atTop (𝓝 (∑' n, order (n+1))) := by
  intro D a u L V d hMass hRead hFibre
  have hOrd (χ : Bool) (l : NativeCenteredZeroIndex) :=
    selectedPositiveColumn_ordinary_eq P i g (u false) (u χ) l
  apply mixedPositiveRead_of_weightedFibres
    (I := nativeColumnSectorIndex NativeCenteredZeroIndex (MarkedUVPositionIndex 1))
    L V D g w a edgeFactor order (fun χ => routeBSelectedNativePositiveRead D g w (u χ))
  · exact fun χ l => (hOrd χ l).1
  · exact fun χ l => (hOrd χ l).2.1
  · exact fun χ l => (hOrd χ l).2.2.1
  · exact fun χ l => (hOrd χ l).2.2.2
  · exact hMass
  · exact hRead
  · exact hFibre

/-- The native positive-order limit on the restored shell-zero diagonal
follows from the signed fibres on its selected ordinary and marked words. -/
theorem routeBRestoredInitialOrdinaryQuartic_positive_zero_tendsto_of_signedFibres
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
      ∀ (bWide : ℝ) (c : Fin 3 → Fin 2 → ℂ) (F : RouteBReferenceOrders) (hfin)
        (e : Fin 3) (t : Fin 2),
      let A := movingNativeChart (P.O i.1 i.2)
      let D := packet7C3SelectedChart P i
      let X := (routeBRestoreInitialOrdinaryQuartic A g
        (routeBOrientedTaylorRun A bWide g c F hfin)).toPrimitive
      let amp := routeBSelectedPositiveAmplitude D
      let u (χ : Bool) : ℤˣ := if χ then 1 else -1
      let ω := referenceLatticeOrientedFlavor D t
      let w := packet7C3Chirality ω
      let d := nativeDivisor D g 1
      let edgeFactor (χ : Bool) := -c e (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) /
        packet9InitialDensity D g (u χ)
      let opposite := c e (referenceLatticeOrientedFlavor D (referenceLatticeFlavorSwap ω)) * d /
        packet7C3ComplexOutgoingDensity D g 0 (-w)
      let L (χ : Bool) := routeBSelectedPositiveColumnLabels D (u χ)
      let V (χ : Bool) := routeBSelectedPositiveColumnWords P i g (u χ)
      let positive := routeBSelectedNativePositiveRead D (g : ℂ) w
      ‖nativeStepRatio D g 0‖ ≤ 1/201 →
      (∀ n, Summable (fun p =>
        routeBRootedPositiveTest (routeBMixedRootLabels L) (routeBMixedRootWords V)
          D g w 0 (n+1) amp (fun z => ‖edgeFactor p.1.1 * z‖) p) →
        HasSum (fun p => (-(d * edgeFactor p.1.1)) *
        routeBRootedPositiveTest (routeBMixedRootLabels L) (routeBMixedRootWords V)
          D g w 0 (n+1) amp id p) (X.diagonalOrdinaryOrder 0 (0,e) t (n+1))) →
      Tendsto (fun T => (c e t * d / packet7C3ComplexOutgoingDensity D g 0 w) * positive w T +
        opposite * positive (-w) T) atTop
        (𝓝 (∑' n, X.diagonalOrdinaryOrder 0 (0,e) t (n+1))) := by
  obtain ⟨δ, hδ, hNative⟩ := routeB_selectedNativePositiveRead_zero_tendsto P
  refine ⟨δ, hδ, ?_⟩
  intro i g hg bWide c F hfin e t A D X amp u ω w d edgeFactor opposite L V positive hz hFibre
  have hg' : ‖(g : ℂ)‖ < δ := by simpa only [Complex.norm_real] using hg
  have hColumns (χ : Bool) := hNative i (g : ℂ) hg' (u χ) w hz
  have H := selectedPositiveRead_mixed_at_of_columnLimits P i (g : ℂ) w
    edgeFactor (X.diagonalOrdinaryOrder 0 (0,e) t)
    (fun χ => (hColumns χ).1) (fun χ => (hColumns χ).2) hFibre
  exact H.congr fun T => routeB_mixedProbe_calibration D g 0 (c e) t (fun v => positive v T)

end TiltedIsing.Impl.Reference.Packet7R1
