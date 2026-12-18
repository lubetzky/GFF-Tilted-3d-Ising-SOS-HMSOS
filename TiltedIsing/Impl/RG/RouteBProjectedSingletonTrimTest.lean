-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSingletonBilinearStep
public import TiltedIsing.Impl.RG.RouteBProjectedExteriorBilinearTest
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import TiltedIsing.Impl.RG.RouteBProjectedSmearedSingletonSymbol
import TiltedIsing.Impl.RG.RouteBProjectedTestedBilinearSymbol
import all TiltedIsing.Impl.RG.CommonSignedTreeKernelSource

/-! # The degree-two singleton test through the trim -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 Lozenge
open scoped ENNReal

/-- The outgoing smeared degree-two test survives the physical preparation.
A nonzero profile mean recovers the diagonal origin coefficient required
by the subtraction. -/
theorem packet8RouteBProjected_singletonPrepared_two_of_outgoingTest
    (A : AdaptedInfraredCutoffData) :
    let B := movingNativeChart A
    let D := physicalNativeShellChart B
    ∃ κ₀ > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ (X : Item5PrescribedExpansion (physicalKernelChart B false)) (j : ℕ)
        (c : Fin 3) (r : ℝ) (a₀ : Pt → ℂ), RouteBBandProfile r a₀ →
      (∑' z, a₀ z) ≠ 0 → r ≤ momentumTorusDistance (A.shell.p 0) (A.shell.p 1) / 8 →
      let Y := X.withoutLocalMass
      let W (U : Item5PrescribedExpansion (physicalKernelChart B false)) :=
        orderedField (U.toPrimitive.paired j) (U.toPrimitive.sourcePrepared j)
      let P (U : Item5PrescribedExpansion (physicalKernelChart B false)) :=
        U.toPrimitive.sourcePrepared (j + 1)
      let S := jetAdaptedLowRegion D (j + 1)
      (∀ U ∈ ({X,Y} : Set _),
        PhysicalT2SourceCovariant A.shell.p (W U) ∧ PhysicalT2SourceCovariant A.shell.p (P U) ∧
        SourceRGRawExteriorField (W U [(0,c)]) ∧
        (∀ z : Pt, SourceRGRawExteriorField (P U [(z,c)])) ∧
        sourceBilinearMass κ (infraredScale D.shell j) (bilinear (0,c) (W U [(0,c)])) < ⊤ ∧
        (∀ a : Fin 2 → JetLeg, Summable (fun x => ‖W U [(0,c)] 2 a x‖)) ∧
        (∀ a : Fin 2 → JetLeg, Summable (fun x => ‖P U [(0,c)] 2 a x‖)) ∧
        (∀ a : Fin 2 → JetLeg, Summable (fun x => ‖routeBSmear₁ a₀ c (P U) 2 a x‖))) →
      RouteBTestedEq Real.pi S 2 (routeBSmear₁ a₀ c (W X)) (routeBSmear₁ a₀ c (W Y)) →
      RouteBTestedEq Real.pi S 2 (routeBSmear₁ a₀ c (P X)) (routeBSmear₁ a₀ c (P Y)) := by
  intro B D
  obtain ⟨cap,hCap,hStep⟩ := packet8RouteBProjected_weightedSingletonSymbol_succ_of_weightedInput A
  refine ⟨cap,hCap,?_⟩
  intro κ hκ hκcap X j c r a₀ hProfile hMean hGap Y W P S hData hTest
  have hx : X ∈ ({X,Y} : Set _) := Set.mem_insert _ _
  have hy : Y ∈ ({X,Y} : Set _) := Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
  have hOrigin : anchor (0,c) = 0 := by
    ext <;> simp [anchor, firstTreePlanarOccurrence, blackVertex, selectedPatchFourierCoord]
  let Q (q : Fin 2 → ℂ) (l : Fin 2) := ((q l).re,(q l).im)
  have hBound (q : Fin 2 → ℂ) (hq : ∀ l, q l ∈ S) (l : Fin 2) :
      ‖q l‖ ≤ jetEnlargedSamplingRadius D (j + 1) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      jetAdaptedLowRegion_subset_enlargedBall D (j + 1) (hq l)
  have hπ (q : Fin 2 → ℂ) (hq : ∀ l, q l ∈ S) (l : Fin 2) : ‖q l‖ ≤ Real.pi := by
    have h := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D (j + 1)
    linarith only [hBound q hq l, h.1, h.2]
  have h0 : (0 : ℂ) ∈ S := by
    have hs : 0 ≤ infraredScale D.shell (j + 1) :=
      div_nonneg D.shell.dStar.property.le (by positivity)
    change momentumNorm (D.A (0 : ℝ × ℝ)) ≤ 2 * infraredScale D.shell (j + 1)
    rw [map_zero]
    simpa [momentumNorm] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs
  have hW (U) (hU : U ∈ ({X,Y} : Set _)) (i t : Fin 2) (q : Fin 2 → ℝ × ℝ) :=
    packet8RouteB_smearedSingletonSymbol_of_originMass (hData U hU).1 a₀ hProfile.1 c i t q
      (fun m => (hData U hU).2.2.2.2.2.1 (fun l => (![jetBlackLabel i,jetWhiteLabel t] l,m l)))
  have hZ (i : Fin 2) :
      sourceBilinearSymbol ![jetBlackLabel i,jetWhiteLabel i]
        (bilinear (0,c) (W X [(0,c)]) ![jetBlackLabel i,jetWhiteLabel i]) 0 =
      sourceBilinearSymbol ![jetBlackLabel i,jetWhiteLabel i]
        (bilinear (0,c) (W Y [(0,c)]) ![jetBlackLabel i,jetWhiteLabel i]) 0 := by
    have h := hTest.bilinearSymbol_eq c ![jetBlackLabel i,jetWhiteLabel i] 0
      (fun _ => h0) (fun _ => by change ‖(0 : ℂ)‖ ≤ Real.pi; simpa only [norm_zero] using Real.pi_pos.le)
    rw [hW X hx i i 0, hW Y hy i i 0] at h
    have hChar (z : Pt) : renormalizedLatticeCharacter (0 : ℝ × ℝ) z = 1 := by
      simp [renormalizedLatticeCharacter, sourceMomentumDot]
    simp only [Pi.zero_apply, sub_self, add_zero, hChar, mul_one] at h
    exact mul_left_cancel₀ hMean h
  apply RouteBTestedEq.of_exterior_bilinearSymbol_eq
    (SourceRGRawExteriorField.routeBSmear₁ a₀ c (hData X hx).2.2.2.1)
    (SourceRGRawExteriorField.routeBSmear₁ a₀ c (hData Y hy).2.2.2.1)
    (hData X hx).2.2.2.2.2.2.2 (hData Y hy).2.2.2.2.2.2.2
  intro i t q hq
  dsimp only
  have hP (U) (hU : U ∈ ({X,Y} : Set _)) :=
    packet8RouteB_smearedSingletonSymbol_of_originMass (hData U hU).2.1 a₀ hProfile.1 c i t (Q q)
      (fun m => (hData U hU).2.2.2.2.2.2.1 (fun l => (![jetBlackLabel i,jetWhiteLabel t] l,m l)))
  have hInput := hTest.bilinearSymbol_eq c ![jetBlackLabel i,jetWhiteLabel t] (Q q)
    (fun l => by simpa only [Q, Complex.eta] using hq l)
    (fun l => by simpa only [Q, Complex.eta] using hπ q hq l)
  rw [hW X hx i t (Q q), hW Y hy i t (Q q)] at hInput
  have hLow (l : Fin 2) : momentumNorm (B.A (Q q l)) ≤ 2 * infraredScale B.shell (j + 1) := hq l
  have hBall (l : Fin 2) : momentumNorm (Q q l) ≤ jetEnlargedSamplingRadius D (j + 1) := by
    simpa [Q, momentumNorm, Complex.norm_def, Complex.normSq_apply, pow_two] using hBound q hq l
  have h := hStep κ hκ hκcap X j (0,c) i t (Q q) r a₀ hProfile hGap hLow hBall
    (fun U hU => ⟨(hData U hU).2.2.1.1, (hData U hU).2.2.2.2.1⟩)
    hInput (fun he => by subst t; exact hZ i)
  rw [← hP X hx, ← hP Y hy] at h
  have hBilinear (Z : Raw) (a : Fin 2 → Fin 4) :
      bilinear (0,c) Z a = fun m x => Z 2 (fun l => (a l,m l)) x := by
    funext m x
    change Z 2 (fun l => (a l,m l)) (fun l => x l + anchor (0,c)) = _
    rw [hOrigin]
    simp only [add_zero]
  rw [← hBilinear, ← hBilinear]
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
