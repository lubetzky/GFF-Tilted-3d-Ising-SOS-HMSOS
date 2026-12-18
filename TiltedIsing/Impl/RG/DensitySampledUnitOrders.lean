-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredDiagonalOrders
public import TiltedIsing.Impl.RG.DensityUnitPrepared
public import TiltedIsing.Impl.RG.DensityNativeContactOrders

import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeStep
import Mathlib.Analysis.Normed.Group.Tannery

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem diagonalOrdinaryOrder_zero_at_unit_birth
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (j : ℕ) (e : CoefficientRgEdge) (i : Fin 2) :
    (B.withUnitSource j e i i).diagonalOrdinaryOrder j e i 0 = 1 := by
  classical
  let X := B.withUnitSource j e i i
  let γ (u v : Fin 2) : ℂ := if u = i ∧ v = i then 1 else 0
  have hLocal : X.sourcePrepared j [e] = sourceLocal e γ :=
    B.withUnitSource_sourcePrepared_birth hz j e i i
  let l : Fin 2 → JetLeg := fun t =>
    ((![jetBlackLabel i, jetWhiteLabel i] : Fin 2 → Fin 4) t, JetMultiIndex.zero)
  have hCoeff (x : Fin 2 → Pt) :
      X.sourcePrepared j [e] 2 l (fun t => x t + anchor e) = if x = 0 then 1 else 0 := by
    rw [hLocal, item5_sourceLocal_coefficient]
    simp [γ]
  have hSelf (d : JetKernelOneStepCanonicalSelfIndex) (x : Fin 2 → Pt) :
      sourceRGRawColorContraction (X.paired j) 1 d.datum (fun _ => X.sourcePrepared j [e])
        2 l (fun t => x t + anchor e) = 0 := by
    rw [hLocal]
    exact sourceRGRawColorContraction_self_eq_zero_of_quadratic (X.paired j) d (sourceLocal e γ)
      (fun _ hn _ _ => dite_eq_right hn) (by decide) l _
  let u₀ : {u : (Fin 2 → Pt) × OrderedFieldRoot // orderedFieldRootOrdinaryOrder u.2 = 0} :=
    ⟨(0, .inl ()), rfl⟩
  change (∑' u : {u : (Fin 2 → Pt) × OrderedFieldRoot // orderedFieldRootOrdinaryOrder u.2 = 0},
    orderedFieldRoot (X.paired j) (X.sourcePrepared j) [e] u.val.2 2 l
      (fun t => u.val.1 t + anchor e)) = 1
  rw [tsum_eq_single u₀]
  · change X.sourcePrepared j [e] 2 l (fun t => (0 : Fin 2 → Pt) t + anchor e) = 1
    rw [hCoeff, if_pos rfl]
  · rintro ⟨⟨x, k⟩, hk⟩ hne
    rcases k with u | d | ⟨n, d⟩
    · cases u
      have hx : x ≠ 0 := fun h => hne (Subtype.ext (by rw [h]))
      change X.sourcePrepared j [e] 2 l (fun t => x t + anchor e) = 0
      rw [hCoeff, if_neg hx]
    · exact hSelf d x
    · exact (Nat.succ_ne_zero n hk).elim

/-- The carry-subtracted diagonal contact of a sampled unit is the sum
of the positive ordinary orders in outgoing field units. At order zero
only the prescribed unit survives. -/
theorem Item5PrimitivePrefix.unitMatrix_self_hasSum_diagonalPositiveOrders_of_hasSum
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (j : ℕ) (e : CoefficientRgEdge) (i : Fin 2) :
    let X := B.withUnitSource j e i i
    HasSum (X.diagonalOrdinaryOrder j e i) (X.bilinearRead j e i i) →
    HasSum (fun n : ℕ => X.diagonalOrdinaryOrder j e i (n + 1) / (1 + B.outgoing j))
      (B.unitMatrix j j e (i, i) (i, i)) := by
  intro X hSum
  have hPos := (hasSum_nat_add_iff' 1).mpr hSum
  have hZero : X.diagonalOrdinaryOrder j e i 0 = 1 := diagonalOrdinaryOrder_zero_at_unit_birth B hz j e i
  rw [Finset.sum_range_one, hZero] at hPos
  have hCarry : X.sourceCarry j e i i = 1 := by
    simpa only [eq_self_iff_true, and_self, ite_true] using B.withUnitSource_sourceCarry j j e i i i i
  change HasSum _ ((X.bilinearRead j e i i - X.sourceCarry j e i i) / (1 + B.outgoing j))
  rw [hCarry]
  exact hPos.div_const _

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann Weak51.FiniteWindow.TwoRun
open scoped Topology

/-- The native diagonal birth contact converges to the sampled unit
on the oriented restored run under dominated convergence of the
normalized positive ordinary orders. -/
theorem routeBRestoredUnit_contact_tendsto_of_dominated_positiveOrders
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ)
    (e : CoefficientRgEdge) (i : Fin 2) (M : ℕ → ℝ) (hM : Summable M) :
    let D := physicalNativeShellChart A
    let B := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    let X := B.withUnitSource j e i i
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let R := packet7InitialRadius D
    let P := packet7C3Parameters D
    let U := gmt20NativePotential P packet7C3UVProfile R packet7Gaussian g
    let C L := nativeReceivingCovariance D g L j
    let ordinary L := substitute (gmt20NativeShellInput P R L (nativeStepRatio D g j) (U j L))
    let source L := substitute (rescaleEven (nativeDivisor D g j)⁻¹ (nativeSourceUnit D g w L j))
    let F (L : ℝ) (n : ℕ) := nativeOutgoingProbe D g w L (j + 1)
      (phiEmbed (((n + 1).factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal (C L))
        (Fin.cons (splitAlg (source L)) (fun _ : Fin (n + 1) => splitAlg (ordinary L)))))
    nativeDivisor D g j ≠ 0 → nativeDivisor D g (j + 1) ≠ 0 →
    (∀ᶠ L : ℝ in atTop, 0 < L ∧ ((0 : ℤ), (0 : ℤ)) ∈ irModes R L ∧
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight P packet7C3UVProfile
        R packet7Gaussian g L N) ≠ 0) ∧
      (∀ k' < j, nativeReceivingVacuum D g L k' ≠ 0) ∧
      Summable (fun n => ‖scalarPart (stepLogCoefficient (C L) (ordinary L) n)‖)) →
    HasSum (X.diagonalOrdinaryOrder j e i) (X.bilinearRead j e i i) →
    (∀ᶠ L : ℝ in atTop, ∀ n, ‖F L n‖ ≤ M n) →
    (∀ n, Tendsto (fun L => F L n) atTop
      (𝓝 (X.diagonalOrdinaryOrder j e i (n + 1) / (1 + B.outgoing j)))) →
    Tendsto (fun L : ℝ => nativeBirthColumn D g w L j j) atTop
      (𝓝 (B.unitMatrix j j e (i, i) (i, i))) := by
  intro D B X w R P U C ordinary source F hd hd' hGuard hX hDom hF
  have hNative : ∀ᶠ L in atTop, HasSum (F L) (nativeBirthColumn D g w L j j) :=
    hGuard.mono fun _ ⟨hL, hm, hUV, hIR, hVac⟩ =>
      nativeBirthColumn_self_hasSum_positiveOrders_of_vacuumLog D g w j hL hm hd hd' hUV hIR hVac
  have hSample := B.unitMatrix_self_hasSum_diagonalPositiveOrders_of_hasSum rfl j e i hX
  have hLimit := tendsto_tsum_of_dominated_convergence hM hF hDom
  rw [hSample.tsum_eq] at hLimit
  exact hLimit.congr' (hNative.mono fun _ h => h.tsum_eq)

/-- At positive lag the native column and the sampled unit both
use the propagated trimmed input. Dominated convergence applies
to all ordinary orders, including the unary receiving contribution. -/
theorem routeBRestoredUnit_positiveLag_tendsto_of_dominated_orders
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j k : ℕ) (hk : k < j)
    (e : CoefficientRgEdge) (i : Fin 2) (M : ℕ → ℝ) (hM : Summable M) :
    let D := physicalNativeShellChart A
    let B := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    let X := B.withUnitSource k e i i
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let R := packet7InitialRadius D
    let P := packet7C3Parameters D
    let U := gmt20NativePotential P packet7C3UVProfile R packet7Gaussian g
    let C L := nativeReceivingCovariance D g L j
    let ordinary L := substitute (gmt20NativeShellInput P R L (nativeStepRatio D g j) (U j L))
    let source L := substitute (rescaleEven (nativeDivisor D g j)⁻¹ (nativeBirthIterate D g w L j k))
    let F (L : ℝ) (n : ℕ) := nativeOutgoingProbe D g w L (j + 1)
      (phiEmbed ((n.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal (C L))
        (Fin.cons (splitAlg (source L)) (fun _ : Fin n => splitAlg (ordinary L)))))
    (∀ᶠ L : ℝ in atTop, (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight P packet7C3UVProfile
        R packet7Gaussian g L N) ≠ 0) ∧
      (∀ k' < j, nativeReceivingVacuum D g L k' ≠ 0) ∧
      Summable (fun n => ‖scalarPart (stepLogCoefficient (C L) (ordinary L) n)‖)) →
    HasSum (X.diagonalOrdinaryOrder j e i) (X.bilinearRead j e i i) →
    (∀ᶠ L : ℝ in atTop, ∀ n, ‖F L n‖ ≤ M n) →
    (∀ n, Tendsto (fun L => F L n) atTop
      (𝓝 (X.diagonalOrdinaryOrder j e i n / (1 + B.outgoing j)))) →
    Tendsto (fun L : ℝ => nativeBirthColumn D g w L j k) atTop
      (𝓝 (B.unitMatrix j k e (i, i) (i, i))) := by
  intro D B X w R P U C ordinary source F hGuard hX hDom hF
  have hNative : ∀ᶠ L in atTop, HasSum (F L) (nativeBirthColumn D g w L j k) := by
    refine hGuard.mono fun L ⟨hUV, hIR, hVac⟩ => ?_
    have h := nativeBirthColumn_hasSum_rootedOrders_of_vacuumLog D g w L j k hUV hIR hVac
    simpa only [ite_eq_right hk.ne, ite_self, sub_zero] using h
  have hSample : HasSum (fun n => X.diagonalOrdinaryOrder j e i n / (1 + B.outgoing j))
      (B.unitMatrix j k e (i, i) (i, i)) := by
    have hCarry : X.sourceCarry j e i i = 0 := by
      simpa only [hk.ne', false_and, ite_false] using B.withUnitSource_sourceCarry j k e i i i i
    change HasSum _ ((X.bilinearRead j e i i - X.sourceCarry j e i i) / (1 + B.outgoing j))
    rw [hCarry, sub_zero]
    exact hX.div_const (1 + B.outgoing j)
  have hLimit := tendsto_tsum_of_dominated_convergence hM hF hDom
  rw [hSample.tsum_eq] at hLimit
  exact hLimit.congr' (hNative.mono fun _ h => h.tsum_eq)

end TiltedIsing.Impl.RG.Packet3
