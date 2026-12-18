-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagChecklist
public import TiltedIsing.Impl.RG.DensityWardSampledColumnRate
import TiltedIsing.Impl.RG.DensityWardSampledSeeds
import TiltedIsing.Impl.RG.DensityReferenceVolume

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Finset Metric
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow.TwoRun
open scoped Topology

/-- The finite scalar of the calibrated initial or local-birth Ward
column at one transfer, in inverse-area units. -/
@[expose] noncomputable def wardSampledReceivingColumn
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (w : ℤˣ)
    (birth : Option ℕ) (j : ℕ) (n : ℤ × ℤ) : ℂ :=
  let E := Alg (irDim (packet7InitialRadius D) L)
  let a (m k : ℤ × ℤ) := if k = m then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
  let A (m : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w w (a m) (a (-m))
  let Y (m : ℤ × ℤ) (t : ℕ) := (A m t).2.1
  let pair (t : ℕ) : ((ℤ × ℤ) → E × E) →ₗ[ℂ] ((ℤ × ℤ) → E × E) :=
    LinearMap.pi fun m => (nativeReceivingPairStep D g L t (Y m t)).comp (LinearMap.proj m)
  let probe (t : ℕ) := ((nativeOutgoingProbe D g w L t).comp
    (LinearMap.fst ℂ E E)).comp (LinearMap.proj (0 : ℤ × ℤ))
  let unit (t : ℕ) (m : ℤ × ℤ) := (nativeSourceUnitAtTransfer D g w L t m, (0 : E))
  let R := trimSourceTransfer pair probe unit
  let start : (ℤ × ℤ) → E × E := match birth with
    | none => fun m => ((A m 0).1, (A m 0).2.2) - nativeFiniteDensity D g w L 0 • unit 0 m
    | some t => unit t
  ((L : ℂ)^2)⁻¹ * scalarPart (nativeReceivingMixed D g L j (Y n j)
    (sourceRemainderEvolution R (birth.getD 0) j start n))

/-- The actual opposite-transfer shell decomposes into the normalized
receiving columns, with the native density at each local birth. -/
theorem wardSampledShell_eq_calibratedColumnScalars
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (w : ℤˣ)
    (j : ℕ) (p : ℝ × ℝ) :
    let a (m k : ℤ × ℤ) := if k = m then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
    let A (m : ℤ × ℤ) := packet7C3WardAbsorbedMarks D g L w w (a m) (a (-m))
    let n := -packet8RoundedTransfer L p
    (A 0 0).1 = nativeCalibratedInsertion D g w L 0 →
    ((L : ℂ)^2)⁻¹ * packet7C3WardTestedShellScalar D g L w w (a n) (a (-n)) j =
      wardSampledReceivingColumn D g L w none j n +
        ∑ t ∈ range (j+1), nativeFiniteDensity D g w L t *
          wardSampledReceivingColumn D g L w (some t) j n := by
  intro a A n hSeed
  have h := wardSampledShell_eq_areaNormalizedCalibratedColumns D g L w w j p hSeed
  refine h.trans (congrArg₂ (fun x y : ℂ => x+y) rfl ?_)
  apply Finset.sum_congr rfl
  intro t ht
  have htj := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  apply congrArg (fun z => nativeFiniteDensity D g w L t * z)
  rcases eq_or_lt_of_le htj with rfl | hlt
  · simp only [n, ite_true, ite_eq_left rfl, wardSampledReceivingColumn, Option.getD,
      sourceRemainderEvolution_self, LinearMap.id_apply, LinearMap.smul_apply,
      smul_eq_mul, LinearMap.comp_apply, LinearMap.proj_apply]
  · simp only [n, ite_eq_right hlt.ne, wardSampledReceivingColumn, Option.getD,
      sourceRemainderEvolution_after_first _ _ _ hlt, LinearMap.smul_apply,
      smul_eq_mul, LinearMap.comp_apply, LinearMap.proj_apply]

/-- H₄ follows from the signed plane limits of the individual actual
columns. The quarter-rate prices and shell decomposition come from
the same selected C.3 traces. -/
theorem selectedWardShortLagMovingColumns_of_sampledColumnLimits
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {s : {v : ℝ // 0 < v}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val)
    {r : ℝ} {rho : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → ℂ}
    (hDisc : Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P) r rho) :
    ∃ d > 0, ∀ {r' R : ℝ}, r' ≤ d →
    let I := W.weights × DressedSourceParameter s.val b
    let D := packet7C3SelectedChart P
    ∀ V : I → ℤˣ → ℂ → Option ℕ → ℕ → (ℝ × ℝ) → ℂ,
    (∀ i w g, g ∈ ball (0 : ℂ) r' → ∀ t, Tendsto (fun L => nativeFiniteDensity (D i) g w L t)
      atTop (𝓝 (packet7C3ComplexDensity (D i) g t w))) →
    (∀ i w g, g ∈ ball (0 : ℂ) r' → ‖rho i w g‖ < 1 →
      ∀ (birth : Option ℕ) j, birth.getD 0 ≤ j → ∀ p ∈ ball 0 R,
        Tendsto (fun L => wardSampledReceivingColumn (D i) g L w birth j (-packet8RoundedTransfer L p))
          atTop (𝓝 (V i w g birth j p))) →
    Packet8ShortLagMovingColumns D rho r' R (fun i w g j p =>
      V i w g none j p + ∑ t ∈ range (j+1), packet7C3ComplexDensity (D i) g t w * V i w g (some t) j p) := by
  obtain ⟨d, hd, hPrice⟩ := selectedWardSampledColumn_quarterRate support hsupport hPrinted P hs hDisc
  obtain ⟨e, he, hSeed⟩ := selectedWardSampledSeeds_eq_nativeUVLimits P
  refine ⟨min d e, lt_min hd he, ?_⟩
  intro r' R hr I D V hDensity hLimits i w g hg hRho
  have hgD := ball_subset_ball (hr.trans (min_le_left d e)) hg
  have hgE := ball_subset_ball (hr.trans (min_le_right d e)) hg
  obtain ⟨C, hC, hPrice⟩ := hPrice i w g hgD hRho.le
  let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters (D i)).Z : ℂ)⁻¹ else 0
  let sample (L : ℝ) (p : ℝ × ℝ) := -packet8RoundedTransfer L p
  let shell (L : ℝ) j p := ((L : ℂ)^2)⁻¹ *
    packet7C3WardTestedShellScalar (D i) g L w w (a (sample L p)) (a (-sample L p)) j
  let col (birth : Option ℕ) (L : ℝ) j p := wardSampledReceivingColumn (D i) g L w birth j (sample L p)
  have hSigned j p : ∀ᶠ L : ℝ in atTop, shell L j p =
      col none L j p + ∑ t ∈ range (j+1), nativeFiniteDensity (D i) g w L t * col (some t) L j p := by
    filter_upwards [hSeed i g hgE w w] with L hSeedL
    exact wardSampledShell_eq_calibratedColumnScalars (D i) g L w j p hSeedL.1
  have hInitial j p (hp : p ∈ ball 0 R) := hLimits i w g hg hRho none j (Nat.zero_le j) p hp
  have hCol j t (ht : t ≤ j) p (hp : p ∈ ball 0 R) := hLimits i w g hg hRho (some t) j ht p hp
  refine ⟨C, hC, shell, col none, fun L j t => col (some t) L j,
    V i w g none, fun j t => V i w g (some t) j,
    ?_, hInitial, hCol, fun j p _ => hSigned j p, ?_, ?_⟩
  · intro j p hp
    have hSum := tendsto_finsetSum (range (j+1)) fun t ht =>
      (hDensity i w g hg t).mul (hCol j t (Nat.le_of_lt_succ (mem_range.mp ht)) p hp)
    exact ((hInitial j p hp).add hSum).congr' ((hSigned j p).mono fun _ h => h.symm)
  · intro j p _
    refine (hPrice none j (Nat.zero_le j) (fun L => sample L p)).mono fun L hL => ?_
    change ‖col none L j p‖ ≤ C * decay (1/4)^(j-0) at hL
    simpa only [Nat.sub_zero] using hL
  · intro j t ht p _
    exact hPrice (some t) j ht (fun L => sample L p)

/-- The moving marked-mass cap already supplies the density limit at
every birth depth on the same disc as the moving-column comparison. -/
theorem selectedWardShortLagMovingColumns_of_movingMarkedMass
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {s : {v : ℝ // 0 < v}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val)
    {r : ℝ} {rho : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → ℂ}
    (hDisc : Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P) r rho) :
    ∃ d > 0, ∀ {r' R : ℝ}, r' ≤ d →
    let I := W.weights × DressedSourceParameter s.val b
    let D := packet7C3SelectedChart P
    ∀ V : I → ℤˣ → ℂ → Option ℕ → ℕ → (ℝ × ℝ) → ℂ,
    (∀ i w g, g ∈ ball (0 : ℂ) r' → ‖rho i w g‖ < 1 →
      ∀ (birth : Option ℕ) j, birth.getD 0 ≤ j → ∀ p ∈ ball 0 R,
        Tendsto (fun L => wardSampledReceivingColumn (D i) g L w birth j (-packet8RoundedTransfer L p))
          atTop (𝓝 (V i w g birth j p))) →
    Packet8ShortLagMovingColumns D rho r' R (fun i w g j p =>
      V i w g none j p + ∑ t ∈ range (j+1), packet7C3ComplexDensity (D i) g t w * V i w g (some t) j p) := by
  let density := selectedNativeFiniteDensity_tendsto_allChiralities_of_proposition10 support hsupport hPrinted
  obtain ⟨dDensity, hdDensity, hDensity⟩ := density.choose_spec.2 P (hs.trans (min_le_right ..))
  obtain ⟨dColumns, hdColumns, hColumns⟩ :=
    selectedWardShortLagMovingColumns_of_sampledColumnLimits support hsupport hPrinted P hs hDisc
  refine ⟨min dDensity dColumns, lt_min hdDensity hdColumns, ?_⟩
  intro r' R hr I D V hLimits
  exact hColumns (hr.trans (min_le_right ..)) V
    (fun i w g hg t => hDensity i g (ball_subset_ball (hr.trans (min_le_left ..)) hg) w t) hLimits

end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51

open Filter Finset

/-- The moving-column comparison allows a common scalar factor in the
plane profile and every finite-period read. In particular the Fourier
measure factor belongs to the entire signed shell identity. -/
theorem Packet8ShortLagMovingColumns.const_mul
    {ι : Type*} {D : ι → AdaptedInfraredCutoffData} {rho : ι → ℤˣ → ℂ → ℂ} {r R : ℝ}
    {S : ι → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ}
    (h : Packet8ShortLagMovingColumns D rho r R S) (a : ℂ) :
    Packet8ShortLagMovingColumns D rho r R (fun i w g j p => a * S i w g j p) := by
  intro i w g hg hRho
  obtain ⟨B, hB, SL, IL, CL, I, C, hSL, hIL, hCL, hEq, hIB, hCB⟩ := h i w g hg hRho
  refine ⟨‖a‖*B, mul_nonneg (norm_nonneg _) hB,
    fun L j p => a * SL L j p, fun L j p => a * IL L j p, fun L j t p => a * CL L j t p,
    fun j p => a * I j p, fun j t p => a * C j t p,
    fun j p hp => (hSL j p hp).const_mul a,
    fun j p hp => (hIL j p hp).const_mul a,
    fun j t ht p hp => (hCL j t ht p hp).const_mul a, ?_, ?_, ?_⟩
  · intro j p hp
    filter_upwards [hEq j p hp] with L hL
    rw [hL, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _
  · intro j p hp
    filter_upwards [hIB j p hp] with L hL
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hL (norm_nonneg _)
  · intro j t ht p hp
    filter_upwards [hCB j t ht p hp] with L hL
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hL (norm_nonneg _)

end TiltedIsing.Impl.RG.Weak51
