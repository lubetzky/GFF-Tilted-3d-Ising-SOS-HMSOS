-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedInsertion
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusTupleRead
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import Mathlib.Tactic

/-! # The signed sum of retained tests at the actual first outgoing probe -/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The outgoing lowest-mode coordinate reads the same insertion after
the incoming shell mask, as both of its legs lie in that mask. -/
theorem nativeOutgoingProbe_lowModeProjection
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j k : ℕ)
    (hmesh : planeNorm (adaptedMode L (0, 0)) ≤ packet7InitialRadius D / 2^j)
    (Y : Alg (irDim (packet7InitialRadius D) L)) :
    nativeOutgoingProbe D g w L k (nativeReceivingLowModeProjection (packet7InitialRadius D) L j Y) =
      nativeOutgoingProbe D g w L k Y := by
  classical
  let c := packet7InitialRadius D
  unfold nativeOutgoingProbe nativeSourceProbe
  split
  · rename_i hn
    let p := irEquiv c L (⟨(0,0),hn⟩,w)
    let u : Finset (Fin (4*irDim c L)) := {phiIdx p true, phiIdx p false}
    have hp : p ∈ lowShellModes c L j := by simpa [p, c, lowShellModes] using hmesh
    have hu : ∀ i ∈ u, blockMode i ∈ lowShellModes c L j := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa only [blockMode_phi] using hp
      · rw [Finset.mem_singleton.mp hi, blockMode_phi]
        exact hp
    have hcoord : (basis _).coord u (nativeReceivingLowModeProjection c L j Y) = (basis _).coord u Y := by
      rw [nativeReceivingLowModeProjection_eq]
      simp only [Module.Basis.coord_apply, repr_torus]
      rw [Finset.prod_eq_one (fun i hi => ite_eq_left (hu i hi)), one_mul]
    simp only [LinearMap.smul_apply]
    rw [hcoord]
  · simp

/-- At the actual shell-zero probe, summing the positive ordinary
orders of the signed finite-period retained tuples gives the centered
interaction insertion. The terms retain the exterior order and the
finite contact phase. -/
theorem selectedCenteredZero_outgoing_torus_hasSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (a₀ : ℝ) (ha₀ : 1 ≤ a₀) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let a : ℂ := (Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        ∃ (U : ℝ → ∀ l : NativeCenteredZeroIndex,
            VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (Uplane : ∀ l : NativeCenteredZeroIndex,
            VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (hU : ∀ L l, IsFiniteMeasure (U L l).variation),
          (∀ l, IsFiniteMeasure (Uplane l).variation) ∧
          (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (Uplane l)) atTop (𝓝 0)) ∧
          (∀ᶠ L : ℝ in atTop, ∃ hSide : 1 ≤ t*L,
            let T := t*L
            letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
            letI : ∀ l, IsFiniteMeasure (U L l).variation := hU L
            ∀ (w : ℤˣ) (x : (ℝ × ℝ) × (ℝ × ℝ)),
              let read := nativeOutgoingProbe D g w L 1
              let test := nativeCenteredRetainedRead c L T a read
              let X := nativeReceivingBilinear D g w L 0 (VectorMeasure.dirac x 1)
              let V := X - (nativeOutgoingProbe D g w L 0 X) • nativeSourceUnit D g w L 0
              HasSum (fun n : ℕ => ∑' p : Fin (n+1) → NativeCenteredZeroIndex,
                (-((t : ℂ)*a)^2) * (T : ℂ)^2 * ((n+1).factorial : ℂ)⁻¹ *
                  ∑ K, nativeCenteredProjectedTorusTupleTerm D g w L x (U L) test p K)
                (read (nativeInteractionInsertion D g L 0 V))) := by
  classical
  obtain ⟨di,hdi,Hi⟩ := selectedCenteredZero_projectedInsertion_hasSum P
  obtain ⟨dt,C,hdt,_,Ht⟩ := selectedCenteredZero_projectedTorusTail P a₀ ha₀
  obtain ⟨dz,Cz,hdz,_,Hz⟩ := selectedNativeUV_kinetic_le P
  refine ⟨min di (min dt dz), lt_min hdi (lt_min hdt hdz), ?_⟩
  intro i g hg D c t a
  obtain ⟨U,Uplane,_,hU,hUplane,hLim,hInput,_,_⟩ :=
    Ht i g (hg.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨_,hz,hdiv⟩ := Hz i g (hg.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨U,Uplane,hU,hUplane,hLim,?_⟩
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ t*L := (tendsto_id.const_mul_atTop ht).eventually_ge_atTop 1
  filter_upwards [Hi i g (hg.trans_le (min_le_left _ _)), eventually_gt_atTop (0 : ℝ),
    eventually_zeroMode_mem D, eventually_selectedProbe_in_lowShell D 0, hSide] with L hI hL hn hm hSide
  refine ⟨hSide,?_⟩
  intro T w x read test X V
  letI finitePeriod : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
  letI finiteInput (l : NativeCenteredZeroIndex) : IsFiniteMeasure (U L l).variation := hU L l
  let p := irEquiv c L (⟨(0,0),hn⟩,w)
  let u : Finset (Fin (4*irDim c L)) := {phiIdx p true, phiIdx p false}
  let B : ℂ := (nativeDivisor D g 1)⁻¹ * (L : ℂ)^2 * (-1)
  have hread (Y : Alg (irDim c L)) : read Y = B * (basis _).coord u Y := by
    simp only [read, nativeOutgoingProbe, nativeSourceProbe, dite_eq_left hn,
      LinearMap.smul_apply, smul_eq_mul, B, u, p]
    rw [ite_eq_right (not_lt_of_ge (phiIdx_false_lt_true p).le)]
    ring
  have hunit : read 1 = 0 := by
    simpa only [map_one, mul_zero, hread] using congrArg (B * ·)
      (coord_algebraMap_of_nonempty (show u.Nonempty by simp [u]) (1 : ℂ))
  let Q := nativeReceivingLowModeProjection c L 0
  have hproj : HasSum (fun n : ℕ => B * (basis _).coord u (Q (nativeCenteredProjectedCumulant D g L 0 V (n+1))))
      (B * (basis _).coord u (Q (nativeInteractionInsertion D g L 0 V))) :=
    ((hI w x u (by simp [u])).2).mul_left B
  have hmask (Y : Alg (irDim c L)) : read (Q Y) = read Y :=
    nativeOutgoingProbe_lowModeProjection D g w L 0 1 hm Y
  have hsum : HasSum (fun n : ℕ => read (nativeCenteredProjectedCumulant D g L 0 V (n+1)))
      (read (nativeInteractionInsertion D g L 0 V)) := by
    simpa only [← hread, hmask] using hproj
  refine hsum.congr_fun fun n => ?_
  exact (nativeCenteredZeroCumulant_eq_torusOrder_of_input D g w hL hz hdiv hn x (U L) read hunit
    (n+1) (hInput L hL hSide).1 (hInput L hL hSide).2
    (nativeCenteredRetainedRead_outgoing_translate D g w hL 0 hn)).tsum_eq

end TiltedIsing.Impl.Reference.Packet7R1
