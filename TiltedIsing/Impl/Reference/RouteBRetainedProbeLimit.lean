-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.RouteBMarkedPairProbeLimit
public import TiltedIsing.Impl.Reference.PositionSubsetVariation
import TiltedIsing.Impl.Reference.NativeSeedProbeMass
import TiltedIsing.Impl.Reference.PositionPlaneSubsetMass
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout

/-! # Native period limit of the probe on a retained position subset -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

/-- The untrimmed outgoing plane probe vanishes except on a derivative-free
quadratic word. Its value there includes the outgoing field divisor and
the period-to-scaled-period conversion. -/
@[expose] noncomputable def routeBPlaneOutgoingProbe
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (a : ℂ)
    {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (V : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) : ℂ :=
  if hf : f = 2 then
    if ordinaryJetOrder dirs = 0 then
      (nativeDivisor D g j)⁻¹ * ((↑(packet7InitialRadius D / 2) : ℂ)⁻¹)^2 * a⁻¹^2 *
        (∫ᵛ y, nativeUVLowestModeTest 0 w (hf ▸ β) y
          ∂[ContinuousLinearMap.mul ℝ ℂ; hf ▸ V])
    else 0
  else 0

private theorem outgoingProbe_tendsto_of_variation
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (L : ι → {x : ℝ // 0 < x}) (hL : Tendsto (fun i => (L i).val) l atTop)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (a : ℂ)
    {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : ι → VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    [hFinite : ∀ i, IsFiniteMeasure (U i).variation] [IsFiniteMeasure V.variation]
    (h : Tendsto (fun i => VectorMeasure.etvDist (U i) V) l (𝓝 0)) :
    Tendsto (fun i =>
      let T := packet7InitialRadius D / 2 * (L i).val
      haveI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) (L i).property⟩
      nativeOutgoingProbe D g w (L i).val j
        (nativeSuccessorPairedJetWord (packet7InitialRadius D) (L i).val T a β dirs (U i)))
      l (𝓝 (routeBPlaneOutgoingProbe D g w j a β dirs V)) := by
  by_cases hf : f = 2
  · subst f
    simpa only [routeBPlaneOutgoingProbe, dite_true] using
      @routeB_nativeOutgoingProbe_pair_tendsto_of_variation ι l _ L hL D g w j a β dirs U V
        hFinite inferInstance h
  · rw [routeBPlaneOutgoingProbe, dite_eq_right hf]
    refine tendsto_const_nhds.congr fun i => ?_
    let T := packet7InitialRadius D / 2 * (L i).val
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) (L i).property⟩
    exact (nativeOutgoingProbe_pairedJetWord_eq_zero_of_ne_two
      D g w (L i).val T j a β dirs (U i) hf).symm

/-- For fixed incoming plane words the native outgoing probe of a signed
retained subset tends to the test of its plane coefficient. The subset
coefficient carries the incoming field divisions and the order factor. -/
theorem routeB_retainedSubset_outgoingProbe_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
      {r : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
      (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
      (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hDirs : ∀ i l, (dirs i l).length ≤ 2)
      (keep : Fin 1 → Σ i, Fin (src i)) (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
      (hEven : ∀ i, Even (f i))
      (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
      [∀ i, IsFiniteMeasure (U i).variation] (d : Fin (r+1) → ℂ) (orderFactor : ℂ),
      let D := packet7C3SelectedChart P i
      let R : ℝ := ((2 : ℝ)^j)⁻¹
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ →
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) < ⊤) →
        ∀ (w : ℤˣ) (a : ℂ),
        Tendsto (fun L : Ioi (0 : ℝ) =>
          let T := packet7InitialRadius D / 2 * L.val
          haveI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
          nativeOutgoingProbe D g w L.val (j+1)
            (nativeSuccessorPairedJetWord (packet7InitialRadius D) L.val T a
              K.colors (K.directions dirs)
              (K.coefficient (nativePositionShellGeometryT D g j L.val) root dirs keep
                U d orderFactor)))
          (comap Subtype.val atTop)
          (𝓝 (routeBPlaneOutgoingProbe D g w (j+1) a K.colors (K.directions dirs)
            (K.coefficient (nativePositionShellGeometryP D g j) root dirs keep U d orderFactor))) := by
  obtain ⟨κv, hκv, hVariation⟩ := selectedPositionRetainedSubset_weightedVariation_tendsto P
  obtain ⟨B, κp, hB, hκp, hPlane⟩ := selectedPositionPlaneRetainedSubset_weightedMass_of_inputMass P
  obtain ⟨κt, hκt, hTorus⟩ := selectedPositionTorusSubsetCoefficient_finite_weighted P
  refine ⟨min κv (min κp κt), lt_min hκv (lt_min hκp hκt), ?_⟩
  intro i g j hz r f src β K root dirs hDirs keep hSlots hEven U _ d orderFactor D R
    κ hκ hCap hInput w a
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let T (L : Ioi (0 : ℝ)) := packet7InitialRadius D / 2 * L.val
  have hT (L : Ioi (0 : ℝ)) : 0 < T L := mul_pos (packet7InitialRadius_half_pos D) L.property
  let A (L : Ioi (0 : ℝ)) :=
    haveI : Fact (0 < T L) := ⟨hT L⟩
    K.coefficient (nativePositionShellGeometryT D g j L.val) root dirs keep U d orderFactor
  let V := K.coefficient (nativePositionShellGeometryP D g j) root dirs keep U d orderFactor
  haveI (k : Fin (r+1)) : Nonempty (Fin (f k) ⊕ Fin (src k)) := hSlots k
  haveI : Nonempty (Fin K.degree ⊕ Fin 1) := ⟨.inr 0⟩
  haveI (L : Ioi (0 : ℝ)) : IsFiniteMeasure (A L).variation := by
    letI : Fact (0 < T L) := ⟨hT L⟩
    letI : Fact (0 < R * T L) := ⟨mul_pos hR (hT L)⟩
    exact (hTorus i g j hz L.property κ hκ (hCap.trans ((min_le_right _ _).trans
      (min_le_right _ _))) K root dirs hDirs hEven keep d orderFactor U (fun k =>
        (lintegral_mono (fun x => referencePlanar_torusSteinerWeight_le_planar
          (R * T L) κ hκ (R • x))).trans_lt (hInput k))).1
  haveI : IsFiniteMeasure V.variation :=
    (hPlane i g j hz κ hκ (hCap.trans ((min_le_right _ _).trans (min_le_left _ _)))
      K root dirs hDirs hSlots keep U d orderFactor hInput).1
  refine outgoingProbe_tendsto_of_variation (fun L : Ioi (0 : ℝ) => ⟨L.val, L.property⟩)
    tendsto_comap D g w (j+1) a K.colors (K.directions dirs) A V ?_
  have h := hVariation i g j hz K root dirs hDirs keep hSlots U d orderFactor κ hκ
    (hCap.trans (min_le_left _ _)) hInput
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun L => ?_)
  letI : Fact (0 < R * T L) := ⟨mul_pos hR (hT L)⟩
  rw [VectorMeasure.etvDist, ← lintegral_one]
  exact lintegral_mono fun z => referenceUV_torusSteinerWeight_one_le (R * T L) κ hκ (R • z)

end TiltedIsing.Impl.Reference.Packet7R1
