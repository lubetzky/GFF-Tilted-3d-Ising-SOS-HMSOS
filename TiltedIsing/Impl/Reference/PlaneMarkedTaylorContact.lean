-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionMarkedTaylorLimit
import TiltedIsing.Impl.Reference.PositionShellContactDecomposition
import Mathlib.Tactic

/-! # The signed plane expansion of the marked Taylor contact -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The signed plane carry, unary and positive-order Wick sums on an ordered
marked contact. The incoming marked fields are divided once. -/
@[expose] noncomputable def nativePositionPlaneMarkedTaylorContact
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) (lab : NativePositionLocalLabel 1) : ℂ :=
  let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  let geometry := nativePositionShellGeometryP D g j
  (∑' l : I 1, nativePositionContactAmplitude (nativePositionCarryTrim labels l)
    nativePositionTrimGeometryP (labels.colors 1 l) 1 (d 1^(labels.degree 1 l/2) • U 1 l) lab) +
  (∑' l : I 1, ∑' K : NativePositionProperUnarySubset (labels.colors 1 l),
    let dirs : Fin 1 → Fin (labels.degree 1 l) → List (Fin 2) := fun _ => labels.directions 1 l
    nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
      nativePositionTrimGeometryP K.val.colors 1
      (K.val.coefficient geometry 0 dirs (fun k => ⟨0,k⟩)
        (fun _ => U 1 l) (fun _ => d 1) 1) lab) +
  (∑' n : ℕ, ∑' p : NativePositionShellTuple I 1 (n+1),
    ∑' K : {K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
        (fun k => labels.colors _ (p k)) // 0 < K.pairs},
      let dirs := fun k => labels.directions _ (p k)
      nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
        nativePositionTrimGeometryP K.val.colors 1
        (K.val.coefficient geometry 0 dirs nativePositionTupleSource
          (fun k => U _ (p k)) (fun k => d (nativePositionTupleSector 1 k)) 1) lab)

/-- The torus Taylor contact of fixed plane words converges to its signed plane
expansion in the same receiving units. -/
theorem selectedPositionMarkedTaylorContacts_tendsto_plane
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (_hDirs : ∀ m l k, (labels.directions m l k).length ≤ 2)
        (U : NativePositionWords labels) [∀ m l, IsFiniteMeasure (U m l).variation]
        (a A : ℝ), 0 < a → 0 < A → a + A/4 ≤ A →
        Γ ≤ (A/4)^2 → a + 4*Real.sqrt Γ ≤ A →
      let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let E (m : Fin 2) := nativeJetPlaneFamilyMass (labels.degree m) κ A R R
        (labels.directions m) (fun l => d m^(labels.degree m l/2) • U m l)
      (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) →
      (∀ m, E m < ⊤) → ENNReal.ofReal θ * E 0 ≤ 1/2 →
      ∀ lab : NativePositionLocalLabel 1,
      Tendsto (fun L : {L : ℝ // 0 < L} =>
        haveI : Fact (0 < packet7InitialRadius D / 2 * L.val) :=
          ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.val)) :=
          ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L.val)
          (nativePositionTrimGeometryT (packet7InitialRadius D / 2 * L.val) R
            (inv_pos.mpr (pow_pos zero_lt_two _)))
          (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 lab)
        (comap Subtype.val atTop) (𝓝 (nativePositionPlaneMarkedTaylorContact labels D g j U lab)) := by
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ := selectedPositionMarkedUnaryContacts_tendsto P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hConnected⟩ := selectedPositionMarkedConnectedContacts_tendsto P
  refine ⟨θ, max Γu Γc, min κu κc, hθ, hΓc.trans (le_max_right _ _), lt_min hκu hκc, ?_⟩
  intro i g j D R hz κ hκ hCap I labels hDirs U hFin a A ha hA hReserve hGram hConn d E
    hWin hMass hSmall lab
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hMass₁ : nativeJetPlaneFamilyMass (labels.degree 1) κ A R R (labels.directions 1)
      (fun l => (nativeDivisor D g j)⁻¹ ^ (labels.degree 1 l / 2) • U 1 l) < ⊤ := by
    simpa only [E, d, ite_eq_right hne] using hMass 1
  letI : ∀ l, IsFiniteMeasure (U 1 l).variation := hFin 1
  have hu := hUnary i g j hz κ hκ (hCap.trans (min_le_left _ _)) labels (hDirs 1) U a A
    ha hA hReserve ((le_max_left Γu Γc).trans hGram) (hWin 1) hMass₁ lab
  have hcRes : a + 4 * Real.sqrt Γc ≤ A := by
    refine le_trans ?_ hConn
    gcongr
    exact le_max_right _ _
  obtain ⟨hSummable, hc⟩ := hConnected i g j hz κ hκ (hCap.trans (min_le_right _ _))
    labels hDirs U a A ha hcRes hWin hMass hSmall lab
  let T (L : {L : ℝ // 0 < L}) : {T : ℝ // 0 < T} :=
    ⟨packet7InitialRadius D / 2 * L.val, mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  have hT : Tendsto (fun L => (T L).val) (comap Subtype.val atTop) atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr tendsto_comap
  have hd := nativePositionMarkedCarryContacts_tendsto labels U R κ A hR hκ hA
    (nativeDivisor D g j)⁻¹ T hT lab hMass₁
  have hSum := (hd.add hu).add hc
  change Tendsto _ _ (𝓝 (nativePositionPlaneMarkedTaylorContact labels D g j U lab)) at hSum
  refine hSum.congr fun L => ?_
  have : Fact (0 < (T L).val) := ⟨(T L).property⟩
  have : Fact (0 < R*(T L).val) := ⟨mul_pos hR Fact.out⟩
  rw [nativePositionShellTaylorContacts_eq_of_summable labels D g j L.val lab U (hSummable L)]
  simp only [ite_eq_right hne]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
