-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardEarlierJoinBirthRows

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Reference Packet7R1
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Spatial moment of a signed birth word at a specified receiving scale. -/
@[expose] noncomputable def earlierJoinBirthTorusMoment
    (D : AdaptedInfraredCutoffData) (κ q : ℝ) (hq : 0 < q) (L : Ioi (0 : ℝ))
    {f m : ℕ} (μ : VM f m) : ℝ≥0∞ :=
  let T := packet7InitialRadius D / 2 * L.val
  let : Fact (0 < q*T) := ⟨mul_pos hq (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
  ∫⁻ x, referenceUV_torusSteinerWeight (q*T) κ (q • x) ∂μ.variation

/-- Degree-weighted mass of a two-source birth coefficient at its receiving scale. -/
@[expose] noncomputable def earlierJoinBirthOutgoingJetMass
    (D : AdaptedInfraredCutoffData) (κ ρ q : ℝ) (hq : 0 < q) (L : Ioi (0 : ℝ))
    {f : ℕ} (dirs : Fin f → List (Fin 2)) (μ : VM f 2) : ℝ≥0∞ :=
  let T := packet7InitialRadius D / 2 * L.val
  let : Fact (0 < q*T) := ⟨mul_pos hq (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
  nativeJetMass T κ ρ q q dirs μ

set_option backward.isDefEq.respectTransparency false in
/-- The signed moving birth family converges on its retained labels. A
summable price on those labels bounds each finite retained fibre and
gives the two initial hypotheses of the later propagation. -/
theorem selectedEarlierJoinBirthFamily_tendsto_plane_of_retainedPrices
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (κ ρ : ℝ),
    0 ≤ κ → κ ≤ κ₀ → 0 < ρ →
    let D := packet7C3SelectedChart P i
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two j)
    let Side := Ioi (0 : ℝ)
    let l : Filter Side := comap Subtype.val atTop
    ‖nativeStepRatio D g j‖ < 1/4 →
    ∀ {I : (r : ℕ) → Fin (r+2) → Type}
      (V : ∀ r k, I r k → NativeEarlierJoinWord (earlierJoinBirthArity r k))
      (U : Side → ∀ r k a, VM (V r k a).degree (earlierJoinBirthArity r k)),
    let K (r : ℕ) (p : ∀ k, I r k) :=
      NativePositionRetainedSubset (fun k => (V r k (p k)).degree) (fun k => (V r k (p k)).colors)
    let H := Σ r p, K r p
    let degree (a : H) := a.2.2.degree
    let A (L : Side) (a : H) : VM (degree a) 2 :=
      let : Fact (0 < packet7InitialRadius D / 2 * L.val) :=
        ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      earlierJoinBirthCoefficient D g L.val j 0 (fun k => (V a.1 k (a.2.1 k)).dirs)
        (earlierJoinBirthSlots a.1) (fun k => U L a.1 k (a.2.1 k)) (fun _ => 1) a.2.2
    let plane (a : H) : VM (degree a) 2 :=
      earlierJoinPlaneBirthCoefficient D g j (fun k => (V a.1 k (a.2.1 k)).dirs)
        (fun k => (V a.1 k (a.2.1 k)).measure) a.2.2
    ∀ C : H → ℝ≥0∞, (∑' a, C a) < ⊤ →
    (∀ r k a, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V r k a).measure.variation) < ⊤) →
    (∀ r k a, Tendsto (fun L => earlierJoinBirthTorusMoment D κ R hR L
      (U L r k a - (V r k a).measure)) l (𝓝 0)) →
    (∀ᶠ L in l, ∀ a, earlierJoinBirthOutgoingJetMass D κ ρ (R/2) (half_pos hR) L
      (a.2.2.directions (fun k => (V a.1 k (a.2.1 k)).dirs)) (A L a) ≤ C a) →
    (∀ a, Tendsto (fun L => earlierJoinBirthTorusMoment D κ (R/2) (half_pos hR) L
      (A L a - plane a)) l (𝓝 0)) ∧
    (∀ a, (∫⁻ x, referencePlanar_steinerWeight κ ((R/2) • x) ∂(plane a).variation) < ⊤) := by
  let hComparison := selectedEarlierJoinBirthCoefficient_tendsto_plane_of_tuplePrice P
  refine ⟨hComparison.choose, hComparison.choose_spec.1, ?_⟩
  have hCmp := hComparison.choose_spec.2
  intro i g j κ ρ hκ hk hρ D R hR Side l hz I V U K H degree A plane C hC hPlane hLim hPrice
  let jetMass (L : Side) (a : H) :=
    earlierJoinBirthOutgoingJetMass D κ ρ (R/2) (half_pos hR) L
      (a.2.2.directions (fun k => (V a.1 k (a.2.1 k)).dirs)) (A L a)
  refine earlierJoinBirthFamily_weightedLimits_of_retainedPrices (I := fun r => ∀ k, I r k)
    (K := K) (degree := degree) l A plane
    (fun _ L μ => earlierJoinBirthTorusMoment D κ (R/2) (half_pos hR) L μ)
    (fun _ μ => ∫⁻ x, referencePlanar_steinerWeight κ ((R/2) • x) ∂μ.variation)
    jetMass C hC hPrice ?_
  intro r p B hB hBound a
  let x (k : Fin (r+2)) := V r k (p k)
  let dirs (k : Fin (r+2)) := (x k).dirs
  exact @hCmp i g j κ ρ hκ hk hρ hz r (fun k => (x k).degree) (fun k => (x k).colors)
    dirs (fun k => (x k).dirs_length) (fun k => (x k).positive) (fun L k => U L r k (p k))
    (fun k => (x k).measure) B hB (fun k => hPlane r k (p k))
    (fun k => hLim r k (p k)) hBound a

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
