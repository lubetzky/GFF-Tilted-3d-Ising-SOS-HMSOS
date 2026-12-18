-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVTaylorRowsMember
import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction
import Mathlib.Tactic

/-! # UV scalar Taylor rows on every finite support, and the native chart scale

The selected-member UV rows of
`physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps` are stated for a
nonempty support. On the empty support every source vanishes, and the rows are
trivial. The native chart of the selected trajectory sits at half the
 scale, which identifies the consumer's factor
`exp (-c √(N · A.shell.dStar))` with the member factor `exp (-c √(N · s/2))`.
-/

public section

namespace TiltedIsing.Impl.RG

open Transfer

/-- On the empty support every function vanishing at the zero source has
Taylor rows with any radius, constant and factor: there are no labels. -/
noncomputable def hmsosSampledScalarTaylorRows_empty {r B factor : ℝ}
    (f : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) → ℂ) (hf : f 0 = 0) :
    HmsosSampledScalarTaylorRows ∅ r B factor f where
  coefficient _ _ := 0
  bound _ e := absurd (e 0).property (Finset.notMem_empty _)
  expansion A _ := by
    have hA : A = 0 := funext fun e => absurd e.property (Finset.notMem_empty _)
    subst hA
    simp [hf, hmsosSampledScalarOrder]

/-- The principal logarithm of a self-quotient vanishes, including at zero. -/
theorem complex_log_div_self (a : ℂ) : Complex.log (a / a) = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [div_self ha]

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The outer chart of the selected member sits at the scale. -/
theorem outer_shell_dStar (T : Packet8NativeTrajectoryAt hb hx w d) :
    T.outer.shell.dStar = T.scale :=
  (T.packetOne.chart T.weight T.parameter).1

/-- The moving native chart before the profile change sits at half the
 scale. This is the chart `A₀` of the native history. -/
theorem movingNativeChart_outer_shell_dStar (T : Packet8NativeTrajectoryAt hb hx w d) :
    (Weak51.movingNativeChart T.outer).shell.dStar.val = T.scale.val / 2 := by
  change T.outer.shell.dStar.val / 2 = _
  rw [T.outer_shell_dStar]

/-- The native chart of the selected member sits at half the scale. -/
theorem native_shell_dStar (T : Packet8NativeTrajectoryAt hb hx w d) :
    T.native.shell.dStar.val = T.scale.val / 2 :=
  T.movingNativeChart_outer_shell_dStar

end Packet8NativeTrajectoryAt

namespace Weak51

open Dimers Filter Grassmann Lozenge Packet3 Transfer
open scoped ENNReal FirstSourceGaussianBanach Topology

local instance uvTaylorRowsAllSupportsFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The cutoff-zero UV defect against the selected native bulk UV source
has scalar Taylor rows with the winding factor on EVERY finite support,
including the empty one (Lemma 5.36 [`lem:finite-size-source-kernels`]). The factor is written at the
scale of the native history chart `A₀ = movingNativeChart T.outer`, as
`physicalT3_nativeSourceScalarPieces_of_taylorRows` consumes it. On a
nonempty support this is
`physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps` after
`A₀.shell.dStar = s/2`; on the empty support the source is zero and the
rows are empty. -/
theorem physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps_allSupports
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet) (ε : ConditionalRGDegreeParameter)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (E : Finset CoefficientRgEdge) {support lo p ρ : ℝ}
    (hSupport : 0 < support) (hlo : 0 < lo) (hp : 0 < p)
    (hpressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val) (hρ : 0 < ρ) :
    ∃ cap > (0 : ℝ), ∀ {s : {v : ℝ // 0 < v}} {b : ℝ} {P : VacuumPacketOneMember W support s b},
      s.val ≤ cap → b ≤ 1 →
      let field : {v : ℝ // 0 < v} := ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩
      VacuumPlanarMemberOuterCap P.C field.val p →
      ∃ aCap : {v : ℝ // 0 < v}, ∀ a : {v : ℝ // 0 < v}, a.val ≤ aCap.val →
      ∃ r K c : ℝ, 0 < r ∧ 0 < K ∧ 0 < c ∧ (E.card : ℝ) * K * r ≤ 1 / 2 ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
      ∀ (hb : β ∈ D.betaRange), ∃ N : ℕ,
      ∀ {x y : ℝ} (hx : (x,y) ∈ F.K) (i : W.weights) (d : ℝ) (sites : ℕ ≃ HexCoord)
        (z : DressedSourceParameter s.val b)
        (hm : firstBulkSourceMarkedNorm
          (movingFirstStepBulkKernel
            (Classical.choice (propFermionInputCoefficientSplitting D β hb (x,y)
              (coefficientRgSlopeMemSlice F.range hx β)))
            (P.K i) P.packingSize (P.packing i) sites z) a
            ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩ 0 ≤ ENNReal.ofReal d)
        (coordinates : SourceCriticalCoordinates),
      let T : Packet8NativeTrajectoryAt hb hx i.val d :=
        ⟨W, support, s, b, P, i, rfl, sites, a, ε, z, hm, coordinates⟩
      (∀ X : CoefficientRgFiniteSource E, ‖X‖ < ρ →
        AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2) →
      ∀ (torus : RGTorusShape) (hT : torus ∈ D.tori),
        N ≤ torus.scale → lo ≤ (torus.scale : ℝ) * (s.val / 2) →
      ∀ (G : CoefficientRgSampledPhysicalGrid torus), IsUnitTwist G.twist →
      ∀ (S : LastModeMovingCoordinates torus G.twist) (hS : S.family = P.fast i),
        (show DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar from hS ▸ S.member) = z →
      ∀ (r' : ℝ), r' ≠ 0 →
      let aug X := grassmannScalarPart G.modes
        (physicalTorusCompensatedUVPolynomial D β (x,y) hT G S T.outer (P.cut i) r' G.sites E X)
      Nonempty (HmsosSampledScalarTaylorRows E r K
        (Real.exp (-c * Real.sqrt ((torus.scale : ℝ) *
          (movingNativeChart T.outer).shell.dStar.val)))
        (fun X => Complex.log (aug X / aug 0) - T.uvSource X)) := by
  classical
  by_cases hE : E.Nonempty
  · obtain ⟨cap, hcap, h⟩ := physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps
      F W ε hexistence hparity E hE hSupport hlo hp hpressure hρ
    refine ⟨cap, hcap, ?_⟩
    intro s b P hs hb field hOuter
    obtain ⟨aCap, h⟩ := h hs hb hOuter
    refine ⟨aCap, fun a ha => ?_⟩
    obtain ⟨r, K, c, hr, hK, hc, hEKr, h⟩ := h a ha
    refine ⟨r, K, c, hr, hK, hc, hEKr, ?_⟩
    filter_upwards [h] with β h
    intro D hb
    obtain ⟨N, h⟩ := h hb
    refine ⟨N, ?_⟩
    intro x y hx i d sites z hm coordinates T hUV torus hT hN hSize G hTw S hS hz r' hr' aug
    have hd : (movingNativeChart T.outer).shell.dStar.val = s.val / 2 :=
      T.movingNativeChart_outer_shell_dStar
    rw [hd]
    exact h hx i d sites z hm coordinates hUV torus hT hN hSize G hTw S hS hz r' hr'
  · obtain rfl : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    refine ⟨1, one_pos, ?_⟩
    intro s b P _ _ _ _
    refine ⟨⟨1, one_pos⟩, fun _ _ => ⟨1, 1, 1, one_pos, one_pos, one_pos, by simp, ?_⟩⟩
    refine Filter.Eventually.of_forall fun β => ?_
    intro D hb
    refine ⟨0, ?_⟩
    intro x y hx i d sites z hm coordinates T _ torus hT _ _ G _ S _ _ r' _ aug
    refine ⟨hmsosSampledScalarTaylorRows_empty _ ?_⟩
    show Complex.log (aug 0 / aug 0) - T.uvSource (0 : CoefficientRgFiniteSource ∅) = 0
    rw [complex_log_div_self, T.uvSource_zero, sub_zero]

end Weak51

end TiltedIsing.Impl.RG
