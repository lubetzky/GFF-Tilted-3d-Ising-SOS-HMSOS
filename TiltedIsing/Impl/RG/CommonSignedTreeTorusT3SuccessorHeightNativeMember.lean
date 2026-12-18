-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeTrajectory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightCovarianceStatement

/-! # At the corrected (C.3) member -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51 Transfer TiltedIsing.Impl.Height Filter
open scoped Topology

local instance packet8NativeMemberFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- Evaluate the strictly positive Taylor orders of the corrected ordered
field interaction on the given finite edge support. -/
noncomputable def sourceField (T : Packet8NativeTrajectoryAt hb hx w d)
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E) : SourceRGRawKernel :=
  fun n α p => ∑' m : ℕ, coefficientRgSourceTaylorSum (m + 1)
    (fun e => T.correctedSource (List.ofFn fun i => (e i).val) n α p) A

/-- The based UV scalar includes the first integration and the separate
connected vacuum contraction of the outer-to-native covariance correction.
For the latter, the zero-source inputs carry the compensated interaction
and all marked slots retain their original order. -/
noncomputable def uvSource (T : Packet8NativeTrajectoryAt hb hx w d)
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E) : ℂ :=
  let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
  let outer : SourceWord → Raw
    | [] => T.outerInput.value
    | e :: es => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (e, es)
  coefficientRgFirstStepUltravioletSource T.bulk E A +
    ∑' m : ℕ, coefficientRgSourceTaylorSum (m + 1)
      (fun e => connectedScalar g outer (List.ofFn fun i => (e i).val)) A

/-- The field-free increment of the corrected source action on the selected
trajectory, in the shell's normalized fields. -/
noncomputable def shellSource (T : Packet8NativeTrajectoryAt hb hx w d)
    {E : Finset CoefficientRgEdge} (j : ℕ) (A : CoefficientRgFiniteSource E) : ℂ :=
  sourceRGSourceOnlyScaleTerm T.native T.shells T.prescription T.compensated T.sourceField j A

/-- The full based source response function on a finite edge support. -/
noncomputable def sourceLimit (T : Packet8NativeTrajectoryAt hb hx w d)
    {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E) : ℂ :=
  coefficientRgSourceSeriesLimit T.uvSource T.shellSource A

/-- The actual shell's quadratic source derivative in the two ordered edge
directions. A repeated edge gives two copies of the same direction. -/
noncomputable def shellPair (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) (e : Fin 2 → CoefficientRgEdge) : ℂ :=
  2 * coefficientRgSourceTupleReadout (fun E => T.shellSource (E := E) j) e

/-- The quadratic response includes both UV terms and the full shell series.
The two differentiation directions retain their labels at repeated edges. -/
noncomputable def responsePair (T : Packet8NativeTrajectoryAt hb hx w d)
    (e : Fin 2 → CoefficientRgEdge) : ℂ :=
  2 * coefficientRgSourceTupleReadout (fun E => T.sourceLimit (E := E)) e

/-- The physical normalized one-source bilinear at the origin, on the
corrected trajectory used for the scalar response. -/
noncomputable def density (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) (r : Fin 3) (ω : Fin 2) : ℂ :=
  let e : CoefficientRgEdge := (0, r)
  let A : CoefficientRgFiniteSource {e} := fun _ => 1
  sourceRGRawBilinearReadout (sourceRGRawOneSource
    (sourceRGSourceFieldDifference T.native T.shells T.prescription
      T.compensated T.sourceField j) A) ω ω

end Packet8NativeTrajectoryAt

/-- The native member at the law. The law is tied to the response of that member,
including at coincident source labels. -/
structure Packet8NativeSelectedMemberAt
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (ν : StationaryErgodicLozengeLaw) (T : Packet8NativeTrajectoryAt hb hx w d) : Prop where
  member : T.IsMatched
  second_cumulant : ∀ e : Fin 2 → CoefficientRgEdge,
    Complex.ofReal (coefficientRgEdgeCumulant ν 2 e) = T.responsePair e

/-- The law/weight selector with the native member at each selected
witness. The prefactor and decay rate in the marked bound precede temperature. -/
structure Packet8NativeLawSelection (F : Weak51.Family) where
  threshold : ℝ
  prefactor : {B : ℝ // 0 < B}
  rate : {q : ℝ // 0 < q}
  lawAndWeight : ∀ β : ℝ, threshold ≤ β → β ∈ (F.D.slice β).betaRange →
    ∀ x y : ℝ, (x, y) ∈ F.K → StationaryErgodicLozengeLaw × LiquidHoneycombWeights
  trajectory : ∀ β : ℝ, ∀ hβ : threshold ≤ β, ∀ hb : β ∈ (F.D.slice β).betaRange,
    ∀ x y : ℝ, ∀ hx : (x, y) ∈ F.K,
    Packet8NativeTrajectoryAt hb hx (lawAndWeight β hβ hb x y hx).2
      (prefactor.val * Real.exp (-rate.val * Real.rpow β (2 / 5)))
  member : ∀ β hβ hb x y hx,
    Packet8NativeSelectedMemberAt (lawAndWeight β hβ hb x y hx).1 (trajectory β hβ hb x y hx)

/-- The density estimates at the selected (C.3) member. The coupling
is evaluated at this member's quartic limit. The physical transfer uses
the corrected source readout, and the phase uses height coordinates. -/
structure Packet8NativeSelectedDensityAt
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
    {d : ℝ} {T : Packet8NativeTrajectoryAt hb hx w d} (_M : Packet8NativeSelectedMemberAt ν T)
    (R : Packet8ReferenceDensityHistory T.native) (C : ℝ) where
  coupling_small : |R.coupling T.quarticLimit| ≤ C * d
  quartic_match : Tendsto (R.quartic (R.coupling T.quarticLimit)) atTop
    (𝓝 T.quarticLimit)
  initial_density_ne_zero :
    ∀ ω, R.rawDensity (R.coupling T.quarticLimit) 0 ω ≠ 0
  b : Fin 2 → ℂ
  c : Fin 3 → Fin 2 → ℂ
  b_ne_zero : ∀ ω, b ω ≠ 0
  b_close : ∀ ω, ‖b ω - 1‖ ≤ C * d
  q_close : ∀ j ω, ‖R.density (R.coupling T.quarticLimit) j ω - b ω‖ ≤
    C * d * (2 : ℝ) ^ (-(j : ℝ) / 2)
  transfer : ∀ j r ω,
    ‖T.density j r ω - c r ω * R.density (R.coupling T.quarticLimit) j ω‖ ≤
      C * d * (2 : ℝ) ^ (-(j : ℝ) / 32)
  c_close : ∀ r ω,
    let p := T.native.shell.p ω
    let pHeight := packet8ModeMomentum (WithLp.toLp 2 ![p.1, p.2])
    let displacement := honeycombNeighborCoord (0, 0) r
    ‖c r ω - (coefficientRgLiquidEdgeWeight w r : ℂ) *
      Complex.exp (Complex.I * (heightTestAngle pHeight displacement : ℂ))‖ ≤ C * d

namespace Packet8NativeSelectedMemberAt

/-- The response exported by the selected law equals the native producer's
second derivative on every ordered edge pair. -/
theorem responsePair_eq_producer
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
    {d : ℝ} {T : Packet8NativeTrajectoryAt hb hx w d} (M : Packet8NativeSelectedMemberAt ν T)
    {hK : CompactPositiveSlopes F.K} {C₀ c₀ C₁ Cr s₀ : ℝ}
    (law : Packet8SelectedLawAt F hb hx hK C₀ c₀ C₁ Cr s₀ w ν)
    (e : Fin 2 → CoefficientRgEdge) :
    law.response.coefficient 2 e = T.responsePair e :=
  (law.response.cumulant_eq 2 (by decide) e).symm.trans (M.second_cumulant e)

end Packet8NativeSelectedMemberAt

end TiltedIsing.Impl.RG

end
