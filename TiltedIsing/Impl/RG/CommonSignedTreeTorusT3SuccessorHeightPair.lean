-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgBulkSourceCarrier
public import TiltedIsing.Impl.Transfer.HmsosLeafSpectralVariance
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMoments
import TiltedIsing.Impl.Lozenge.TorusHeight
import TiltedIsing.Impl.Transfer.LiftMeanSlope

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer TiltedIsing.Impl.Height MeasureTheory

/-- The forward lattice steps in the diagonal height chart. -/
def packet8HeightStep (i : Fin 2) : HexCoord := if i = 0 then (1, 0) else (0, 1)

/-- The black anchor relative to the initial vertex of a positive height
step. In particular the north step starts a unit east of its black anchor
(the proof of Theorem 5.54 [`thm:height-spectral-density`]). -/
def packet8HeightAnchor (i : Fin 2) : HexCoord := if i = 0 then 0 else (-1, 0)

/-- Edge associated with a positive height step, including its black anchor. -/
def packet8HeightEdge (x : HexCoord) (i : Fin 2) : CoefficientRgEdge :=
  (x + packet8HeightAnchor i, i.castSucc)

/-- The increment of the actual density-centered height, in the coordinates
of the real-point moment consumed by the weak RG theorem. -/
noncomputable def packet8HeightIncrement (ν : StationaryErgodicLozengeLaw)
    (M : PlaneHoneycombMatching) (x : HexCoord) (i : Fin 2) : ℝ :=
  quantitativeCoordinateChangeG ν M (diagonalPointOfHexCoord (x + packet8HeightStep i)) -
    quantitativeCoordinateChangeG ν M (diagonalPointOfHexCoord x)

/-- The two centered observables agree with opposite signs at the actual
anchors of the two coordinate steps. -/
theorem packet8HeightIncrement_eq_edge (ν : StationaryErgodicLozengeLaw)
    (M : PlaneHoneycombMatching) (x : HexCoord) (i : Fin 2) :
    packet8HeightIncrement ν M x i =
      -(coefficientRgEdgeIndicator M (packet8HeightEdge x i) -
        lozengeOrientationDensity ν i.castSucc) := by
  have hheight : (matchingHeight M (x + packet8HeightStep i) : ℝ) -
      (matchingHeight M x : ℝ) = -coefficientRgEdgeIndicator M (packet8HeightEdge x i) := by
    fin_cases i
    · change (matchingHeight M (x + (1, 0)) : ℝ) - (matchingHeight M x : ℝ) =
        -coefficientRgEdgeIndicator M (x + 0, 0)
      rw [matchingHeight_east, add_zero]
      simp only [matchingEastStep, coefficientRgEdgeIndicator]
      split_ifs <;> push_cast <;> ring
    · obtain ⟨a, b⟩ := x
      have hneighbor :
          M.val (whiteVertex (a, b)) = 1 ↔ M.val (blackVertex (a - 1, b)) = 1 := by
        have h := M.choice_neighbor_iff (blackVertex (a - 1, b)) 1
        simpa [lozengeNeighbor, honeycombNeighborCoord, blackVertex, whiteVertex] using h
      change (matchingHeight M ((a, b) + (0, 1)) : ℝ) - (matchingHeight M (a, b) : ℝ) =
        -coefficientRgEdgeIndicator M ((a, b) + (-1, 0), 1)
      rw [matchingHeight_north]
      simp only [matchingNorthStep, coefficientRgEdgeIndicator, Prod.mk_add_mk, add_zero,
        ← sub_eq_add_neg, hneighbor]
      split_ifs <;> push_cast <;> ring
  unfold packet8HeightIncrement quantitativeCoordinateChangeG
  rw [diagonalLiftHeight_integer, diagonalLiftHeight_integer]
  calc
    _ = ((matchingHeight M (x + packet8HeightStep i) : ℝ) -
        (matchingHeight M x : ℝ)) + lozengeOrientationDensity ν i.castSucc := by
      have h0 : packet8HeightStep (0 : Fin 2) = (1, 0) := rfl
      have h1 : packet8HeightStep (1 : Fin 2) = (0, 1) := rfl
      fin_cases i
      · change _ = _ + lozengeOrientationDensity ν 0
        simp only [show packet8HeightStep ⟨0, by omega⟩ = (1, 0) from h0,
          diagonalPointOfHexCoord, Prod.fst_add, Prod.snd_add, add_zero, Int.cast_add,
          Int.cast_one]
        ring
      · change _ = _ + lozengeOrientationDensity ν 1
        simp only [show packet8HeightStep ⟨1, by omega⟩ = (0, 1) from h1,
          diagonalPointOfHexCoord, Prod.fst_add, Prod.snd_add, add_zero, Int.cast_add,
          Int.cast_one]
        ring
    _ = _ := by rw [hheight]; ring

/-- The centered pair of physical edge indicators with the raw product
written using idempotence on coincident edges. -/
noncomputable def packet8CenteredEdgePair (ν : StationaryErgodicLozengeLaw)
    (e f : CoefficientRgEdge) (M : PlaneHoneycombMatching) : ℝ :=
  let I := coefficientRgEdgeIndicator M e
  let J := coefficientRgEdgeIndicator M f
  let r := lozengeOrientationDensity ν e.2
  let s := lozengeOrientationDensity ν f.2
  (if e = f then I else I * J) - s * I - r * J + r * s

/-- The actual ordered pair with its coincident-edge contact. The contact
condition compares the shifted oriented edges. -/
theorem packet8HeightPair_eq_shiftedContact (ν : StationaryErgodicLozengeLaw)
    (M : PlaneHoneycombMatching) (x y : HexCoord) (i j : Fin 2) :
    packet8HeightIncrement ν M x i * packet8HeightIncrement ν M y j =
      packet8CenteredEdgePair ν (packet8HeightEdge x i) (packet8HeightEdge y j) M := by
  rw [packet8HeightIncrement_eq_edge, packet8HeightIncrement_eq_edge, neg_mul_neg]
  let e := packet8HeightEdge x i
  let f := packet8HeightEdge y j
  let I := coefficientRgEdgeIndicator M e
  let J := coefficientRgEdgeIndicator M f
  change (I - lozengeOrientationDensity ν e.2) * (J - lozengeOrientationDensity ν f.2) = _
  unfold packet8CenteredEdgePair
  change _ = (if e = f then I else I * J) -
    lozengeOrientationDensity ν f.2 * I - lozengeOrientationDensity ν e.2 * J +
      lozengeOrientationDensity ν e.2 * lozengeOrientationDensity ν f.2
  suffices h : (if e = f then I else I * J) = I * J by rw [h]; ring
  split_ifs with h
  · have hIJ : J = I := congrArg (coefficientRgEdgeIndicator M) h.symm
    rw [hIJ]
    dsimp only [I]
    unfold coefficientRgEdgeIndicator
    split_ifs <;> norm_num
  · rfl

private theorem packet8HeightTestPhase_add (p : HeightTestPlane) (x y : HexCoord) :
    heightTestPhase p (x + y) = heightTestPhase p x * heightTestPhase p y := by
  have h : heightTestAngle p (x + y) = heightTestAngle p x + heightTestAngle p y := by
    simp only [heightTestAngle, Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring
  rw [heightTestPhase, h, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

/-- The two shifted anchors give the relative phase `exp(i p·(sᵢ-sⱼ))`
with the inverse-transform convention in §5.7.2 [`sec:height-covariance`]. This multiplies
the full pair, before any projection, including its contact part. -/
theorem packet8HeightPair_phase (p : HeightTestPlane) (x y : HexCoord) (i j : Fin 2)
    (pair : ℂ) :
    heightTestPhase p ((packet8HeightEdge x i).1 - (packet8HeightEdge y j).1) * pair =
      heightTestPhase p (x - y) *
        (heightTestPhase p (packet8HeightAnchor i - packet8HeightAnchor j) * pair) := by
  change heightTestPhase p (x + packet8HeightAnchor i - (y + packet8HeightAnchor j)) * pair = _
  rw [show x + packet8HeightAnchor i - (y + packet8HeightAnchor j) =
    (x - y) + (packet8HeightAnchor i - packet8HeightAnchor j) by abel,
    packet8HeightTestPhase_add, mul_assoc]

/-- Tested pair on the matching carrier, with the relative Fourier phase
applied to the whole centered indicator product and the exact contact
retained. The normalizations on both sides use the same matching law. -/
theorem packet8HeightPair_tested (ν : StationaryErgodicLozengeLaw)
    (p : HeightTestPlane) (x y : HexCoord) (i j : Fin 2) :
    let e := packet8HeightEdge x i
    let f := packet8HeightEdge y j
    (∫ M, heightTestPhase p (x - y) *
      (heightTestPhase p (packet8HeightAnchor i - packet8HeightAnchor j) *
        ((packet8HeightIncrement ν M x i * packet8HeightIncrement ν M y j : ℝ) : ℂ))
        ∂ν.measure) =
    (∫ M, heightTestPhase p (e.1 - f.1) * (packet8CenteredEdgePair ν e f M : ℂ) ∂ν.measure) := by
  intro e f
  apply integral_congr_ae
  filter_upwards [] with M
  rw [← packet8HeightPair_phase, packet8HeightPair_eq_shiftedContact]

/-- Convert the full edge-pair inverse Fourier identity to the actual
gradient-pair identity, with the same `(2π)⁻²` normalization. The input
also tests `e = f`, so the phase is applied to the covariance including
the coincident-edge contact (the proof of Theorem 5.54 [`thm:height-spectral-density`]). -/
theorem packet8HeightPair_fourier_of_edgeFourier (ν : StationaryErgodicLozengeLaw)
    (S : HeightTestPlane → Fin 3 → Fin 3 → ℂ)
    (hEdge : ∀ e f : CoefficientRgEdge,
      Complex.ofReal (∫ M, packet8CenteredEdgePair ν e f M ∂ν.measure) =
        (∫ p in heightSpectralSquare, heightTestPhase p (e.1 - f.1) * S p e.2 f.2) /
          (((2 * Real.pi) ^ 2 : ℝ) : ℂ))
    (x y : HexCoord) (i j : Fin 2) :
    Complex.ofReal (∫ M, packet8HeightIncrement ν M x i * packet8HeightIncrement ν M y j
      ∂ν.measure) =
      (∫ p in heightSpectralSquare, heightTestPhase p (x - y) *
        (heightTestPhase p (packet8HeightAnchor i - packet8HeightAnchor j) * S p i.castSucc j.castSucc)) /
        (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
  simp_rw [packet8HeightPair_eq_shiftedContact]
  have htype (z : HexCoord) (k : Fin 2) : (packet8HeightEdge z k).2 = k.castSucc := rfl
  simpa only [packet8HeightPair_phase, htype] using hEdge (packet8HeightEdge x i) (packet8HeightEdge y j)

end TiltedIsing.Impl.RG

end
