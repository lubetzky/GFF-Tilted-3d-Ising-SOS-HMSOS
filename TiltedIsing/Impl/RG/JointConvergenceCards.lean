-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
public import TiltedIsing.Impl.RG.CoefficientRgStatementsLocalLimit
public import TiltedIsing.Impl.Probability.CumulantMoments
public import TiltedIsing.Impl.Height.LogKernelFourier
public import TiltedIsing.Impl.Height.SmoothEdgeSource
public import TiltedIsing.Impl.Transfer.HmsosHeightCovarianceLimitStatement
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferDiagonalStatement
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMoments
public import TiltedIsing.Frozen.Defs.TestPairing

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Height TiltedIsing.Impl.Probability TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
open scoped FourierTransform SchwartzMap

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The prescribed-sector law statement at one common cold threshold.
For each slope and each sufficiently large temperature, the sector limit
and mixing properties belong to the same law. -/
def Packet10SectorLawCard (F : Family) (_hF : Admissible F) : Prop :=
  ∃ β₅ : ℝ, 0 < β₅ ∧
    ∀ β : ℝ, β₅ ≤ β →
      ∀ hb : β ∈ (F.D.slice β).betaRange,
        ∀ x y : ℝ, ∀ hx : (x, y) ∈ F.K,
          ∃ ν : StationaryErgodicLozengeLaw,
            CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
              (coefficientRgSlopeMemSlice F.range hx β) ν ∧
            HmsosMixingLozengeLaw ν

/-- The tested covariance and real-point second-moment statement, with
the matched dispersion `AD` fixed by the selected member. The
covariance, logarithmic variance, and second moment all use this same `ν`.
This mirrors `Packet8HeightCovarianceAt` from the statement module. -/
def Packet10HeightCovarianceAt (ν : StationaryErgodicLozengeLaw)
    (AD : Plane ≃ₗ[ℝ] Plane) : Prop :=
  ∃ (aStar : ℝ) (Ld : Plane ≃ₗ[ℝ] Plane),
    HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw ν) aStar AD Ld ∧
    CoefficientRgLogHeightVariance (hmsosDiagonalHeightLaw ν) aStar AD Ld ∧
    (∀ F G : SchwartzMap Plane ℝ, (∫ u, F u) = 0 → (∫ u, G u) = 0 →
      (∀ k : ℕ+, Integrable (fun h =>
        TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k F h *
          TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k G h)
        (hmsosDiagonalHeightLaw ν : Measure _)) ∧
      Tendsto (fun k : ℕ+ => Complex.ofReal (∫ h,
        TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k F h *
          TiltedIsing.testPairing (hmsosDiagonalHeightLaw ν : Measure _) k G h
            ∂(hmsosDiagonalHeightLaw ν : Measure _))) atTop
        (𝓝 (diagonalHeightFourierCovariance aStar AD F G))) ∧
    HmsosDiagonalHeightSecondMoment ν

/-- The oriented edge indicators on the diagonal lattice, in the carrier
`EdgeSourceIndicators` used by `eq:smooth-edge-source`. -/
@[expose] def packet10EdgeSourceIndicators
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) : EdgeSourceIndicators :=
  fun x r => decide (M.val (blackVertex x) = r)

/-- The centered edge-source observable from `eq:smooth-edge-source`, evaluated
on a matching under the density vector of the same law. -/
@[expose] noncomputable def packet10EdgeSourceObservable
    (ν : StationaryErgodicLozengeLaw) (a : EdgeSourceProfiles) (k : ℕ+)
    (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching) : ℝ :=
  smoothEdgeObservable a (packet10EdgeSourceIndicators M)
    (fun r => lozengeOrientationDensity ν r) k

/-- A single annulus and a uniform bound for every Schwartz seminorm of a list
of scale-dependent real profiles. The family indices are source directions,
scales, and the three edge orientations. -/
def Packet10UniformAnnularEdgeProfiles {m : ℕ} (ε R : ℝ)
    (S : ℕ × ℕ → ℝ) (a : Fin m → EdgeSourceProfiles) : Prop :=
  0 < ε ∧ ε < R ∧
    (∀ p n, 0 ≤ S (p, n)) ∧
    (∀ i k r, tsupport (fun p => logKernelFourierTransform (a i k r) p) ⊆
      {p : Plane | ε ≤ ‖p‖ ∧ ‖p‖ ≤ R}) ∧
    (∀ p n i k r, SchwartzMap.seminorm ℝ p n (a i k r) ≤ S (p, n))

/-- The mixed moment-partition cumulant of the list of edge-source observables
`T_{k,i}`. Its slots remain labeled, so coincident directions are retained. -/
@[expose] noncomputable def packet10EdgeSourceMixedCumulant
    (ν : StationaryErgodicLozengeLaw) {m : ℕ}
    (a : Fin m → EdgeSourceProfiles) (k : ℕ+) : ℝ := by
  classical
  exact ∑ π ∈ (Finset.univ : Finset (Finset (Finset (Fin m)))).filter
      IsCoefficientRgSetPartition,
    cumulantWeight π.card * ∏ B ∈ π,
      ∫ M, ∏ i ∈ B, packet10EdgeSourceObservable ν (a i) k M ∂ν.measure

/-- The statement in the source's edge-observable form. For each fixed
order, annulus, and profile-seminorm bounds, the constant may depend on those
data. The cold threshold is kept outside the order quantifier in
`Packet10JointLawCards`, so the smallness requirement on `d_β` is independent
of the number of source slots. -/
def Packet10AnnularEdgeSourceCumulantAt (ν : StationaryErgodicLozengeLaw) : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ ε R : ℝ, ∀ S : ℕ × ℕ → ℝ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin m → EdgeSourceProfiles,
      Packet10UniformAnnularEdgeProfiles ε R S a →
      ∀ k : ℕ+,
        |packet10EdgeSourceMixedCumulant ν a k| ≤
          C * ((k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))

/-- The joint premise statement. Its single law witness `ν` is the sector
law and also carries the covariance and second moment and the higher
cumulants. Thus the packets cannot choose separate infinite-volume laws. -/
def Packet10JointLawCards (F : Family) (_hF : Admissible F) : Prop :=
  ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β →
      ∀ hb : β ∈ (F.D.slice β).betaRange,
        ∀ x y : ℝ, ∀ hx : (x, y) ∈ F.K,
          ∃ ν : StationaryErgodicLozengeLaw,
            CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
              (coefficientRgSlopeMemSlice F.range hx β) ν ∧
            HmsosMixingLozengeLaw ν ∧
            ∃ AD : Plane ≃ₗ[ℝ] Plane,
              Packet10HeightCovarianceAt ν AD ∧
              Packet10AnnularEdgeSourceCumulantAt ν

end TiltedIsing.Impl.RG.Weak51

end
