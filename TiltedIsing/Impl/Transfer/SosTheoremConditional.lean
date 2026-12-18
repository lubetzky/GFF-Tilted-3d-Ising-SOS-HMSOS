-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.InteractingWitnessTailStatement
public import TiltedIsing.Impl.Sos.RgInputExternalInputNodes
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferDiagonalStatement
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferCoordinate
public import TiltedIsing.Impl.Transfer.HmsosHeightCovarianceLimitStatement
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
public import TiltedIsing.Impl.Transfer.SosPhysicalComponentTailStatement
public import TiltedIsing.Impl.Transfer.SosPhysicalDiagonalLaw
public import TiltedIsing.Impl.Transfer.SosPhysicalGffTransfer
public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitLaw
import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitStationarity
public import TiltedIsing.Frozen.Defs.ConvergesLocally
public import TiltedIsing.Frozen.Defs.IsAdmissibleWinding
public import TiltedIsing.Frozen.Defs.SosLaw

/-! # SOS coefficient-RG application boundary 

The generic `RGAdmissible` carrier has a β-independent torus set. The SOS
application instead needs an eventual torus threshold depending on β . This Prop records the coefficient-RG outputs
needed by the frozen SOS theorem directly on its physical coefficient
family. It is a statement interface, not a proof of those outputs or an
`RGAdmissible` instance. The source coefficients are included as actual
edge cumulants with their translation and response-decay clauses.

The compact slope range is fixed first. At each sufficiently large β the
period threshold is then chosen, and the diagonal law and covariance data
are uniform over every slope pair in that compact set. The witness-tail
clause is the exact SOS specialization of coefficient-RG conclusion (iii).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Dimers
open MeasureTheory
open Filter Topology
open scoped BigOperators

noncomputable section

/-- The sum of the two absolute stage displacements at a site, §6.4 [`sec:sos-physical-limit`]. These local aliases avoid importing the unfinished
component-size consumer while retaining the source event verbatim. -/
def sosK3DisplacementMagnitude (p : SosPhysicalTriple) (z : HexCoord) : ℕ :=
  (p 1 z - p 2 z).natAbs + (p 0 z - p 1 z).natAbs

/-- The source tail event for the two SOS stage displacements. -/
def sosK3DisplacementTailEvent (z : HexCoord) (r : ℕ) : Set SosPhysicalTriple :=
  {p | r ≤ sosK3DisplacementMagnitude p z}

/-- The right-hand side of eq. (6.17) [`eq:sos-displacement-tail`]. -/
def sosK3DisplacementTailBound (β C c : ℝ) (r : ℕ) : ℝ :=
  C * Real.exp (-c * β ^ ((2 : ℝ) / 5) * r) +
    C * Real.exp (-c * max (Real.sqrt β) r)

/-- An oriented plane-honeycomb edge, with its black-triangle anchor. -/
abbrev SosBulkEdge := HexCoord × Fin 3

/-- The indicator of the edge selected by a perfect matching. -/
def sosBulkEdgeIndicator (M : TiltedIsing.Impl.Dimers.PlaneHoneycombMatching)
    (e : SosBulkEdge) : ℝ :=
  if M.val (blackVertex e.1) = e.2 then 1 else 0

/-- A joint moment of labelled edge occurrences; repeated edges remain
separate occurrences, as in `thm:bulk-source-functional` (Theorem 5.34 [`thm:bulk-source-functional`]). -/
noncomputable def sosBulkEdgeBlockMoment (L : StationaryErgodicLozengeLaw)
    {m : ℕ} (e : Fin m → SosBulkEdge) (B : Finset (Fin m)) : ℝ :=
  ∫ M, ∏ i ∈ B, sosBulkEdgeIndicator M (e i) ∂L.measure

/-- The finite set-partition predicate in the moment formula for an edge
cumulant. -/
def IsSosBulkEdgeSetPartition {m : ℕ}
    (π : Finset (Finset (Fin m))) : Prop :=
  (∀ B ∈ π, B.Nonempty) ∧
  π.biUnion (fun B => B) = Finset.univ ∧
  ∀ B ∈ π, ∀ C ∈ π, B ≠ C → Disjoint B C

/-- The edge cumulant in its moment-partition formula. Labels are retained,
so coincident geometric edges at distinct positions in the tuple remain
distinct occurrences, Theorem 5.34 [`thm:bulk-source-functional`]. -/
noncomputable def sosBulkEdgeCumulant (L : StationaryErgodicLozengeLaw)
    (m : ℕ) (e : Fin m → SosBulkEdge) : ℝ := by
  classical
  exact if m = 0 then 0 else
    ∑ π ∈ (Finset.univ : Finset (Finset (Finset (Fin m)))).filter
        IsSosBulkEdgeSetPartition,
      ((-1 : ℝ) ^ (π.card - 1) * (Nat.factorial (π.card - 1) : ℝ)) *
        ∏ B ∈ π, sosBulkEdgeBlockMoment L e B

/-- Diameter of the tuple of edge anchors in the source's Euclidean metric,
§5.5.1 [`sec:bulk-sources`]. -/
noncomputable def sosBulkEdgeTupleDiameter {m : ℕ}
    (e : Fin m → SosBulkEdge) : ℝ := by
  classical
  by_cases hm : m = 0
  · exact 0
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
      ⟨(⟨0, hmpos⟩, ⟨0, hmpos⟩), Finset.mem_univ _⟩
    exact (Finset.univ : Finset (Fin m × Fin m)).sup' hne fun ij =>
      Real.sqrt
        ((((e ij.1).1.1 - (e ij.2).1.1 : ℤ) : ℝ) ^ 2 +
         (((e ij.1).1.2 - (e ij.2).1.2 : ℤ) : ℝ) ^ 2)

/-- The bulk SOS edge-cumulant output of coefficient-RG: the source
coefficients are the actual law cumulants, are translation covariant, and
obey the one-source and response bounds of `eq:bulk-response-decay`
(eq. (5.39) [`eq:bulk-response-decay`]). This local carrier keeps the SOS interface independent of
the generic coefficient-RG modules. -/
structure SosBulkSourceResponseData (L : StationaryErgodicLozengeLaw) where
  coefficient : ∀ m : ℕ, (Fin m → SosBulkEdge) → ℂ
  cumulant_eq : ∀ (m : ℕ) (_hm : 1 ≤ m) (e : Fin m → SosBulkEdge),
    Complex.ofReal (sosBulkEdgeCumulant L m e) = coefficient m e
  translation_covariant : ∀ (m : ℕ) (e : Fin m → SosBulkEdge) (d : HexCoord),
    coefficient m (fun i => ((e i).1 + d, (e i).2)) = coefficient m e
  C : ℝ
  C_pos : 0 < C
  s₀ : ℝ
  s₀_pos : 0 < s₀
  one_source_bound : ∀ e : SosBulkEdge, ‖coefficient 1 (fun _ => e)‖ ≤ C
  response_decay : ∀ (m : ℕ), 2 ≤ m → ∀ e : Fin m → SosBulkEdge,
    ‖coefficient m e‖ ≤ (Nat.factorial m : ℝ) * C ^ m *
      (1 + s₀ * sosBulkEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ))
  pair_response_decay : ∀ e : Fin 2 → SosBulkEdge,
    ‖coefficient 2 e‖ ≤ C *
      (1 + s₀ * sosBulkEdgeTupleDiameter e) ^ (-(3 / 2 : ℝ))

/-- The coefficient-RG conclusions used for the SOS family, with its
β-dependent torus threshold. Part (i) includes the SOS edge-cumulant
coefficients and bulk-response decay; part (ii) supplies the matched
diagonal covariance/GFF parameters. The first conjunct retains the SOS
scale availability threshold `N = N(β,K)` instead of requiring one fixed
torus collection for a whole β-tail. The last conjunct is conclusion (iii),
specialized to the actual SOS witness family. -/
def SosCoefficientRgApplicationStatement : Prop :=
  ∀ (hInput : HoneycombTorusParitySignInput), SosRgInputConclusion hInput →
  (∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        (∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
          ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
          Nonempty (SosEnlargedCoefficientScales n Θ₁ Θ₂ β)) ∧
        ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ K →
          ∃ L : StationaryErgodicLozengeLaw,
            HmsosMixingLozengeLaw L ∧
            SosDiagonalReferenceLimit β θ₁ θ₂ L ∧
            Nonempty (SosBulkSourceResponseData L) ∧
            (∀ i : Fin 3,
              lozengeOrientationDensity L i = physicalFaceDensities θ₁ θ₂ i) ∧
            ∃ (aStar : ℝ)
              (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
              HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw L)
                aStar AD Ld ∧
              HeightCovarianceLimitStatement L aStar AD Ld ∧
              HmsosHasLocalSobolevGffLimit (hmsosDiagonalHeightLaw L)
                (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|)) Ld 1) ∧
    SosInteractingWitnessTailStatement

/-- Theorem 6.2 [`thm:sos-gff-complete`], §6.4 [`sec:sos-physical-limit`]. This is the exact
physical-triple output: local convergence and uniqueness along every
admissible winding sequence, the finite-volume displacement tail, its
limiting tail, and all positive displacement moments. The compact-slope
constants are quantified before the slopes. -/
def SosPhysicalJointStatement : Prop :=
  ∃ C c cstar c' : ℝ, 0 < C ∧ 0 < c ∧ 0 < cstar ∧ 0 < c' ∧
  ∃ Cp : ℝ → ℝ, (∀ p : ℝ, 0 < p → 0 < Cp p) ∧
  ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ n Θ₁ Θ₂ : ℕ → ℕ+,
        HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
        (∀ᶠ k : ℕ in atTop,
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ cstar * (n k : ℕ) →
            sosPhysicalTripleMeasure β (n k) (Θ₁ k) (Θ₂ k)
              (sosK3DisplacementTailEvent 0 r) ≤
              ENNReal.ofReal (sosK3DisplacementTailBound β C c r)) ∧
        ∃ μ : ProbabilityMeasure SosPhysicalTriple,
          SosPhysicalTripleLocalLimit β θ₁ θ₂ μ ∧
          (∀ ν : ProbabilityMeasure SosPhysicalTriple,
            SosPhysicalTripleLocalLimit β θ₁ θ₂ ν → ν = μ) ∧
          (∀ r : ℕ, 1 ≤ r →
            (μ : Measure SosPhysicalTriple) (sosK3DisplacementTailEvent 0 r) ≤
              ENNReal.ofReal (sosK3DisplacementTailBound β C c r)) ∧
          ∀ p : ℝ, 0 < p →
            Integrable (fun a => (sosK3DisplacementMagnitude a 0 : ℝ) ^ p)
              (μ : Measure SosPhysicalTriple) ∧
            (∫ a, (sosK3DisplacementMagnitude a 0 : ℝ) ^ p
              ∂(μ : Measure SosPhysicalTriple)) ≤
              Cp p * Real.exp (-c' * β ^ ((2 : ℝ) / 5))

/-- The two almost-sure sorting equations in the proof of Theorem 6.2 [`thm:sos-gff-complete`],
§6.4 [`sec:sos-physical-limit`], for the actual common-rooted physical triple. -/
def SosSortingIdentitiesStatement : Prop :=
  ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ μ : ProbabilityMeasure SosPhysicalTriple,
          SosPhysicalTripleLocalLimit β θ₁ θ₂ μ →
          (∀ᵐ p ∂(μ : Measure SosPhysicalTriple),
            physicalSosT1Height (p 1) = p 2 ∧
            physicalSosT2Height (p 0) = p 1)

/-- The physical-height conclusion of the proof of Theorem 6.2 [`thm:sos-gff-complete`], §6.4 [`sec:sos-physical-limit`], at the common-rooted triple and the matched diagonal-GFF
parameters. The hypotheses below are the source outputs named in that step;
the proof of the transfer itself remains the source step's content. -/
def SosGffTransferStatement : Prop :=
  ∀ β θ₁ θ₂ : ℝ, 0 < β → 0 < θ₁ → 0 < θ₂ →
    ∀ L : StationaryErgodicLozengeLaw,
      HmsosMixingLozengeLaw L →
      SosDiagonalReferenceLimit β θ₁ θ₂ L →
      ∀ (aStar : ℝ) (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
        HmsosDiagonalCovarianceParameters (hmsosDiagonalHeightLaw L) aStar AD Ld →
        HmsosHasLocalSobolevGffLimit (hmsosDiagonalHeightLaw L)
          (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|)) Ld 1 →
        ∀ μ : ProbabilityMeasure SosPhysicalTriple,
          SosPhysicalTripleLocalLimit β θ₁ θ₂ μ →
          (∀ᵐ p ∂(μ : Measure SosPhysicalTriple),
            physicalSosT1Height (p 1) = p 2 ∧
            physicalSosT2Height (p 0) = p 1) →
          Integrable
              (fun p => (sosK3DisplacementMagnitude p 0 : ℝ) ^ (2 : ℝ))
              (μ : Measure SosPhysicalTriple) →
          (∀ x : ℤ × ℤ,
            Integrable (fun (h : ℤ × ℤ → ℤ) => (h x : ℝ))
              ((μ.map sosPhysicalSelfRoot : ProbabilityMeasure (ℤ × ℤ → ℤ)) :
                Measure (ℤ × ℤ → ℤ))) ∧
          HmsosHasLocalSobolevGffLimit (μ.map sosPhysicalSelfRoot)
            (Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|) /
              lozengeOrientationDensity L 2)
            ((hmsosPhysicalCoordinateEquiv L).symm.trans Ld) 2

/-- The SOS specialization of `HmsosPhysicalHeightTransferStatement`, a form of
Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`], with weaker Sobolev
thresholds and an additional mixing hypothesis. Heights have the same `HexCoord → ℤ` carrier in the SOS
and HMSOS instances, so the model-generic transfer criterion is the same Lean statement.
reference marginal and displacement hypotheses; those are outputs to
derive from Theorem 6.2 [`thm:sos-gff-complete`] and reconstruction, not additional
source assumptions of this proposition. -/
abbrev SosPhysicalHeightTransferStatement := HmsosPhysicalHeightTransferStatement

/-- Proposed K3 source-input bundle for closing the proof of Theorem 6.2 [`thm:sos-gff-complete`] from the physical application and source-step inputs. -/
def SosTheoremConditionalBoundary : Prop :=
  SosCoefficientRgApplicationStatement ∧ SosPhysicalJointStatement ∧
    SosComponentTailStatement ∧ SosPhysicalHeightTransferStatement ∧
    HoneycombTorusParitySignInput ∧ WeightedBulkLocalStatisticsInput

/-- The physical-joint statement supplies stationarity and the second
displacement moment for every local-limit representative once its
temperature threshold is met. This is the part of
Theorem 6.2 [`thm:sos-gff-complete`] already needed by the physical-height-transfer
step (§6.4 [`sec:sos-physical-limit`]). -/
theorem sosPhysicalJoint_stationarity_and_secondMoment
    (hJoint : SosPhysicalJointStatement) (θ₁ θ₂ : ℝ)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ μ : ProbabilityMeasure SosPhysicalTriple,
        SosPhysicalTripleLocalLimit β θ₁ θ₂ μ →
        (∀ v : HexCoord, MeasurePreserving (sosPhysicalTripleShift v)
          (μ : Measure SosPhysicalTriple) (μ : Measure SosPhysicalTriple)) ∧
        Integrable
          (fun p => (sosK3DisplacementMagnitude p 0 : ℝ) ^ (2 : ℝ))
          (μ : Measure SosPhysicalTriple) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hJointSlopes⟩ := hJoint
  obtain ⟨β₀, hβ₀, hJointAtBeta⟩ := hJointSlopes θ₁ θ₂ hθ₁ hθ₂
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβlarge μ hlocal
  have hβ : 0 < β := hβ₀.trans_le hβlarge
  obtain ⟨n, Θ₁, Θ₂, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨_, μ₀, hlocal₀, hunique, _, hMoments⟩ :=
    hJointAtBeta β hβlarge n Θ₁ Θ₂ hw
  have hEq : μ = μ₀ := hunique μ hlocal
  subst μ
  refine ⟨?_, (hMoments 2 (by norm_num)).1⟩
  intro v
  exact sosPhysicalTripleLocalLimit_stationary β θ₁ θ₂ hβ n Θ₁ Θ₂ hw μ₀ hlocal₀ v

/-! The physical law is normalized by an energy with its deterministic
volume minimum removed. Multiplication of all atom weights by the common
factor cancels against the partition function, as in the HMSOS law bridge. -/
theorem physicalSosLaw_eq_sosLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    physicalSosLaw β n Θ₁ Θ₂ = TiltedIsing.sosLaw β n Θ₁ Θ₂ := by
  let b : ℝ := ((n : ℕ) : ℝ) * (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ))
  let c : ENNReal := ENNReal.ofReal (Real.exp (β * b))
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hw (H : ℤ × ℤ → ℤ) :
      ENNReal.ofReal (Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂ H : ℝ))) =
        c * ENNReal.ofReal (Real.exp (-β * (TiltedIsing.sosEnergy n H : ℝ))) := by
    have he := physicalHmsosExcessEnergy_add_base n Θ₁ Θ₂ H
    have he' : (physicalHmsosExcessEnergy n Θ₁ Θ₂ H : ℝ) =
        (TiltedIsing.sosEnergy n H : ℝ) - b := by
      dsimp [b]
      exact_mod_cast (eq_sub_iff_add_eq.mpr he)
    rw [he', show -β * ((TiltedIsing.sosEnergy n H : ℝ) - b) =
      β * b + -β * (TiltedIsing.sosEnergy n H : ℝ) by ring, Real.exp_add]
    exact ENNReal.ofReal_mul (Real.exp_nonneg _)
  unfold physicalSosLaw TiltedIsing.sosLaw TiltedIsing.gibbsLaw
  simp_rw [hw, ENNReal.tsum_mul_left]
  ext A hA
  simp only [Measure.smul_apply, Measure.sum_apply _ hA, smul_eq_mul]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_inv (Or.inl hc) (Or.inl hct), ← mul_assoc, mul_comm _ c,
    ← mul_assoc, ENNReal.mul_inv_cancel hc hct, one_mul]

/-- A physical-triple limit yields the frozen local-cylinder convergence
after self-rooting and identifying each finite-volume Gibbs law. -/
theorem sosPhysicalRootedLocalLimit_convergesLocally
    (β θ₁ θ₂ : ℝ) (hβ : 0 < β) (Θ : ℕ+ → ℕ+ × ℕ+)
    (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ)
    (μ : ProbabilityMeasure SosPhysicalTriple)
    (hlocal : SosPhysicalTripleLocalLimit β θ₁ θ₂ μ) :
    TiltedIsing.ConvergesLocally
      (fun n => TiltedIsing.sosLaw β n (Θ n).1 (Θ n).2)
      (μ.map sosPhysicalSelfRoot) := by
  classical
  have hs : Tendsto Nat.succPNat atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.succ_le_succ h)
      (fun a => ⟨(a : ℕ), by exact Nat.le_succ _⟩)
  have hw : HmsosWindingsConverge Nat.succPNat
      (fun k => (Θ (Nat.succPNat k)).1)
      (fun k => (Θ (Nat.succPNat k)).2) θ₁ θ₂ :=
    ⟨tendsto_PNat_val_atTop_atTop.comp hs, hΘ.1.comp hs, hΘ.2.comp hs⟩
  have hroot := sosPhysicalTripleLocalLimit_selfRoot β θ₁ θ₂ μ hlocal hβ
    Nat.succPNat (fun k => (Θ (Nat.succPNat k)).1)
      (fun k => (Θ (Nat.succPNat k)).2) hw
  intro A η
  let r : (ℤ × ℤ → ℤ) → ({z : ℤ × ℤ // z ∈ A} → ℤ) := A.restrict
  have hr : Measurable r := by
    dsimp [r]
    fun_prop
  have heq : r ⁻¹' {r η} = {h | ∀ x ∈ A, h x = η x} := by
    ext h
    change r h = r η ↔ _
    exact ⟨fun he x hx => congrFun he ⟨x, hx⟩,
      fun he => funext fun x => he x x.2⟩
  have hclopen : IsClopen ({r η} : Set ({z : ℤ × ℤ // z ∈ A} → ℤ)) :=
    isClopen_discrete _
  have hlimit := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (hroot A) (E := {r η}) (by rw [hclopen.frontier_eq, measure_empty])
  have hmap (p : ProbabilityMeasure (ℤ × ℤ → ℤ)) :
      (p.map r : Measure _) {r η} =
        (p : Measure (ℤ × ℤ → ℤ)) {h | ∀ x ∈ A, h x = η x} := by
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hr hclopen.1.measurableSet, heq]
  change Tendsto
    (fun k => ((sosPhysicalRootedLaw β hβ (Nat.succPNat k)
      (Θ (Nat.succPNat k)).1 (Θ (Nat.succPNat k)).2).map r : Measure _) {r η})
    atTop
    (𝓝 (((μ.map sosPhysicalSelfRoot : ProbabilityMeasure (ℤ × ℤ → ℤ)).map r :
      Measure _) {r η})) at hlimit
  simp only [hmap] at hlimit
  have hlaw (k : ℕ) :
      (sosPhysicalRootedLaw β hβ (Nat.succPNat k)
        (Θ (Nat.succPNat k)).1 (Θ (Nat.succPNat k)).2 :
          Measure (ℤ × ℤ → ℤ)) =
        TiltedIsing.sosLaw β (Nat.succPNat k) (Θ (Nat.succPNat k)).1
          (Θ (Nat.succPNat k)).2 := by
    exact physicalSosLaw_eq_sosLaw β _ _ _
  simp_rw [hlaw] at hlimit
  have hindex : Tendsto (fun n : ℕ+ => (n : ℕ) - 1) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.sub_le_sub_right h 1)
      (fun a => ⟨Nat.succPNat a, by simp⟩)
  refine (hlimit.comp hindex).congr (fun n => ?_)
  have hn : Nat.succPNat ((n : ℕ) - 1) = n := by
    apply Subtype.ext
    exact Nat.sub_add_cancel n.property
  rw [Function.comp_apply, hn]

end
end TiltedIsing.Impl.Transfer
end
