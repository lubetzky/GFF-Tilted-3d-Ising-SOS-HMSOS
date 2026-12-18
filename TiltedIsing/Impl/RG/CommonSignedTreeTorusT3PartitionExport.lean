-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
public import TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
import all TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import Mathlib.Tactic

/-! # The physical finite-source comparison consumed by the canonical and sector laws -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer UnitAddTorus
open scoped Classical

variable {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ}
variable (hβ : β ∈ F.betaRange) (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
variable (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ) (Δ : ℂ)
variable (S : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → ℂ)
variable (R C : Finset CoefficientRgEdge → ℝ) (N : Finset CoefficientRgEdge → ℕ) (H : ℝ)

/-- The T3 export on the physical partition function at the matched member.
The same dispersion, vacuum scalar, response and radii enter both 
consumers. The estimate keeps its absolute form at singular twists. -/
@[expose] def PhysicalT3SourceAt : Prop :=
  ∀ (E : Finset CoefficientRgEdge) (T : RGTorusShape) (hT : T ∈ F.tori),
    rgTorusShapeNorm T ≤ H → max (N ∅) (N E) ≤ (T.scale : ℕ) →
    ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ R E →
    ∀ (y : Fin 3 → ℂ) (hy : y 0 = 1), (∀ i, ‖y i‖ = 1) →
      ‖rgBerezin F β hβ ξ hξ T hT w y hy (torusFirstStepProjectSources T E A) -
        Complex.exp (S E A) * rgBerezin F β hβ ξ hξ T hT w y hy (fun _ => 0)‖ ≤
        C E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) * hmsosCanonicalSourceNormalization T D Δ

/-- The four-character canonical comparison takes the T3 export and a
positive canonical normalization at the same dispersion and scalar. -/
theorem physicalT3_canonical_of_source
    (hs : PhysicalT3SourceAt hβ hξ w D Δ S R C N H)
    (T : RGTorusShape) (hT : T ∈ F.tori) (hshape : rgTorusShapeNorm T ≤ H)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (ha : ‖A‖ ≤ R E)
    {c : ℝ} (hc : 0 < c) (hn : max (N ∅) (N E) ≤ (T.scale : ℕ))
    (hz : c * hmsosCanonicalSourceNormalization T D Δ ≤
      ∑' M : RGTorusPerfectEdgeMatching T,
        interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M) :
    ‖coefficientRgCanonicalSourceMgf F hβ hξ T hT w hne E A - Complex.exp (S E A)‖ ≤
      (4 * C E / c) * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) :=
  hmsosCanonicalSourceComparison_of_twisted F hβ hξ T hT w hne hi D Δ E A _
    hn hc (fun _ => hz) (fun _ => hs E T hT hshape hn A ha)

/-- Circle extraction on a general admissible slice. The injective-neighbour
condition supplies the geometry used in the HMSOS specialization of the
same extraction, at every attainable count vector. -/
theorem physicalT3_sectorMass_of_source
    (hs : PhysicalT3SourceAt hβ hξ w D Δ S R C N H)
    (T : RGTorusShape) (hT : T ∈ F.tori) (hshape : rgTorusShapeNorm T ≤ H)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (E : Finset CoefficientRgEdge) (hn : max (N ∅) (N E) ≤ (T.scale : ℕ))
    (A : CoefficientRgFiniteSource E) (ha : ‖A‖ ≤ R E) (counts : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts) :
    hmsosTunedSectorPartition hβ hξ hT w counts *
      ‖coefficientRgPMFSourceMgf (coefficientRgSectorLaw F hβ hξ T hT counts hk) E A -
        Complex.exp (S E A)‖ ≤
      C E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) * hmsosCanonicalSourceNormalization T D Δ := by
  classical
  letI : Fintype (RGTorusPerfectEdgeMatching T) := centralSectorMatchingFintype T
  let s := Complex.exp (S E A)
  have hphase : ∀ x,
      ‖hmsosTunedEdgePhasePartition hβ hξ hT w (torusFirstStepProjectSources T E A) x -
        s * hmsosTunedEdgePhasePartition hβ hξ hT w (fun _ => 0) x‖ ≤
      C E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) * hmsosCanonicalSourceNormalization T D Δ := by
    apply hmsosTunedEdgePhaseComparison_of_berezin hβ hξ hT w _ _
      (matchingFintype := Fintype.ofFinite _) _ (hs E T hT hshape hn A ha)
    intro y hy B
    convert hmsosCanonicalBerezin_eq_sourceMatchingSum F β hβ ξ hξ T hT w y hy B using 2
    ext M
    simp only [Finset.mem_univ]
  obtain ⟨L, rfl⟩ := hk
  let q := rgTorusPerfectMatchingOrientationCounts L
  have hc := fourierCoeff_sub_mul_le
    (show Continuous (hmsosTunedEdgePhasePartition hβ hξ hT w (torusFirstStepProjectSources T E A))
      from continuous_exactSectorCircleSum _ _)
    (show Continuous (hmsosTunedEdgePhasePartition hβ hξ hT w (fun _ => 0))
      from continuous_exactSectorCircleSum _ _) (hmsosMatchingCountFrequency L) s hphase
  rw [hmsosTunedEdgePhasePartition, hmsosTunedEdgePhasePartition,
    signedCircleSum_extract hi _ countFrequency_eq_iff,
    signedCircleSum_extract hi _ countFrequency_eq_iff,
    ← tunedSectorPartition_mul_sourceMgf hβ hξ hT w _ ⟨L, rfl⟩ E A] at hc
  have hzero : (∑ M : RGTorusPerfectEdgeMatching T,
      if rgTorusPerfectMatchingOrientationCounts M = q then
        ((coefficientRgCanonicalWeight F hβ hξ T hT w M).toReal : ℂ) *
          Complex.exp (∑ _e ∈ M.1, (0 : ℂ)) else 0) =
      (hmsosTunedSectorPartition hβ hξ hT w q : ℂ) := by
    simp only [hmsosTunedSectorPartition, Complex.ofReal_sum, Finset.sum_const_zero,
      Complex.exp_zero, mul_one]
    congr 1
    funext M
    split_ifs <;> simp
  rw [hzero] at hc
  let Z := hmsosTunedSectorPartition hβ hξ hT w q
  let mgf := coefficientRgPMFSourceMgf (coefficientRgSectorLaw F hβ hξ T hT q ⟨L, rfl⟩) E A
  let σ := rgBerezinMatchingSign L
  change ‖σ * ((Z : ℂ) * mgf) - s * (σ * (Z : ℂ))‖ ≤ _ at hc
  have hσ : ‖σ‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (rgBerezinMatchingPermutation L)) with h | h <;>
      norm_num [σ, rgBerezinMatchingSign, h]
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun M _ => by split_ifs <;> positivity
  rw [show σ * ((Z : ℂ) * mgf) - s * (σ * (Z : ℂ)) =
      σ * ((Z : ℂ) * (mgf - s)) by ring, norm_mul, norm_mul (Z : ℂ), hσ, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hZ] at hc
  exact hc

/-- A tuned lower bound at the same physical normalization gives the sector
MGF comparison with constant `C E / b`. -/
theorem physicalT3_sector_of_source
    (hs : PhysicalT3SourceAt hβ hξ w D Δ S R C N H)
    (T : RGTorusShape) (hT : T ∈ F.tori) (hshape : rgTorusShapeNorm T ≤ H)
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (E : Finset CoefficientRgEdge) (hn : max (N ∅) (N E) ≤ (T.scale : ℕ))
    (A : CoefficientRgFiniteSource E) (ha : ‖A‖ ≤ R E) (counts : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts)
    {b : ℝ} (hb : 0 < b)
    (hden : b * hmsosCanonicalSourceNormalization T D Δ ≤
      hmsosTunedSectorPartition hβ hξ hT w counts) :
    ‖coefficientRgPMFSourceMgf (coefficientRgSectorLaw F hβ hξ T hT counts hk) E A -
        Complex.exp (S E A)‖ ≤
      (C E / b) * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) := by
  let M := hmsosCanonicalSourceNormalization T D Δ
  let Z := hmsosTunedSectorPartition hβ hξ hT w counts
  let error := ‖coefficientRgPMFSourceMgf (coefficientRgSectorLaw F hβ hξ T hT counts hk) E A -
    Complex.exp (S E A)‖
  let x := (T.scale : ℝ) ^ (-(1 / 2) : ℝ)
  have hM : 0 < M := by
    unfold M hmsosCanonicalSourceNormalization
    exact Real.exp_pos _
  have hmass : Z * error ≤ C E * x * M :=
    physicalT3_sectorMass_of_source hβ hξ w D Δ S R C N H hs T hT hshape hi E hn A ha counts hk
  change error ≤ (C E / b) * x
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  apply (mul_le_mul_iff_left₀ hM).mp
  calc
    (error * b) * M = (b * M) * error := by ring
    _ ≤ Z * error := mul_le_mul_of_nonneg_right hden (norm_nonneg _)
    _ ≤ (C E * x) * M := hmass

end TiltedIsing.Impl.RG.Packet3
