-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalPressure
public import TiltedIsing.Impl.Sector.FreeCentralSectorStatements
public import TiltedIsing.External.KSWTheorem1
public import TiltedIsing.Impl.Sector.FreeCentralSectorSignedGrid
public import TiltedIsing.Impl.RG.ExactSectorFourier
public import TiltedIsing.Impl.RG.TorusFirstStepFixedRootOutput
public import TiltedIsing.Impl.RG.OverlappingWitnessBerezinMatching
import TiltedIsing.Impl.RG.CoefficientRgSectorUniformLogWeights
import TiltedIsing.Impl.RG.CoefficientRgSectorCommonLimit
import all TiltedIsing.Impl.RG.CoefficientRgStatementsTorusHeight
import TiltedIsing.Impl.RG.HmsosLeafCompactWeights
import TiltedIsing.Impl.Transfer.HmsosCanonicalPressureFinite
import TiltedIsing.Impl.Sector.KSWCentralSector
import TiltedIsing.Impl.Sector.FreeCentralSectorPartition
import TiltedIsing.Impl.Sector.FreeCentralSectorMatchingSigns
import TiltedIsing.Impl.Sector.FreeCentralSectorWindingParity
import TiltedIsing.Impl.Dimers.TorusPressureLogTruncation
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Thickening

/-! # The interacting central sector from the tuned partition comparisons -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open Filter Set Topology MeasureTheory UnitAddTorus
open scoped BigOperators Classical

noncomputable section

local instance centralSectorMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

local instance centralSectorCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance centralSectorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The positive part of the native canonical partition with the prescribed
orientation counts (the proof of Proposition 5.42 [`prop:interacting-central-sector`]). -/
def hmsosTunedSectorPartition {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape} (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (counts : Fin 3 → ℕ) : ℝ :=
  ∑ M : RGTorusPerfectEdgeMatching T, if rgTorusPerfectMatchingOrientationCounts M = counts
    then (coefficientRgCanonicalWeight F hb hξ T hT w M).toReal else 0

/-- The density-matched free sector sum in the free theorem's gauge `a = 1`.
The interacting density indexes orientations in the reverse order
(the proof of Proposition 5.42 [`prop:interacting-central-sector`]). -/
def hmsosTunedFreeSectorPartition (ρ : OpenDensitySimplex) (T : RGTorusShape)
    (counts : Fin 3 → ℕ) : ℝ :=
  ∑ M : RGTorusPerfectEdgeMatching T, if rgTorusPerfectMatchingOrientationCounts M = counts
    then freeSectorMatchingWeight (openDensitySimplexReverse ρ) M else 0

/-- The two integer Fourier frequencies of a matching on the boundary-character torus. -/
def hmsosMatchingWindingFrequency {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T) :
    Fin 2 → ℤ :=
  ![(freeSectorMatchingWinding M).1, (freeSectorMatchingWinding M).2]

/-- The signed character partition of the canonical matching sum
(the proof of Proposition 5.42 [`prop:interacting-central-sector`]), expressed in boundary-character coordinates.
The optional matching multiplier is the source insertion. -/
def hmsosTunedSignedCharacterPartition {F : RGAdmissible (ℝ × ℝ)} {β : ℝ}
    (hb : β ∈ F.betaRange) {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape}
    (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (insertion : RGTorusPerfectEdgeMatching T → ℂ) :
    UnitAddTorus (Fin 2) → ℂ :=
  exactSectorCircleSum (fun M => rgBerezinMatchingSign M *
    ((coefficientRgCanonicalWeight F hb hξ T hT w M).toReal * insertion M)) hmsosMatchingWindingFrequency

/-- The free twisted determinant on the same two boundary circles
(the proof of Proposition 5.42 [`prop:interacting-central-sector`]), with its weights divided by the native weight `a`.
The bulk factor in the comparison restores this factor per cell. -/
def hmsosTunedFreeCharacterDet (ρ : OpenDensitySimplex) (T : RGTorusShape)
    (x : UnitAddTorus (Fin 2)) : ℂ :=
  ∏ z ∈ freeSectorCharacterGrid T (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1)),
    freeSectorWeightedGridSymbol (fun i => (freeWeights (openDensitySimplexReverse ρ) i : ℂ)) z

private theorem windingFrequency_eq_iff {T : RGTorusShape} (L M : RGTorusPerfectEdgeMatching T) :
    hmsosMatchingWindingFrequency L = hmsosMatchingWindingFrequency M ↔
      rgTorusPerfectMatchingOrientationCounts L = rgTorusPerfectMatchingOrientationCounts M := by
  constructor
  · intro h
    have hwind : freeSectorMatchingWinding L = freeSectorMatchingWinding M :=
      Prod.ext (congrFun h 0) (congrFun h 1)
    have hdisp := (freeSectorMatchingWinding_displacement L).trans
      (hwind ▸ (freeSectorMatchingWinding_displacement M).symm)
    have h₀ : rgTorusPerfectMatchingOrientationCounts L 0 =
        rgTorusPerfectMatchingOrientationCounts M 0 := by
      have h := congrArg Prod.snd hdisp
      simp only [freeSectorDisplacement, neg_inj] at h
      exact_mod_cast h
    have h₁ : rgTorusPerfectMatchingOrientationCounts L 1 =
        rgTorusPerfectMatchingOrientationCounts M 1 := by
      have h := congrArg Prod.fst hdisp
      dsimp only [freeSectorDisplacement] at h
      exact_mod_cast h
    have hsum := (freeSectorCounts_sum L).trans (freeSectorCounts_sum M).symm
    rw [Fin.sum_univ_three, Fin.sum_univ_three, h₀, h₁] at hsum
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · change rgTorusPerfectMatchingOrientationCounts L 2 =
        rgTorusPerfectMatchingOrientationCounts M 2
      omega
  · intro h
    have hw := (freeSectorMatchingWinding_spec L).symm.trans
      ((congrArg (freeSectorHomology T) h).trans (freeSectorMatchingWinding_spec M))
    have h₁ : (freeSectorMatchingWinding L).1 = (freeSectorMatchingWinding M).1 := by
      have h := congrArg Prod.fst hw
      dsimp only [realHex] at h
      exact_mod_cast h
    have h₂ : (freeSectorMatchingWinding L).2 = (freeSectorMatchingWinding M).2 := by
      have h := congrArg Prod.snd hw
      dsimp only [realHex] at h
      exact_mod_cast h
    simp only [hmsosMatchingWindingFrequency, h₁, h₂]

private theorem freeDet_eq_signedCircleSum (ρ : OpenDensitySimplex) (T : RGTorusShape) :
    hmsosTunedFreeCharacterDet ρ T =
      exactSectorCircleSum (fun M : RGTorusPerfectEdgeMatching T => rgBerezinMatchingSign M *
        (freeSectorMatchingWeight (openDensitySimplexReverse ρ) M : ℂ)) hmsosMatchingWindingFrequency := by
  funext x
  unfold hmsosTunedFreeCharacterDet exactSectorCircleSum
  rw [freeSectorGridProduct_eq_signedMatchingSum T _ (by rfl)]
  apply Finset.sum_congr rfl
  intro M _
  rw [← Complex.ofReal_prod, mul_assoc]
  congr 1
  rw [show (∏ e ∈ M.1, freeWeights (openDensitySimplexReverse ρ) e.2.rev) =
    freeSectorMatchingWeight (openDensitySimplexReverse ρ) M from rfl]
  congr 1
  simp [freeSectorWindingCharacter, mFourier, Fin.prod_univ_two, hmsosMatchingWindingFrequency,
    AddCircle.toCircle_zsmul, Circle.coe_mul]

private theorem signedCircleSum_extract {T : RGTorusShape}
    (hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v))
    (frequency : RGTorusPerfectEdgeMatching T → Fin 2 → ℤ)
    (hf : ∀ L M, frequency L = frequency M ↔
      rgTorusPerfectMatchingOrientationCounts L = rgTorusPerfectMatchingOrientationCounts M)
    (L : RGTorusPerfectEdgeMatching T) (a : RGTorusPerfectEdgeMatching T → ℂ) :
    mFourierCoeff (exactSectorCircleSum (fun M => rgBerezinMatchingSign M * a M)
      frequency) (frequency L) =
      rgBerezinMatchingSign L * ∑ M : RGTorusPerfectEdgeMatching T,
        if rgTorusPerfectMatchingOrientationCounts M = rgTorusPerfectMatchingOrientationCounts L
        then a M else 0 := by
  rw [exactSector_circleSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M _
  by_cases h : rgTorusPerfectMatchingOrientationCounts M = rgTorusPerfectMatchingOrientationCounts L
  · have hw := (windingFrequency_eq_iff M L).mpr h
    have h₁ : (freeSectorMatchingWinding M).1 = (freeSectorMatchingWinding L).1 :=
      congrFun hw 0
    have h₂ : (freeSectorMatchingWinding M).2 = (freeSectorMatchingWinding L).2 :=
      congrFun hw 1
    have hs := freeSectorMatchingSign_eq_of_evenWinding hi M L (by simp [h₁]) (by simp [h₂])
    simp only [ite_eq_left ((hf M L).mpr h).symm, ite_eq_left h, hs]
  · have hw : frequency L ≠ frequency M := fun he => h ((hf M L).mp he.symm)
    simp only [ite_eq_right hw, ite_eq_right h, mul_zero]

private theorem continuous_exactSectorCircleSum {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (m : ι → Fin 2 → ℤ) : Continuous (exactSectorCircleSum a m) := by
  unfold exactSectorCircleSum
  fun_prop

private theorem fourierCoeff_sub_mul_le {f g : UnitAddTorus (Fin 2) → ℂ}
    (hf : Continuous f) (hg : Continuous g) (k : Fin 2 → ℤ) (s : ℂ) {ε : ℝ}
    (h : ∀ x, ‖f x - s * g x‖ ≤ ε) :
    ‖mFourierCoeff f k - s * mFourierCoeff g k‖ ≤ ε := by
  have heq : mFourierCoeff f k - s * mFourierCoeff g k =
      ∫ x, mFourier (-k) x * (f x - s * g x) := by
    simp only [mFourierCoeff, smul_eq_mul, mul_sub, ← integral_const_mul]
    rw [integral_sub]
    · congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring
    · exact ((mFourier (-k)).continuous.mul hf).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((mFourier (-k)).continuous.mul (continuous_const.mul hg)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [heq]
  have hb (x : UnitAddTorus (Fin 2)) : ‖mFourier (-k) x * (f x - s * g x)‖ ≤ ε := by
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖f x - s * g x‖ := mul_le_mul_of_nonneg_right
        ((mFourier (-k)).norm_coe_le_norm x |>.trans_eq mFourier_norm) (norm_nonneg _)
      _ ≤ ε := by rw [one_mul]; exact h x
  have hμ : (volume : Measure (UnitAddTorus (Fin 2))).real univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  simpa only [hμ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := volume) (Eventually.of_forall hb)

/-- Statement — the proof of Proposition 5.42 [`prop:interacting-central-sector`]. At an attainable target count
vector on an admitted HMSOS torus, a uniform absolute error between the
two common-gauge character functions gives the positive sector lower
bound. The Haar coefficient may be taken in winding coordinates because
on this torus its fibers are exactly the orientation-count sectors.
The common permutation sign has norm one. -/
theorem hmsosTunedSectorPartition_lower_of_characterComparison
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {β : ℝ}
    (hb : β ∈ ((FH K hK).slice β).betaRange) {ξ : ℝ × ℝ}
    (hξ : ξ ∈ ((FH K hK).slice β).parameterRange)
    {T : RGTorusShape} (hT : T ∈ ((FH K hK).slice β).tori)
    (w : LiquidHoneycombWeights) (ρ : OpenDensitySimplex) (counts : Fin 3 → ℕ)
    (hk : ∃ L : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts L = counts)
    (s : ℂ) {ε : ℝ}
    (h : ∀ x, ‖hmsosTunedSignedCharacterPartition hb hξ hT w (fun _ => 1) x -
      s * hmsosTunedFreeCharacterDet ρ T x‖ ≤ ε) :
    ‖s‖ * hmsosTunedFreeSectorPartition ρ T counts - ε ≤
      hmsosTunedSectorPartition hb hξ hT w counts := by
  obtain ⟨L, rfl⟩ := hk
  have hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v) := by
    rw [hmsosRgShapePeriods_lattice T hT]
    exact quotientNeighbor_injective_positive _ _ _
  have hc := fourierCoeff_sub_mul_le
    (continuous_exactSectorCircleSum _ _)
    ((freeDet_eq_signedCircleSum ρ T).symm ▸ continuous_exactSectorCircleSum _ _)
    (hmsosMatchingWindingFrequency L) s h
  change ‖mFourierCoeff (hmsosTunedSignedCharacterPartition hb hξ hT w (fun _ => 1))
    (hmsosMatchingWindingFrequency L) - s * mFourierCoeff (hmsosTunedFreeCharacterDet ρ T)
      (hmsosMatchingWindingFrequency L)‖ ≤ ε at hc
  rw [hmsosTunedSignedCharacterPartition, freeDet_eq_signedCircleSum,
    signedCircleSum_extract hi _ windingFrequency_eq_iff,
    signedCircleSum_extract hi _ windingFrequency_eq_iff] at hc
  have cast_sum (a : RGTorusPerfectEdgeMatching T → ℝ) :
      (∑ M, if rgTorusPerfectMatchingOrientationCounts M = rgTorusPerfectMatchingOrientationCounts L
        then (a M : ℂ) else 0) =
      ((∑ M, if rgTorusPerfectMatchingOrientationCounts M = rgTorusPerfectMatchingOrientationCounts L
        then a M else 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro M _
    split_ifs <;> simp
  simp only [mul_one, cast_sum] at hc
  let z := hmsosTunedSectorPartition hb hξ hT w (rgTorusPerfectMatchingOrientationCounts L)
  let zf := hmsosTunedFreeSectorPartition ρ T (rgTorusPerfectMatchingOrientationCounts L)
  let σ := rgBerezinMatchingSign L
  change ‖σ * (z : ℂ) - s * (σ * (zf : ℂ))‖ ≤ ε at hc
  have hs : ‖σ‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (rgBerezinMatchingPermutation L)) with hs | hs <;>
      norm_num [σ, rgBerezinMatchingSign, hs]
  have hz : 0 ≤ z := Finset.sum_nonneg fun M _ => by
    split_ifs <;> positivity
  have hzf : 0 ≤ zf := Finset.sum_nonneg fun M _ => by
    split_ifs
    · exact (freeSectorMatchingWeight_pos _ M).le
    · exact le_rfl
  have heq : σ * (z : ℂ) - s * (σ * (zf : ℂ)) =
      σ * ((z : ℂ) - s * (zf : ℂ)) := by ring
  rw [heq, norm_mul, hs, one_mul] at hc
  have ht := norm_sub_norm_le (s * (zf : ℂ)) (z : ℂ)
  rw [norm_sub_rev, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hzf, Real.norm_of_nonneg hz] at ht
  exact sub_le_comm.mp (ht.trans hc)

/-- The two orientation-count frequencies used for the source marks (§5.5.2 [`sec:finite-volume-sources`]). -/
def hmsosMatchingCountFrequency {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T) :
    Fin 2 → ℤ :=
  ![(rgTorusPerfectMatchingOrientationCounts M 1 : ℤ),
    (rgTorusPerfectMatchingOrientationCounts M 2 : ℤ)]

private theorem countFrequency_eq_iff {T : RGTorusShape} (L M : RGTorusPerfectEdgeMatching T) :
    hmsosMatchingCountFrequency L = hmsosMatchingCountFrequency M ↔
      rgTorusPerfectMatchingOrientationCounts L = rgTorusPerfectMatchingOrientationCounts M := by
  constructor
  · intro h
    have h₁ : rgTorusPerfectMatchingOrientationCounts L 1 =
        rgTorusPerfectMatchingOrientationCounts M 1 := by
      have hh : (rgTorusPerfectMatchingOrientationCounts L 1 : ℤ) =
          (rgTorusPerfectMatchingOrientationCounts M 1 : ℤ) := congrFun h 0
      exact_mod_cast hh
    have h₂ : rgTorusPerfectMatchingOrientationCounts L 2 =
        rgTorusPerfectMatchingOrientationCounts M 2 := by
      have hh : (rgTorusPerfectMatchingOrientationCounts L 2 : ℤ) =
          (rgTorusPerfectMatchingOrientationCounts M 2 : ℤ) := congrFun h 1
      exact_mod_cast hh
    have hsum := (freeSectorCounts_sum L).trans (freeSectorCounts_sum M).symm
    rw [Fin.sum_univ_three, Fin.sum_univ_three, h₁, h₂] at hsum
    have h₀ : rgTorusPerfectMatchingOrientationCounts L 0 =
        rgTorusPerfectMatchingOrientationCounts M 0 := by omega
    funext i
    fin_cases i <;> assumption
  · intro h
    simp only [hmsosMatchingCountFrequency, h]

/-- The positive matching weights with their common determinant signs and
finite sources, on the two orientation phase circles of §5.5.2 [`sec:finite-volume-sources`].
Direction zero has phase one. -/
def hmsosTunedEdgePhasePartition {F : RGAdmissible (ℝ × ℝ)} {β : ℝ}
    (hb : β ∈ F.betaRange) {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape}
    (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (A : RGTorusEdgeOrbit T → ℂ) : UnitAddTorus (Fin 2) → ℂ :=
  exactSectorCircleSum (fun M => rgBerezinMatchingSign M *
    ((coefficientRgCanonicalWeight F hb hξ T hT w M).toReal *
      Complex.exp (∑ e ∈ M.1, A e))) hmsosMatchingCountFrequency

/-- The edge phases in the orientation-count circles with direction zero fixed (§5.5.2 [`sec:finite-volume-sources`]). -/
def hmsosTunedEdgePhases (x : UnitAddTorus (Fin 2)) : Fin 3 → ℂ :=
  ![1, fourier 1 (x 0), fourier 1 (x 1)]

private theorem fourier_countFrequency_eq_phaseProduct {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (x : UnitAddTorus (Fin 2)) :
    mFourier (hmsosMatchingCountFrequency M) x = ∏ e ∈ M.1, hmsosTunedEdgePhases x e.2 := by
  rw [← Finset.prod_fiberwise' M.1 (fun e : RGTorusEdgeOrbit T => e.2) (hmsosTunedEdgePhases x)]
  simp only [Finset.prod_const, Fin.prod_univ_three, mFourier, ContinuousMap.coe_mk,
    Fin.prod_univ_two]
  change fourier (rgTorusPerfectMatchingOrientationCounts M 1 : ℤ) (x 0) *
    fourier (rgTorusPerfectMatchingOrientationCounts M 2 : ℤ) (x 1) =
    (1 : ℂ) ^ rgTorusPerfectMatchingOrientationCounts M 0 *
      fourier 1 (x 0) ^ rgTorusPerfectMatchingOrientationCounts M 1 *
      fourier 1 (x 1) ^ rgTorusPerfectMatchingOrientationCounts M 2
  rw [exactSector_fourier_nat, exactSector_fourier_nat, one_pow, one_mul]

private theorem canonicalWeight_toComplex_eq
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape} (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (M : RGTorusPerfectEdgeMatching T) :
    ((coefficientRgCanonicalWeight F hb hξ T hT w M).toReal : ℂ) =
      (rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1 : ℂ) *
        ∏ e ∈ M.1, rgBerezinLiquidEdgeWeight w e.2 := by
  rw [coefficientRgCanonicalWeight, ENNReal.toReal_mul, ENNReal.toReal_prod, Complex.ofReal_mul,
    Complex.ofReal_prod, ENNReal.toReal_ofReal (F.torusWeight_positive β hb ξ hξ T hT M).le]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  generalize e.2 = i
  fin_cases i <;> simp [coefficientRgLiquidEdgeWeight, rgBerezinLiquidEdgeWeight,
    ENNReal.toReal_ofReal, w.a_pos.le, w.b_pos.le, w.c_pos.le]

/-- With the finite-source Berezin matching expansion of the proof of Theorem 5.39 [`thm:canonical-local-limit`],
an absolute comparison uniform over unit edge phases gives the same
comparison on the two circles used for the sector coefficient.
The phase pair is common to the source and zero-source evaluations. -/
theorem hmsosTunedEdgePhaseComparison_of_berezin
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape} (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (A : RGTorusEdgeOrbit T → ℂ) (s : ℂ) {ε : ℝ}
    {matchingFintype : Fintype (RGTorusPerfectEdgeMatching T)}
    (hexpand : ∀ (y : Fin 3 → ℂ) (hy : y 0 = 1) (B : RGTorusEdgeOrbit T → ℂ),
      rgBerezin F β hb ξ hξ T hT w y hy B =
        ∑ M ∈ @Finset.univ (RGTorusPerfectEdgeMatching T) matchingFintype,
          (rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M) *
            ((rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1 : ℂ) *
              Complex.exp (∑ e ∈ M.1, B e)))
    (h : ∀ (y : Fin 3 → ℂ) (hy : y 0 = 1), (∀ i, ‖y i‖ = 1) →
      ‖rgBerezin F β hb ξ hξ T hT w y hy A -
        s * rgBerezin F β hb ξ hξ T hT w y hy (fun _ => 0)‖ ≤ ε) :
    ∀ x, ‖hmsosTunedEdgePhasePartition hb hξ hT w A x -
      s * hmsosTunedEdgePhasePartition hb hξ hT w (fun _ => 0) x‖ ≤ ε := by
  intro x
  let y := hmsosTunedEdgePhases x
  have hy : y 0 = 1 := rfl
  have hyNorm (i : Fin 3) : ‖y i‖ = 1 := by
    fin_cases i
    · exact norm_one
    · exact Circle.norm_coe _
    · exact Circle.norm_coe _
  have hUniv : @Finset.univ (RGTorusPerfectEdgeMatching T) matchingFintype =
      @Finset.univ (RGTorusPerfectEdgeMatching T) (centralSectorMatchingFintype T) :=
    congrArg (@Finset.univ (RGTorusPerfectEdgeMatching T)) (Subsingleton.elim _ _)
  have hsum (B : RGTorusEdgeOrbit T → ℂ) :
      hmsosTunedEdgePhasePartition hb hξ hT w B x = rgBerezin F β hb ξ hξ T hT w y hy B := by
    rw [hexpand y hy B, hUniv]
    unfold hmsosTunedEdgePhasePartition exactSectorCircleSum
    apply Finset.sum_congr rfl
    intro M _
    dsimp only
    rw [canonicalWeight_toComplex_eq hb hξ hT w M, fourier_countFrequency_eq_phaseProduct,
      rgBerezinMatchingEdgeWeight]
    simp only [rgBerezinEdgeCoefficient, Finset.prod_mul_distrib]
    ring
  simpa only [hsum] using h y hy hyNorm

private theorem sourceOrbit_mem_iff_orientation {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) (e : CoefficientRgEdge) :
    rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e) ∈ M.1 ↔
      rgTorusPerfectMatchingOrientationAt M
        (quotientHex (rgPeriodLattice T.basis) (blackVertex e.1)) = e.2 := by
  let v := quotientHex (rgPeriodLattice T.basis) (blackVertex e.1)
  let f := rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e)
  let m := rgTorusPerfectMatchingIncidentEdge M v
  have hm := rgTorusPerfectMatchingIncidentEdge_mem M v
  have hmv : m.1.1 = v := rgTorusPerfectMatchingIncidentEdge_blackEndpoint M v rfl
  have hfv : f.1.1 = v := rfl
  have hdir : f.2 = e.2 := edgeOrientation_blackNeighbor _ _
  change f ∈ M.1 ↔ m.2 = e.2
  constructor
  · intro hf
    have hvf : v ∈ rgTorusEdgeOrbitSupport f := by simp [rgTorusEdgeOrbitSupport, hfv]
    by_contra hne
    have hmf : m ≠ f := fun he => hne ((congrArg Prod.snd he).trans hdir)
    exact (Finset.disjoint_left.mp (M.2.1 m hm.1 f hf hmf)) hm.2 hvf
  · intro h
    have hmf : m = f := Prod.ext (Subtype.ext (hmv.trans hfv.symm)) (h.trans hdir.symm)
    exact hmf ▸ hm.1

private theorem sum_projectedSources_eq {T : RGTorusShape} (M : RGTorusPerfectEdgeMatching T)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    (∑ e ∈ M.1, torusFirstStepProjectSources T E A e) =
      ∑ e : E, A e * (if rgTorusPerfectMatchingOrientationAt M
        (quotientHex (rgPeriodLattice T.basis) (blackVertex e.1.1)) = e.1.2
        then 1 else 0) := by
  unfold torusFirstStepProjectSources
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_ite_eq]
  simp only [sourceOrbit_mem_iff_orientation, mul_ite, mul_one, mul_zero]

private theorem tunedSectorPartition_mul_sourceMgf
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape} (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (counts : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) :
    (hmsosTunedSectorPartition hb hξ hT w counts : ℂ) *
        coefficientRgPMFSourceMgf (coefficientRgSectorLaw F hb hξ T hT counts hk) E A =
      ∑ M : RGTorusPerfectEdgeMatching T, if rgTorusPerfectMatchingOrientationCounts M = counts
        then (coefficientRgCanonicalWeight F hb hξ T hT w M).toReal *
          Complex.exp (∑ e ∈ M.1, torusFirstStepProjectSources T E A e)
        else 0 := by
  let weight := coefficientRgSectorWeight F hb hξ T hT counts
  let total := ∑ M : RGTorusPerfectEdgeMatching T, weight M
  let tilt := ∏ i : Fin 3, (ENNReal.ofReal (coefficientRgLiquidEdgeWeight w i)).toReal ^ counts i
  have hfinite (M) : weight M ≠ ⊤ := by
    unfold weight coefficientRgSectorWeight
    split_ifs <;> simp
  have htotal : 0 < total.toReal := by
    obtain ⟨L, hL⟩ := hk
    have hLpos : 0 < weight L := by
      simpa [weight, coefficientRgSectorWeight, hL] using
        ENNReal.ofReal_pos.mpr (F.torusWeight_positive β hb ξ hξ T hT L)
    apply ENNReal.toReal_pos
    · exact (hLpos.trans_le (Finset.single_le_sum (fun M _ => bot_le (a := weight M))
        (Finset.mem_univ L))).ne'
    · exact ENNReal.sum_ne_top.mpr fun M _ => hfinite M
  have hterm (M : RGTorusPerfectEdgeMatching T) :
      (if rgTorusPerfectMatchingOrientationCounts M = counts then
        (coefficientRgCanonicalWeight F hb hξ T hT w M).toReal else 0) =
      (weight M).toReal * tilt := by
    by_cases hM : rgTorusPerfectMatchingOrientationCounts M = counts
    · simp only [weight, coefficientRgSectorWeight, ite_eq_left hM, coefficientRgCanonicalWeight,
        ENNReal.toReal_mul, ENNReal.toReal_prod, tilt]
      rw [← hM]
      congr 1
      simpa only [Finset.prod_const, rgTorusPerfectMatchingOrientationCounts] using
        (Finset.prod_fiberwise' M.1 (fun e : RGTorusEdgeOrbit T => e.2)
          (fun i => (ENNReal.ofReal (coefficientRgLiquidEdgeWeight w i)).toReal)).symm
    · simp [weight, coefficientRgSectorWeight, hM]
  have hz : hmsosTunedSectorPartition hb hξ hT w counts = total.toReal * tilt := by
    simp only [hmsosTunedSectorPartition, total, ENNReal.toReal_sum (fun M _ => hfinite M),
      Finset.sum_mul, hterm]
  rw [hz, coefficientRgPMFSourceMgf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [coefficientRgSectorLaw_apply, ← sum_projectedSources_eq]
  let a := Complex.exp (∑ e ∈ M.1, torusFirstStepProjectSources T E A e)
  change ((total.toReal * tilt : ℝ) : ℂ) * (((weight M * total⁻¹).toReal : ℂ) * a) = _
  have hs : (((weight M).toReal * tilt : ℝ) : ℂ) * a =
      (if rgTorusPerfectMatchingOrientationCounts M = counts then
        ((coefficientRgCanonicalWeight F hb hξ T hT w M).toReal : ℂ) * a else 0) := by
    rw [← hterm M]
    split_ifs <;> simp
  have hne : (total.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htotal.ne'
  rw [← hs, ENNReal.toReal_mul, ENNReal.toReal_inv, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul]
  field_simp

/-- The unnormalized source estimate survives extraction of any attainable
sector (§5.5.2 [`sec:finite-volume-sources`]). The right side is the original uniform twist
error. Both coefficients have the same unit sign, and the positive sector
partition times the actual sector MGF is the unsigned source coefficient. -/
theorem hmsosTunedSectorSourceComparison_of_edgePhases
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {β : ℝ}
    (hb : β ∈ ((FH K hK).slice β).betaRange) {ξ : ℝ × ℝ}
    (hξ : ξ ∈ ((FH K hK).slice β).parameterRange)
    {T : RGTorusShape} (hT : T ∈ ((FH K hK).slice β).tori)
    (w : LiquidHoneycombWeights) (counts : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (s : ℂ) {ε : ℝ}
    (h : ∀ x, ‖hmsosTunedEdgePhasePartition hb hξ hT w (torusFirstStepProjectSources T E A) x -
      s * hmsosTunedEdgePhasePartition hb hξ hT w (fun _ => 0) x‖ ≤ ε) :
    hmsosTunedSectorPartition hb hξ hT w counts *
      ‖coefficientRgPMFSourceMgf
        (coefficientRgSectorLaw ((FH K hK).slice β) hb hξ T hT counts hk) E A - s‖ ≤ ε := by
  obtain ⟨L, rfl⟩ := hk
  have hi : ∀ v, Function.Injective (quotientNeighbor (rgPeriodLattice T.basis) v) := by
    rw [hmsosRgShapePeriods_lattice T hT]
    exact quotientNeighbor_injective_positive _ _ _
  have hc := fourierCoeff_sub_mul_le
    (show Continuous (hmsosTunedEdgePhasePartition hb hξ hT w (torusFirstStepProjectSources T E A))
      from continuous_exactSectorCircleSum _ _)
    (show Continuous (hmsosTunedEdgePhasePartition hb hξ hT w (fun _ => 0))
      from continuous_exactSectorCircleSum _ _) (hmsosMatchingCountFrequency L) s h
  rw [hmsosTunedEdgePhasePartition, hmsosTunedEdgePhasePartition,
    signedCircleSum_extract hi _ countFrequency_eq_iff,
    signedCircleSum_extract hi _ countFrequency_eq_iff,
    ← tunedSectorPartition_mul_sourceMgf hb hξ hT w _ ⟨L, rfl⟩ E A] at hc
  have hzero : (∑ M : RGTorusPerfectEdgeMatching T,
      if rgTorusPerfectMatchingOrientationCounts M = rgTorusPerfectMatchingOrientationCounts L then
        ((coefficientRgCanonicalWeight _ hb hξ T hT w M).toReal : ℂ) *
          Complex.exp (∑ _e ∈ M.1, (0 : ℂ)) else 0) =
      (hmsosTunedSectorPartition hb hξ hT w (rgTorusPerfectMatchingOrientationCounts L) : ℂ) := by
    simp only [hmsosTunedSectorPartition, Complex.ofReal_sum, Finset.sum_const_zero,
      Complex.exp_zero, mul_one]
    congr 1
    funext M
    split_ifs <;> simp
  rw [hzero] at hc
  let z := hmsosTunedSectorPartition hb hξ hT w (rgTorusPerfectMatchingOrientationCounts L)
  let S := coefficientRgPMFSourceMgf
    (coefficientRgSectorLaw ((FH K hK).slice β) hb hξ T hT _ ⟨L, rfl⟩) E A
  let σ := rgBerezinMatchingSign L
  change ‖σ * ((z : ℂ) * S) - s * (σ * (z : ℂ))‖ ≤ ε at hc
  have hσ : ‖σ‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (rgBerezinMatchingPermutation L)) with h | h <;>
      norm_num [σ, rgBerezinMatchingSign, h]
  have hz : 0 ≤ z := Finset.sum_nonneg fun M _ => by split_ifs <;> positivity
  rw [show σ * ((z : ℂ) * S) - s * (σ * (z : ℂ)) =
      σ * ((z : ℂ) * (S - s)) by ring, norm_mul, norm_mul (z : ℂ), hσ, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hz] at hc
  exact hc

/-- The pressure integral of the actual dressed dispersion of the tuned
output (Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
def hmsosTunedDressedPressure (P : PhysicalDispersionSetup) : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ *
    ∫ k in momentumSquare, Real.log ‖physicalDressedDispersion P k‖ ∂(volume.prod volume)

/-- The last-mode pressure in Fourier-torus coordinates evaluates to the
native bulk exponent of the same tuned dispersion and scalar (Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem hmsosCanonicalBulkExponent_eq_of_tunedDispersion
    (P : PhysicalDispersionSetup) (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ)
    (Δ : ℂ)
    (hD : ∀ k ∈ momentumSquare,
      D ((k.1 : AddCircle (2 * Real.pi)), (k.2 : AddCircle (2 * Real.pi))) =
        physicalDressedDispersion P k) :
    hmsosCanonicalBulkExponent D Δ = hmsosTunedDressedPressure P + Δ.re := by
  unfold hmsosCanonicalBulkExponent hmsosTunedDressedPressure
  rw [Measure.volume_eq_prod, div_eq_inv_mul]
  rw [setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
    (fun k hk => congrArg (fun z : ℂ => Real.log ‖z‖) (hD k hk))]
  rfl

/-- The logarithmic determinant correction of the tuned dispersion, in
the native weight gauge (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
def hmsosTunedDeterminantCorrection (ρ : OpenDensitySimplex)
    (P : PhysicalDispersionSetup) : ℂ :=
  ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
    ∫ k in momentumSquare,
      let μ := kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k
      if μ = 0 then 0 else Complex.log (physicalDressedDispersion P k / μ)
      ∂(volume.prod volume)

private theorem reciprocal_integrableOn_simpleRootBall {D : ℝ × ℝ → ℂ}
    (hD : Continuous D) {x : ℝ × ℝ} (hx : D x = 0) {r c : ℝ} (hc : 0 < c)
    (hlower : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) r, c * ‖q‖ ≤ ‖D (x + q)‖) :
    IntegrableOn (fun k => (D k)⁻¹) (Metric.ball x r) (volume.prod volume) := by
  let f (q : ℝ × ℝ) := (D (x + q))⁻¹
  have hf : AEStronglyMeasurable f (volume.prod volume) :=
    (hD.comp (continuous_const.add continuous_id)).measurable.inv.aestronglyMeasurable
  have hdecay : ∀ᵐ q ∂(volume.prod volume).restrict (Metric.ball (0 : ℝ × ℝ) r),
      ‖f q‖ ≤ c⁻¹ * ‖q‖ ^ (-(1 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with q hq
    by_cases hq₀ : q = 0
    · simp [f, hq₀, hx]
    have hpos : 0 < c * ‖q‖ := mul_pos hc (norm_pos_iff.mpr hq₀)
    have hle := hlower q hq
    simpa only [f, norm_inv, Real.rpow_neg_one, mul_inv] using
      (inv_le_inv₀ (hpos.trans_le hle) hpos).mpr hle
  have hlocal := integrableOn_ball_of_norm_le_rpow
    (by norm_num : 1 ≤ Module.finrank ℝ (ℝ × ℝ)) (by norm_num) hdecay hf
  have hpre : (fun q : ℝ × ℝ => x + q) ⁻¹' Metric.ball x r = Metric.ball 0 r := by
    ext q
    simp [Metric.mem_ball, dist_eq_norm]
  have hpres := measurePreserving_add_left (volume.prod volume) x
  rw [← hpres.integrableOn_comp_preimage (Homeomorph.addLeft x).measurableEmbedding, hpre]
  exact hlocal

private theorem tunedShellLog_integrable {D : AdaptedInfraredCutoffData} {p : ℝ × ℝ}
    (hzeros : ∀ k ∈ momentumSquare, D.shell.D k = 0 ↔ k = p ∨ k = -p) :
    IntegrableOn (fun k => Real.log ‖D.shell.D k‖) momentumSquare (volume.prod volume) := by
  let S := D.shell
  have hD : Continuous S.D := S.D_gevreyTwo.1.continuous
  let period := 2 * Real.pi
  have hperiod : 0 < period := by dsimp [period]; positivity
  let v := S.p 0
  let x := (toIcoMod hperiod (-Real.pi) v.1, toIcoMod hperiod (-Real.pi) v.2)
  have hxmem : x ∈ momentumSquare := by
    have h (y : ℝ) : toIcoMod hperiod (-Real.pi) y ∈ Icc (-Real.pi) Real.pi := by
      have hy := toIcoMod_mem_Ico hperiod (-Real.pi) y
      exact ⟨hy.1, by linarith [hy.2, show period = 2 * Real.pi from rfl]⟩
    exact ⟨h v.1, h v.2⟩
  have hshift (q : ℝ × ℝ) : S.D (x + q) = S.D (v + q) := by
    let m := -(toIcoDiv hperiod (-Real.pi) v.1)
    let n := -(toIcoDiv hperiod (-Real.pi) v.2)
    convert S.D_periodic (v + q) m n using 2
    ext <;> simp only [x, m, n, toIcoMod, period, zsmul_eq_mul,
      Prod.fst_add, Prod.snd_add, Int.cast_neg] <;> ring
  have hxzero : S.D x = 0 := by simpa [v, S.zero] using hshift 0
  have hnegzero : S.D (-x) = 0 := by rw [D.dispersion_reflection, hxzero, star_zero]
  have hx := (hzeros x hxmem).mp hxzero
  obtain ⟨r, c, hr, hc, hlocal⟩ := shellLocalLowerBounds_exists S.toShellDispersionData 0
  have hplus (q : ℝ × ℝ) (hq : q ∈ Metric.ball (0 : ℝ × ℝ) r) :
      c * ‖q‖ ≤ ‖S.D (x + q)‖ := by
    rw [hshift]
    exact (mul_le_mul_of_nonneg_left (momentumProductNorm_le q) hc.le).trans (hlocal q hq).1
  have hminus (q : ℝ × ℝ) (hq : q ∈ Metric.ball (0 : ℝ × ℝ) r) :
      c * ‖q‖ ≤ ‖S.D (-x + q)‖ := by
    have hq' : -q ∈ Metric.ball (0 : ℝ × ℝ) r := by
      simpa [Metric.mem_ball, dist_zero_right] using hq
    have he : -x + q = -(x + -q) := by abel
    change c * ‖q‖ ≤ ‖D.shell.D (-x + q)‖
    rw [he, D.dispersion_reflection, norm_star]
    simpa only [norm_neg] using hplus (-q) hq'
  let U := Metric.ball x r ∪ Metric.ball (-x) r
  let C := momentumSquare \ U
  have hsq : IsCompact momentumSquare := isCompact_Icc.prod isCompact_Icc
  have hU : IsOpen U := Metric.isOpen_ball.union Metric.isOpen_ball
  have hC : IsCompact C := hsq.diff hU
  have hzeroFree (k : ℝ × ℝ) (hk : k ∈ C) : S.D k ≠ 0 := by
    intro hk₀
    have hroots : k = x ∨ k = -x := by
      have h := (hzeros k hk.1).mp hk₀
      rcases hx with hx | hx
      · simpa only [hx] using h
      · simpa only [hx, neg_neg] using h.symm
    exact hk.2 (hroots.elim (fun h => Or.inl (h ▸ Metric.mem_ball_self hr))
      (fun h => Or.inr (h ▸ Metric.mem_ball_self hr)))
  have hrecip : IntegrableOn (fun k => (S.D k)⁻¹) momentumSquare (volume.prod volume) := by
    have hnear : IntegrableOn (fun k => (S.D k)⁻¹) U (volume.prod volume) :=
      (reciprocal_integrableOn_simpleRootBall hD hxzero hc hplus).union
        (reciprocal_integrableOn_simpleRootBall hD hnegzero hc hminus)
    have hfar : IntegrableOn (fun k => (S.D k)⁻¹) C (volume.prod volume) :=
      (hD.continuousOn.inv₀ hzeroFree).integrableOn_compact hC
    exact (hnear.union hfar).mono_set fun k hk =>
      (em (k ∈ U)).elim Or.inl (fun hk' => Or.inr ⟨hk, hk'⟩)
  refine ((hD.norm.continuousOn.integrableOn_compact hsq).add hrecip.norm).mono'
    (Real.measurable_log.comp hD.norm.measurable).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro k
  change |Real.log ‖S.D k‖| ≤ ‖S.D k‖ + ‖(S.D k)⁻¹‖
  rw [Real.abs_log_eq_posLog_add_posLog_inv, norm_inv]
  exact add_le_add (by simpa only [abs_of_nonneg (norm_nonneg _)] using Real.posLog_le_abs ‖S.D k‖)
    (by simpa only [abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] using
      Real.posLog_le_abs (‖S.D k‖⁻¹))

private theorem nativeFreePressure_eq (ρ : OpenDensitySimplex) :
    ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ k in momentumSquare, Real.log ‖kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k‖
        ∂(volume.prod volume)) =
      freeSectorPressure (openDensitySimplexReverse ρ) +
        Real.log (coefficientRgOrientedFreeWeights ρ).a := by
  let σ := openDensitySimplexReverse ρ
  let w := coefficientRgOrientedFreeWeights ρ
  let μ := (volume.prod volume).restrict momentumSquare
  have hfinite : IsFiniteMeasure μ := by
    dsimp [μ, momentumSquare]
    rw [← Measure.prod_restrict]
    infer_instance
  have hfree : (fun k => Real.log ‖freeDispersion (freeWeights σ) k‖) =ᵐ[μ]
      fun k => Real.log ‖kasteleynSymbol w k‖ - Real.log w.a := by
    filter_upwards [Dimers.kasteleynSymbol_ne_zero_ae_on_square w] with k hk
    have hs : kasteleynSymbol w k = (w.a : ℂ) * freeDispersion (freeWeights σ) k :=
      densityLiquid_symbol σ k
    rw [hs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos w.a_pos,
      Real.log_mul w.a_pos.ne', add_sub_cancel_left]
    exact norm_ne_zero_iff.mpr (fun h => hk (by simp [hs, h]))
  have hvolume : μ.real univ = (2 * Real.pi) ^ 2 := by
    dsimp only [μ]
    rw [measureReal_def, Measure.restrict_apply_univ]
    simp only [momentumSquare, Measure.prod_prod, Real.volume_Icc, sub_neg_eq_add, ← two_mul]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi),
      ENNReal.toReal_ofReal (by positivity), pow_two]
  change ((2 * Real.pi) ^ 2)⁻¹ * (∫ k, Real.log ‖kasteleynSymbol w k‖ ∂μ) =
    ((2 * Real.pi) ^ 2)⁻¹ * (∫ k, Real.log ‖freeDispersion (freeWeights σ) k‖ ∂μ) + Real.log w.a
  rw [integral_congr_ae hfree, integral_sub (kasteleynLogNorm_integrableOn_momentumSquare w)
    (integrable_const _), integral_const, hvolume, smul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ (by positivity : (2 * Real.pi) ^ 2 ≠ 0)]
  ring

/-- Statement — the pressure identity of Lemma 5.38 [`lem:deleted-determinant-comparison`]
(the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]), for each tuned output. The free pressure is in
the sine-ratio gauge and `log a` converts it to the native weights. The
simple zeros from the matched output justify both logarithmic integrals. -/
theorem hmsosTunedDressedPressure_eq_free_add_correction
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hb : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {MP : CoefficientRgMatchedFlowParameters}
    {ρ : OpenDensitySimplex} {C₀ c₀ C₁ : ℝ} {w : LiquidHoneycombWeights}
    {P : PhysicalDispersionSetup} (h : CoefficientRgTunedOutput F β hb ξ hξ MP ρ C₀ c₀ C₁ w P) :
    hmsosTunedDressedPressure P =
      (freeSectorPressure (openDensitySimplexReverse ρ) +
        Real.log (coefficientRgOrientedFreeWeights ρ).a) +
      (hmsosTunedDeterminantCorrection ρ P).re := by
  obtain ⟨D, _, hD, _⟩ := h.1
  let μ := (volume.prod volume).restrict momentumSquare
  let w₀ := coefficientRgOrientedFreeWeights ρ
  let f := physicalDressedDispersion P
  let g := kasteleynSymbol w₀
  let u (k : ℝ × ℝ) := if g k = 0 then 0 else Complex.log (f k / g k)
  have hfinite : IsFiniteMeasure μ := by
    dsimp [μ, momentumSquare]
    rw [← Measure.prod_restrict]
    infer_instance
  have hf : Integrable (fun k => Real.log ‖f k‖) μ := by
    have hlog := tunedShellLog_integrable (D := D) (p := coefficientRgOrientedFermiMomentum ρ)
      (fun k hk => hD k ▸ h.2.1 k hk)
    simpa only [hD, f, IntegrableOn, μ] using hlog
  have hg : Integrable (fun k => Real.log ‖g k‖) μ :=
    kasteleynLogNorm_integrableOn_momentumSquare w₀
  have heq : (fun k => Real.log ‖f k‖ - Real.log ‖g k‖) =ᵐ[μ] fun k => (u k).re := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc),
      Dimers.kasteleynSymbol_ne_zero_ae_on_square w₀] with k hk hg₀
    have hf₀ : f k ≠ 0 := fun h₀ => hg₀ ((coefficientRgOrientedFreeSymbol_zero_iff ρ k hk).mpr
      ((h.2.1 k hk).mp h₀))
    change _ = (if g k = 0 then 0 else Complex.log (f k / g k)).re
    rw [ite_eq_right hg₀, Complex.log_re, norm_div,
      Real.log_div (norm_ne_zero_iff.mpr hf₀) (norm_ne_zero_iff.mpr hg₀)]
  have hu : Integrable u μ := by
    have hmeasF : Measurable f := by
      rw [show f = D.shell.D from (funext hD).symm]
      exact D.shell.D_gevreyTwo.1.continuous.measurable
    have hmeasG : Measurable g := by
      dsimp only [g]
      fun_prop [kasteleynSymbol]
    have hmeas : Measurable u := by
      classical
      exact Measurable.ite (p := fun k => g k = 0)
        (hmeasG (measurableSet_singleton (0 : ℂ))) measurable_const
        (Complex.measurable_log.comp (hmeasF.div hmeasG))
    refine Integrable.re_im_iff.mp ⟨(hf.sub hg).congr heq, ?_⟩
    refine (integrable_const (μ := μ) Real.pi).mono' (Complex.measurable_im.comp hmeas).aestronglyMeasurable
      (Eventually.of_forall fun k => ?_)
    by_cases hk : g k = 0
    · simp [u, hk, Real.pi_pos.le]
    · simpa [u, hk, Complex.log_im, Real.norm_eq_abs] using Complex.abs_arg_le_pi (f k / g k)
  have hre : (∫ k, u k ∂μ).re = (∫ k, Real.log ‖f k‖ ∂μ) -
      ∫ k, Real.log ‖g k‖ ∂μ := by
    calc
      (∫ k, u k ∂μ).re = ∫ k, (u k).re ∂μ := (integral_re hu).symm
      _ = ∫ k, (Real.log ‖f k‖ - Real.log ‖g k‖) ∂μ := integral_congr_ae heq.symm
      _ = _ := integral_sub hf hg
  have hcorr : (hmsosTunedDeterminantCorrection ρ P).re =
      ((2 * Real.pi) ^ 2)⁻¹ * (∫ k, u k ∂μ).re := by
    change (((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * (∫ k, u k ∂μ)).re = _
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hcorr, hre, ← nativeFreePressure_eq]
  change ((2 * Real.pi) ^ 2)⁻¹ * (∫ k, Real.log ‖f k‖ ∂μ) = _
  ring

/-- The native bulk exponent and the two partition estimates of
`HmsosCanonicalNormalizationBound`, on its compact weight set. -/
def HmsosTunedCanonicalNormalization
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (p : ℝ → (ℝ × ℝ) → LiquidHoneycombWeights → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ β : ℝ in atTop, ∀ hb : β ∈ ((FH K hK).slice β).betaRange,
      ∃ N : ℕ, ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
        (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori),
        N ≤ (T.scale : ℕ) → ∀ v ∈ W,
          let w := v.toLiquidHoneycombWeights
          let Z := coefficientRgCanonicalPartitionSum ((FH K hK).slice β) hb
            (coefficientRgMemSliceParameterRange (FH K hK) hξ β) T hT w
          let bulk := Real.exp (coefficientRgCanonicalVolume T * p β ξ w)
          c * bulk ≤ Z ∧ Z ≤ C * bulk

/-- The compact normalized weight set contains every sufficiently cold tuned
output, with the threshold uniform over the density set. -/
def HmsosTunedSectorCompactWeights : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (Q : Set OpenDensitySimplex), IsCompact Q →
      ∀ (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ),
        0 < C₀ → 0 < c₀ → 0 < C₁ →
        ∃ W : Set NormalizedLiquidWeight, IsCompact W ∧
          ∀ᶠ β : ℝ in atTop, ∀ (hb : β ∈ ((FH K hK).slice β).betaRange)
            (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
            (ρ : OpenDensitySimplex), ρ ∈ Q →
            ∀ (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
              CoefficientRgTunedOutput ((FH K hK).slice β) β hb ξ
                (coefficientRgMemSliceParameterRange (FH K hK) hξ β) MP ρ C₀ c₀ C₁ w P →
              ∃ v ∈ W, v.toLiquidHoneycombWeights = w

/-- The two-sided canonical normalization at one native bulk exponent.
eq. (5.51) [`eq:canonical-normalization-bound`] supplies this estimate at the dispersion and scalar of
the last-mode comparison. -/
def HmsosTunedBulkNormalizationAt {F : RGAdmissible (ℝ × ℝ)} {β : ℝ}
    (hb : β ∈ F.betaRange) {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    (w : LiquidHoneycombWeights) (N : ℕ) (c C p : ℝ) : Prop :=
  ∀ (T : RGTorusShape) (hT : T ∈ F.tori), N ≤ (T.scale : ℕ) →
    let bulk := Real.exp (coefficientRgCanonicalVolume T * p)
    let Z := coefficientRgCanonicalPartitionSum F hb hξ T hT w
    c * bulk ≤ Z ∧ Z ≤ C * bulk

/-- Common-gauge determinant comparison and finite-source comparison at the tuned outputs
(§5.5.2 [`sec:finite-volume-sources`]; the proof of Proposition 5.42 [`prop:interacting-central-sector`]). The same last-mode scalar is used
for the normalization and both estimates. The zero-source bound uses the
larger amplitude and the slower exponent of the tuning and matched scales.
The canonical response is only needed for a nonempty torus slice.
The `log a` term returns the
free determinant to the native gauge. The normalization holds on all
sufficiently large admitted tori, before selecting any counts. -/
def ComparisonAt
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex)
    (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ) : Prop :=
  ∀ (W : Set NormalizedLiquidWeight), IsCompact W →
    ∃ (Δ : ℝ → (ℝ × ℝ) → OpenDensitySimplex →
          LiquidHoneycombWeights → PhysicalDispersionSetup → ℂ)
      (cl Cu C β₀ : ℝ), 0 < cl ∧ 0 < Cu ∧ 0 < C ∧ 0 < β₀ ∧
      ∀ E : Finset CoefficientRgEdge, ∃ r CE : ℝ, 0 < r ∧ 0 < CE ∧
        ∀ β : ℝ, β₀ ≤ β → (hb : β ∈ ((FH K hK).slice β).betaRange) →
          ∃ N : ℕ, ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
            (ρ : OpenDensitySimplex), ρ ∈ Q →
            ∀ (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
              (∃ v ∈ W, v.toLiquidHoneycombWeights = w) →
              let hξβ := coefficientRgMemSliceParameterRange (FH K hK) hξ β
              CoefficientRgTunedOutput ((FH K hK).slice β) β hb ξ hξβ
                MP ρ C₀ c₀ C₁ w P →
              let p := hmsosTunedDressedPressure P + (Δ β ξ ρ w P).re
              HmsosTunedBulkNormalizationAt hb hξβ w N cl Cu p ∧
              (∀ (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori),
                N ≤ (T.scale : ℕ) → ∀ (counts : Fin 3 → ℕ)
                (_ : ∃ M : RGTorusPerfectEdgeMatching T,
                  rgTorusPerfectMatchingOrientationCounts M = counts),
                (∀ i : Fin 3, ρ.val i = (counts i : ℝ) / coefficientRgCanonicalVolume T) →
                let V := coefficientRgCanonicalVolume T
                let bulk := Real.exp (V * p)
                let a := (coefficientRgOrientedFreeWeights ρ).a
                let cD := hmsosTunedDeterminantCorrection ρ P
                let d := Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)
                ∀ x, ‖hmsosTunedSignedCharacterPartition hb hξβ hT w (fun _ => 1) x -
                    Complex.exp ((V : ℂ) * (Δ β ξ ρ w P + cD + (Real.log a : ℂ))) *
                      hmsosTunedFreeCharacterDet ρ T x‖ ≤
                  C * (coefficientRgMovingScale (max C₀ MP.Cd) (min c₀ MP.cd) β + d) * bulk) ∧
              (((FH K hK).slice β).tori.Nonempty →
                ∃ (ν : StationaryErgodicLozengeLaw) (R : CoefficientRgBulkSourceResponseData ν),
                  CoefficientRgCanonicalInfiniteVolumeLaw ((FH K hK).slice β) hb hξβ w ν ∧
                  r ≤ (R.sourceFunctional E).radius ∧
                  ∀ (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori),
                    N ≤ (T.scale : ℕ) → ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r →
                      ∀ x, ‖hmsosTunedEdgePhasePartition hb hξβ hT w
                          (torusFirstStepProjectSources T E A) x -
                        Complex.exp ((R.sourceFunctional E).limit A) *
                          hmsosTunedEdgePhasePartition hb hξβ hT w (fun _ => 0) x‖ ≤
                        CE * Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ) *
                          Real.exp (coefficientRgCanonicalVolume T * p))

/-- The original universal `ComparisonAt` interface. -/
def HmsosTunedSectorComparison : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex),
    IsCompact Q → ∀ (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ),
      0 < C₀ → 0 < c₀ → 0 < C₁ →
      ComparisonAt K hK Q MP C₀ c₀ C₁

/-- Named inputs of the tuned-sector reduction. The free atom consumes the external input. Fixed-zero tuning supplies the antecedent quantified by the
leaf at each density. -/
structure HmsosInteractingCentralSectorInputs : Prop where
  ksw : KSWDraft.Theorem1Statement
  comparison : HmsosTunedSectorComparison

private theorem canonicalWeight_ne_top {F : RGAdmissible (ℝ × ℝ)} {β : ℝ}
    (hb : β ∈ F.betaRange) {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (M : RGTorusPerfectEdgeMatching T) : coefficientRgCanonicalWeight F hb hξ T hT w M ≠ ⊤ := by
  unfold coefficientRgCanonicalWeight
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)

private theorem canonicalPartition_eq_witnessSum {F : RGAdmissible (ℝ × ℝ)} {β : ℝ}
    (hb : β ∈ F.betaRange) {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) :
    coefficientRgCanonicalPartitionSum F hb hξ T hT w =
      ∑' M : RGTorusPerfectEdgeMatching T, interactingWitnessCanonicalWeight
        (F.torusCoefficient β ξ T hT) w M := by
  rw [coefficientRgCanonicalPartitionSum, tsum_fintype]
  apply Finset.sum_congr rfl
  intro M _
  have hp (i : Fin 3) : 0 ≤ coefficientRgLiquidEdgeWeight w i := by
    fin_cases i
    · exact w.c_pos.le
    · exact w.b_pos.le
    · exact w.a_pos.le
  simp only [coefficientRgCanonicalWeight, interactingWitnessCanonicalWeight,
    ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_ofReal
      (F.torusWeight_positive β hb ξ hξ T hT M).le, ENNReal.toReal_ofReal (hp _)]
  rfl

private theorem tunedNormalization_of_normalization (h : HmsosCanonicalNormalizationBound)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) : ∃ p, HmsosTunedCanonicalNormalization K hK W p := by
  obtain ⟨D, Δ, c, C, hc, hC, hβ⟩ := h K hK W hW
  refine ⟨fun β ξ w => hmsosCanonicalBulkExponent (D β ξ w) (Δ β ξ w), c, C, hc, hC, ?_⟩
  filter_upwards [hβ] with β hβ
  intro hb
  obtain ⟨N, hN⟩ := hβ hb
  refine ⟨N, fun ξ hξ T hT ht v hv => ?_⟩
  dsimp only
  rw [canonicalPartition_eq_witnessSum, coefficientRgCanonicalVolume_eq_periodDet]
  exact hN ξ hξ T hT ht v hv

private theorem hmsosTorusExists_largeScale {K : Set (ℝ × ℝ)}
    (h : (hmsosRgTori K).Nonempty) (N : ℕ) :
    ∃ T ∈ hmsosRgTori K, N ≤ (T.scale : ℕ) := by
  obtain ⟨_, ⟨⟨n, m₁, m₂⟩, hn, rfl⟩⟩ := h
  let k : ℕ+ := ⟨N + 1, Nat.succ_pos _⟩
  have hscale : max 1000 N ≤ ((k * n : ℕ+) : ℕ) := by
    rw [PNat.mul_coe]
    exact max_le (hn.1.trans (Nat.le_mul_of_pos_left _ k.pos))
      ((Nat.le_succ N).trans (Nat.le_mul_of_pos_right _ n.pos))
  have hratio (m : ℕ+) :
      (((k * m : ℕ+) : ℕ) : ℝ) / (((k * n : ℕ+) : ℕ) : ℝ) =
        ((m : ℕ) : ℝ) / ((n : ℕ) : ℝ) := by
    simp only [PNat.mul_coe, Nat.cast_mul]
    exact mul_div_mul_left _ _ (by positivity : ((k : ℕ) : ℝ) ≠ 0)
  refine ⟨hmsosRgTorusShape (k * n) (k * m₁) (k * m₂),
    ⟨(k * n, k * m₁, k * m₂), ⟨(le_max_left _ _).trans hscale, ?_⟩, rfl⟩,
      (le_max_right _ _).trans hscale⟩
  simpa only [hratio] using hn.2

private theorem hmsosScale_le_canonicalVolume {K : Set (ℝ × ℝ)}
    {T : RGTorusShape} (hT : T ∈ hmsosRgTori K) :
    (T.scale : ℝ) ≤ coefficientRgCanonicalVolume T := by
  let p := hmsosRgShapePeriods T hT
  rw [hmsosRgShapePeriods_scale T hT,
    coefficientRgCanonicalVolume_eq_torusArea T _ _ _ (hmsosRgShapePeriods_lattice T hT)]
  exact_mod_cast (show (p.1 : ℕ) ≤ torusArea p.1 p.2.1 p.2.2 from
    Nat.le_mul_of_pos_right _ (by positivity))

/-- Statement — uniqueness of the native bulk exponent (the proof of Lemma 5.43 [`lem:pressure-equal-density`]),
used to identify the normalization of the proof of Proposition 5.42 [`prop:interacting-central-sector`] with the scale of the proof of Proposition 5.42 [`prop:interacting-central-sector`].
Both bounds refer to the same physical family, temperature, parameter and
weights. The cutoffs and comparison constants precede the tori in each bound.
An admitted torus gives arbitrarily large volumes by scaling its periods. -/
theorem hmsosTunedBulkExponent_eq_of_normalization
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {β : ℝ}
    (hb : β ∈ ((FH K hK).slice β).betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ ((FH K hK).slice β).parameterRange)
    (w : LiquidHoneycombWeights) (hne : ((FH K hK).slice β).tori.Nonempty)
    {N₁ N₂ : ℕ} {c₁ C₁ p₁ c₂ C₂ p₂ : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hc₂ : 0 < c₂) (hC₂ : 0 < C₂)
    (h₁ : HmsosTunedBulkNormalizationAt hb hξ w N₁ c₁ C₁ p₁)
    (h₂ : HmsosTunedBulkNormalizationAt hb hξ w N₂ c₂ C₂ p₂) :
    p₁ = p₂ := by
  have compare {N M : ℕ} {c C p q : ℝ} (hc : 0 < c) (hC : 0 < C)
      (hl : ∀ (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori),
        N ≤ (T.scale : ℕ) →
          c * Real.exp (coefficientRgCanonicalVolume T * p) ≤
            coefficientRgCanonicalPartitionSum ((FH K hK).slice β) hb hξ T hT w)
      (hu : ∀ (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori),
        M ≤ (T.scale : ℕ) →
          coefficientRgCanonicalPartitionSum ((FH K hK).slice β) hb hξ T hT w ≤
            C * Real.exp (coefficientRgCanonicalVolume T * q)) : p ≤ q := by
    by_contra! hp
    have hgap : 0 < p - q := sub_pos.mpr hp
    obtain ⟨n, hn⟩ := exists_nat_gt ((Real.log C - Real.log c) / (p - q))
    obtain ⟨T, hT, hscale⟩ := hmsosTorusExists_largeScale hne (max n (max N M))
    obtain ⟨hn', hN, hM⟩ : n ≤ (T.scale : ℕ) ∧ N ≤ (T.scale : ℕ) ∧ M ≤ (T.scale : ℕ) :=
      by simpa only [max_le_iff] using hscale
    have hV : (n : ℝ) ≤ coefficientRgCanonicalVolume T :=
      (show (n : ℝ) ≤ (T.scale : ℝ) by exact_mod_cast hn').trans
        (hmsosScale_le_canonicalVolume hT)
    have hlarge := (div_lt_iff₀ hgap).mp (hn.trans_le hV)
    have hsmall := (hl T hT hN).trans (hu T hT hM)
    rw [← Real.exp_log hc, ← Real.exp_log hC, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp] at hsmall
    linarith only [hsmall, hlarge]
  exact le_antisymm
    (compare hc₁ hC₂ (fun T hT hN => (h₁ T hT hN).1) (fun T hT hN => (h₂ T hT hN).2))
    (compare hc₂ hC₁ (fun T hT hN => (h₂ T hT hN).1) (fun T hT hN => (h₁ T hT hN).2))

private theorem eventMass_eq_of_normalizedWeight {α : Type} [Fintype α]
    (P : PMF α) (mass : α → ENNReal) (hfin : ∀ x, mass x ≠ ⊤)
    (hP : ∀ x, P x = mass x * (∑ y, mass y)⁻¹) (S : α → Prop) [decS : DecidablePred S] :
    coefficientRgPMFEventMass P S =
      (∑ x, if S x then (mass x).toReal else 0) / (∑ x, (mass x).toReal) := by
  rw [coefficientRgPMFEventMass, ENNReal.toReal_sum (fun x _ => by
    split_ifs
    · exact P.apply_ne_top x
    · exact ENNReal.zero_ne_top)]
  rw [div_eq_mul_inv, Finset.sum_mul, ← ENNReal.toReal_sum (fun x _ => hfin x)]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : S x <;> simp [hx, hP, ENNReal.toReal_mul, ENNReal.toReal_inv]

private theorem freeSectorVolume_eq_canonicalVolume (T : RGTorusShape) :
    freeSectorVolume T = coefficientRgCanonicalVolume T := by
  let e : (HexCoord ⧸ rgPeriodLattice T.basis) ≃ RGTorusBlackVertex T :=
    { toFun := fun q => ⟨(q, true), rfl⟩
      invFun := fun v => v.val.1
      left_inv := fun _ => rfl
      right_inv := fun v => Subtype.ext (Prod.ext rfl v.property.symm) }
  rw [freeSectorVolume, coefficientRgCanonicalVolume, Nat.card_congr e,
    Nat.card_eq_fintype_card]

private theorem continuous_reverseDensity : Continuous openDensitySimplexReverse := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => (continuous_apply i.rev).comp continuous_subtype_val

private theorem freeSectorPartitionLower (hksw : KSWDraft.Theorem1Statement)
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) (shape : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ,
      ∀ (T : RGTorusShape), N ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ shape →
        ∀ (counts : Fin 3 → ℕ),
          (∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts) →
          ∀ ρ ∈ Q, (∀ i : Fin 3, ρ.val i = (counts i : ℝ) / coefficientRgCanonicalVolume T) →
            b * Real.exp (coefficientRgCanonicalVolume T *
                freeSectorPressure (openDensitySimplexReverse ρ)) ≤
              hmsosTunedFreeSectorPartition ρ T counts := by
  let R := openDensitySimplexReverse '' Q
  have hR : IsCompact R := hQ.image continuous_reverseDensity
  obtain ⟨b, hb, N, hmass⟩ :=
    KSWDraft.freeCentralSectorMassStatement_of_Theorem1Statement hksw R hR shape
  refine ⟨b, hb, N, fun T hN hT counts hk ρ hρ hd => ?_⟩
  let σ := openDensitySimplexReverse ρ
  let hne : Nonempty (RGTorusPerfectEdgeMatching T) := hk.elim fun M _ => ⟨M⟩
  have hσ : ∀ i : Fin 3, σ.val i = (counts i.rev : ℝ) / freeSectorVolume T := by
    intro i
    rw [freeSectorVolume_eq_canonicalVolume]
    exact hd i.rev
  have ha := hmass (T.scale : ℕ) hN T rfl hT counts hk σ ⟨ρ, hρ, rfl⟩ hσ
  have hz : Real.exp (coefficientRgCanonicalVolume T * freeSectorPressure σ) ≤
      freeSectorPartition σ T := by
    rw [← freeSectorVolume_eq_canonicalVolume]
    exact freeSectorPartition_exp_le T σ
  have hp : ∀ M, freeSectorMatchingLaw σ T hne M =
      ENNReal.ofReal (freeSectorMatchingWeight σ M) *
        (∑ M' : RGTorusPerfectEdgeMatching T, ENNReal.ofReal (freeSectorMatchingWeight σ M'))⁻¹ := by
    intro M
    rw [freeSectorMatchingLaw, PMF.normalize_apply, tsum_fintype]
  have hr : b ≤ hmsosTunedFreeSectorPartition ρ T counts / freeSectorPartition σ T := by
    calc
      b ≤ coefficientRgPMFEventMass (freeSectorMatchingLaw σ T hne)
          (fun M => rgTorusPerfectMatchingOrientationCounts M = counts) := ha
      _ = _ := by
        simpa only [hmsosTunedFreeSectorPartition, freeSectorPartition,
          ENNReal.toReal_ofReal (freeSectorMatchingWeight_pos σ _).le] using
          (eventMass_eq_of_normalizedWeight (freeSectorMatchingLaw σ T hne) _
            (fun _ => ENNReal.ofReal_ne_top) hp
            (fun M => rgTorusPerfectMatchingOrientationCounts M = counts))
  exact (mul_le_mul_of_nonneg_left hz hb.le).trans
    ((le_div_iff₀ ((Real.exp_pos _).trans_le hz)).mp hr)

private theorem eventually_movingScale_mul_lt {C₀ c₀ C ε : ℝ} (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, C * coefficientRgMovingScale C₀ c₀ β < ε := by
  have hpow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)
  have hexp := Real.tendsto_exp_atBot.comp
    (((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc₀)).mpr tendsto_id).comp hpow)
  have hzero : Tendsto (fun β => C * coefficientRgMovingScale C₀ c₀ β) atTop (𝓝 0) := by
    simpa [coefficientRgMovingScale] using (hexp.const_mul C₀).const_mul C
  exact hzero.eventually (gt_mem_nhds hε)

/-- Every sufficiently cold fixed-zero output at a density in the compact set
lies in one compact liquid weight set in the native gauge. The compact set
and temperature threshold precede the tuned output and the finite torus. -/
theorem hmsosTunedSectorCompactWeights : HmsosTunedSectorCompactWeights := by
  intro K hK Q hQ MP C₀ c₀ C₁ hC₀ hc₀ hC₁
  let f (ρ : OpenDensitySimplex) :=
    coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)
  let U := f '' Q
  have hU : IsCompact U := hQ.image continuous_coefficientRgFreeLogWeights
  have hliquid : U ⊆ coefficientRgLiquidLogDomain := by
    rintro _ ⟨ρ, _, rfl⟩
    let w := coefficientRgOrientedFreeWeights ρ
    change 1 < Real.exp (Real.log (w.b / w.a)) + Real.exp (Real.log (w.c / w.a)) ∧
      Real.exp (Real.log (w.b / w.a)) < 1 + Real.exp (Real.log (w.c / w.a)) ∧
      Real.exp (Real.log (w.c / w.a)) < 1 + Real.exp (Real.log (w.b / w.a))
    rw [Real.exp_log (div_pos w.b_pos w.a_pos), Real.exp_log (div_pos w.c_pos w.a_pos),
      ← add_div, ← div_self w.a_pos.ne', ← add_div, ← add_div]
    exact ⟨div_lt_div_of_pos_right w.a_lt w.a_pos, div_lt_div_of_pos_right w.b_lt w.a_pos,
      div_lt_div_of_pos_right w.c_lt w.a_pos⟩
  obtain ⟨r, hr, hsub⟩ := hU.exists_cthickening_subset_open
    isOpen_coefficientRgLiquidLogDomain hliquid
  obtain ⟨W, hW⟩ := coefficientRgCompactLiquidWeightSet_of_logChart
    (Metric.cthickening r U) (Metric.isCompact_of_isClosed_isBounded
      Metric.isClosed_cthickening hU.isBounded.cthickening) hsub
  let lift (w : LiquidHoneycombWeights) : NormalizedLiquidWeight :=
    ⟨(w.a, w.b, w.c), w.a_pos, w.b_pos, w.c_pos, w.a_lt, w.b_lt, w.c_lt, w.max_eq_one⟩
  have hWc : IsCompact (lift '' W.weights) := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [Set.image_image]
    let coords (z : Fin 3 → ℝ) : ℝ × ℝ × ℝ := (z 0, z 1, z 2)
    have hc : Continuous coords :=
      (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
    convert W.coordinates_compact.image hc using 1
    rw [Set.image_image]
    rfl
  obtain ⟨m, hm, U', _, hQU', hmargin⟩ := coefficientRgFreeWeightRatios_uniform_of_isCompact Q hQ
  let d₀ := min m (r * m / 2)
  have hd₀ : 0 < d₀ := lt_min hm (by positivity)
  refine ⟨lift '' W.weights, hWc, ?_⟩
  filter_upwards [eventually_movingScale_mul_lt (C₀ := C₀) (C := C₁) hc₀ hd₀] with β hβ
  intro hb ξ hξ ρ hρ w P htuned
  have h0 : ((0, 0) : ℝ × ℝ) ∈ momentumSquare := by
    exact ⟨⟨(neg_nonpos.mpr Real.pi_pos.le), Real.pi_pos.le⟩,
      ⟨(neg_nonpos.mpr Real.pi_pos.le), Real.pi_pos.le⟩⟩
  have hdist : coefficientRgLiquidWeightRatioDistance w ρ ≤ d₀ :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans
      (htuned.2.2 0 (by norm_num) (0, 0) h0)).trans hβ.le
  obtain ⟨h₁, h₂⟩ := hmargin ρ (hQU' hρ)
  have hnear : ‖coefficientRgLogLiquidCoordinates w - f ρ‖ ≤ r := by
    refine (coefficientRgLogLiquidCoordinates_sub_le_of_ratioDistance w ρ hm h₁ h₂
      (hdist.trans (min_le_left _ _))).trans ?_
    have hratio : coefficientRgLiquidWeightRatioDistance w ρ / m ≤ r / 2 := by
      apply (div_le_iff₀ hm).mpr
      rw [show r / 2 * m = r * m / 2 by ring]
      exact hdist.trans (min_le_right _ _)
    linarith
  have hchart : coefficientRgLogLiquidCoordinates w ∈ Metric.cthickening r U :=
    Metric.closedBall_subset_cthickening (mem_image_of_mem f hρ) r
      (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hnear)
  exact ⟨lift w, ⟨w, (hW w).mpr hchart, rfl⟩, by cases w; rfl⟩

private theorem eventually_scaleError_mul_lt {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, C * Real.rpow (N : ℝ) (-1 / 2 : ℝ) < ε := by
  have hpow := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hzero : Tendsto (fun N : ℕ => C * Real.rpow (N : ℝ) (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_eq_pow, neg_div, mul_zero] using hpow.const_mul C
  exact hzero.eventually (gt_mem_nhds hε)

/-- Interacting central-sector estimates at the selected tuple (Proposition 5.42 [`prop:interacting-central-sector`]).
Compact slopes, compact densities and tuning parameters precede the mass
and temperature constants. The source
disc and error constant follow the edge set, and the size cutoff follows
the temperature and edge set. The proof chooses the smallness thresholds
of the proof of Proposition 5.42 [`prop:interacting-central-sector`] before using the sector lower bound, and uses the same
exponential scale for the sector and canonical weights at every tuned output. -/
theorem hmsosCentralAt_of_comparison
    (ksw : KSWDraft.Theorem1Statement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex)
    (hQ : IsCompact Q) (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ)
    (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁)
    (hcomparison : ComparisonAt K hK Q MP C₀ c₀ C₁) :
    CentralAt K hK Q MP C₀ c₀ C₁ := by
  let F := FH K hK
  obtain ⟨W, hW, hweights⟩ :=
    hmsosTunedSectorCompactWeights K hK Q hQ MP C₀ c₀ C₁ hC₀ hc₀ hC₁
  obtain ⟨Δ, cl, Cu, C, β₀, hcl, hCu, hC, hβ₀, hcomparison⟩ :=
    hcomparison W hW
  obtain ⟨b, hb, Nfree, hfree⟩ := freeSectorPartitionLower ksw Q hQ F.shapeConstant
  obtain ⟨βsmall, hdβ⟩ := eventually_atTop.mp
    (eventually_movingScale_mul_lt (C₀ := max C₀ MP.Cd) (C := C)
      (lt_min hc₀ MP.cd_pos) (show 0 < b / 4 by positivity))
  obtain ⟨βweight, hweights⟩ := eventually_atTop.mp hweights
  let βcut := max β₀ (max βsmall βweight)
  refine ⟨(b / 2) / Cu, βcut, by positivity, hβ₀.trans_le (le_max_left _ _), ?_⟩
  intro E
  obtain ⟨r, CE, hr, hCE, hcompare⟩ := hcomparison E
  refine ⟨r, CE / (b / 2), hr, by positivity, fun β hβ hactive => ?_⟩
  obtain ⟨hβ₀', hβsmall, hβweight⟩ : β₀ ≤ β ∧ βsmall ≤ β ∧ βweight ≤ β := by
    simpa only [βcut, max_le_iff] using hβ
  obtain ⟨Ncmp, hcompare⟩ := hcompare β hβ₀' hactive
  obtain ⟨Nsmall, hNsmall⟩ := eventually_atTop.mp
    (eventually_scaleError_mul_lt (C := C) (show 0 < b / 4 by positivity))
  refine ⟨max Nfree (max Ncmp Nsmall), ?_⟩
  intro ξ hξ T hT hN counts hk ρ hρ hd w P htuned
  obtain ⟨hf, hcmp, hsmall⟩ : Nfree ≤ (T.scale : ℕ) ∧
      Ncmp ≤ (T.scale : ℕ) ∧ Nsmall ≤ (T.scale : ℕ) := by
    simpa only [max_le_iff] using hN
  have hCeN : C * Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ) < b / 4 :=
    hNsmall (T.scale : ℕ) hsmall
  let hξβ := coefficientRgMemSliceParameterRange F hξ β
  let V := coefficientRgCanonicalVolume T
  let bulk := Real.exp (V * (hmsosTunedDressedPressure P + (Δ β ξ ρ w P).re))
  let d := Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)
  let z := hmsosTunedSectorPartition hactive hξβ hT w counts
  let Z := coefficientRgCanonicalPartitionSum (F.slice β) hactive hξβ T hT w
  let hne : Nonempty (RGTorusPerfectEdgeMatching T) := hk.elim fun M _ => ⟨M⟩
  have hbulk : 0 < bulk := Real.exp_pos _
  obtain ⟨v, hv, hvw⟩ := hweights β hβweight hactive ξ hξ ρ hρ w P htuned
  obtain ⟨hmatched, hcharacter, hresponse⟩ :=
    hcompare ξ hξ ρ hρ w P ⟨v, hv, hvw⟩ htuned
  obtain ⟨hZl, hZu⟩ : cl * bulk ≤ Z ∧ Z ≤ Cu * bulk := hmatched T hT hcmp
  obtain ⟨ν, R, hν, hrR, hsource⟩ := hresponse ⟨T, hT⟩
  have hcharacter := hcharacter T hT hcmp counts hk hd
  let cD := hmsosTunedDeterminantCorrection ρ P
  let a := (coefficientRgOrientedFreeWeights ρ).a
  let s := Complex.exp ((V : ℂ) * (Δ β ξ ρ w P + cD + (Real.log a : ℂ)))
  have hs : ‖s‖ = Real.exp (V * ((Δ β ξ ρ w P + cD).re + Real.log a)) := by
    dsimp only [s]
    rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
  have hz := hmsosTunedSectorPartition_lower_of_characterComparison
    hactive hξβ hT w ρ counts hk s hcharacter
  rw [hs] at hz
  have herr : C * (coefficientRgMovingScale (max C₀ MP.Cd) (min c₀ MP.cd) β + d) ≤ b / 2 := by
    dsimp only [d]
    rw [mul_add]
    linarith [hdβ β hβsmall]
  have hshape : rgTorusShapeNorm T ≤ F.shapeConstant :=
    ((F.slice β).bounded_shape T hT).trans (F.shapeConstant_bound β hactive)
  have hleading := mul_le_mul_of_nonneg_left (hfree T hf hshape counts hk ρ hρ hd)
    (Real.exp_pos (V * ((Δ β ξ ρ w P + cD).re +
      Real.log (coefficientRgOrientedFreeWeights ρ).a))).le
  have heq : Real.exp (V * ((Δ β ξ ρ w P + cD).re +
        Real.log (coefficientRgOrientedFreeWeights ρ).a)) *
      (b * Real.exp (V * freeSectorPressure (openDensitySimplexReverse ρ))) = b * bulk := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 1
    apply congrArg Real.exp
    rw [hmsosTunedDressedPressure_eq_free_add_correction htuned, Complex.add_re]
    ring
  rw [heq] at hleading
  have hzl : b / 2 * bulk ≤ z := by
    calc
      b / 2 * bulk =
          b * bulk - b / 2 * bulk := by ring
      _ ≤ _ := sub_le_sub hleading (mul_le_mul_of_nonneg_right herr hbulk.le)
      _ ≤ z := hz
  have hZpos : 0 < Z := (mul_pos hcl hbulk).trans_le hZl
  have hmass : (b / 2) / Cu ≤ z / Z := by
    apply (le_div_iff₀ hZpos).mpr
    calc
      (b / 2) / Cu * Z ≤ (b / 2) / Cu * (Cu * bulk) :=
        mul_le_mul_of_nonneg_left hZu (by positivity)
      _ = b / 2 * bulk := by rw [← mul_assoc, div_mul_cancel₀ _ hCu.ne']
      _ ≤ z := hzl
  refine ⟨hne, ν, R, hν, ?_, hrR, fun A hA => ?_⟩
  · let law := coefficientRgCanonicalLaw (F.slice β) hactive hξβ T hT w hne
    let S (M : RGTorusPerfectEdgeMatching T) := rgTorusPerfectMatchingOrientationCounts M = counts
    let decS : DecidablePred S := fun M =>
      inferInstanceAs (Decidable (rgTorusPerfectMatchingOrientationCounts M = counts))
    calc
      (b / 2) / Cu ≤ z / Z := hmass
      _ = @coefficientRgPMFEventMass _ (centralSectorMatchingFintype T) law S decS := by
        simpa only [z, Z, hmsosTunedSectorPartition, coefficientRgCanonicalPartitionSum] using
          (eventMass_eq_of_normalizedWeight law _ (canonicalWeight_ne_top hactive hξβ hT w)
            (coefficientRgCanonicalLaw_apply (F.slice β) hactive hξβ T hT w hne) S
            (decS := decS)).symm
      _ = _ := congrArg (fun inst => @coefficientRgPMFEventMass _ inst law S decS)
        (Subsingleton.elim _ _)
  · have hA' := hmsosTunedSectorSourceComparison_of_edgePhases hactive hξβ hT w counts hk E A
      (Complex.exp ((R.sourceFunctional E).limit A)) (hsource T hT hcmp A hA)
    change z * _ ≤ CE * d * bulk at hA'
    have hbase : 0 < b / 2 * bulk := mul_pos (by positivity) hbulk
    apply (le_of_mul_le_mul_left ?_ hbase)
    calc
      (b / 2 * bulk) * _ ≤ z * _ := mul_le_mul_of_nonneg_right hzl (norm_nonneg _)
      _ ≤ CE * d * bulk := hA'
      _ = (b / 2 * bulk) * (CE / (b / 2) * d) := by
        field_simp [hb.ne']

/-- From the universal tuned-sector comparison and the external input, recover the
original central-sector leaf (Proposition 5.42 [`prop:interacting-central-sector`]). -/
theorem hmsosInteractingCentralSectorLeaf_of_inputs
    (h : HmsosInteractingCentralSectorInputs) : HmsosInteractingCentralSectorLeaf := by
  intro K hK Q hQ MP C₀ c₀ C₁ hC₀ hc₀ hC₁
  exact hmsosCentralAt_of_comparison h.ksw K hK Q hQ MP C₀ c₀ C₁ hC₀ hc₀ hC₁
    (h.comparison K hK Q hQ MP C₀ c₀ C₁ hC₀ hc₀ hC₁)

end

end TiltedIsing.Impl.Transfer

end
