-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneSharedAtoms
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedContractionReserve
import all TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanePretrimPrice

/-! # Positive-depth size propagation on the grouped plane rows -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1

/-- The signed grouped successor preserves the ordinary size cap at
positive depth once the restored contacts fit the reserved fraction.
The degree and activity reserves work on either of the two trajectories. -/
theorem selectedStagedPlaneSuccessor_of_smallMass_and_atomPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ ρ₀ ε : ℝ, 0 < ρ₀ ∧ 0 < ε ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z z' : ℂ) (j : ℕ) (ρ : ℝ)
      (v : ∀ q : SectorWord 0, VM q.1 0) (A : NativePositionLocalLabel 0 → ℂ) (x : ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let U := finiteWindowOrdinaryAsPlaneWords v
      let R := stagedScale j
      let ζ := 1+z'
      let σ := ENNReal.ofReal ((2 : ℝ)^(-(3/4 : ℝ)))
      let mass (k : ℕ) (u : ∀ q : SectorWord 0, VM q.1 0) :=
        nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ
          (stagedScale k) (stagedScale k) (fun q => selectedPlaneDirections ∘ q.2.1) u
      let weight (l : NativePositionLocalLabel 0) :=
        ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2) (nativePositionLocalWordLabels.directions 0 l))
      0 < j → ρ₀ ≤ ρ → ‖z‖ < 1/4 → ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 201/200 →
      x ≤ ENNReal.ofReal ε → mass j v ≤ x →
      (∀ q, ¬ 3 ≤ q.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1) →
        ∃ c, v q = VectorMeasure.dirac 0 c) →
      (∑ l, weight l * ‖A l‖ₑ) ≤ (1-σ)*x →
      ∃ v' : ∀ q : SectorWord 0, VM q.1 0,
        StagedOrdinaryGroupedPlaneStep D z ζ j U A v' ∧
        (∀ q, q.1 = 0 → v' q = 0) ∧ mass (j+1) v' ≤ x ∧
        ∀ q, ¬ 3 ≤ q.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1) →
          v' q = VectorMeasure.dirac 0 (v' q univ) := by
  classical
  obtain ⟨B,Γ,κ₀,C,hB,hΓ,hκ₀,hC,Hrows⟩ := finiteWindowStagedPlaneRows_mass_le_of_sharedAtoms P
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hκ hCap
  let θ : ℝ := 2*(B/Γ)
  let t := ENNReal.ofReal θ
  let T : ℝ := 32*(1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)
  have hθ : 0 < θ := by have := zero_lt_one.trans_le hΓ; dsimp [θ]; positivity
  have hT : 0 ≤ T := by
    simp only [T, nativePositionPlaneTrimCost, Nat.one_ne_zero, Nat.reduceEqDiff, ite_false]
    positivity
  have hCt : C*t ≠ ⊤ := ENNReal.mul_ne_top hC.ne ENNReal.ofReal_ne_top
  obtain ⟨ρ₀,ε₀,hρ₀,hε₀,Hsize⟩ := stagedPlaneSize_branchMass_le Γ (C*t).toReal T
    (zero_le_one.trans hΓ) ENNReal.toReal_nonneg hT
  let ε : ℝ := min ε₀ ((4*θ)⁻¹)
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  refine ⟨max ρ₀ (16*Real.sqrt Γ),ε,hρ₀.trans_le (le_max_left ..),hε,?_⟩
  intro i z z' j ρ v A x D U R ζ σ mass weight hj hρ hz hζ hDiv hx hv hAtoms hA
  have hρpos : 0 < ρ := hρ₀.trans_le ((le_max_left ..).trans hρ)
  have hX : x < ⊤ := hx.trans_lt ENNReal.ofReal_lt_top
  have hSmall : t*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hTwo : 2*x ≤ ENNReal.ofReal (2*ε) := by
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat]
      exact mul_le_mul' le_rfl hx
    refine (mul_le_mul' le_rfl hTwo).trans ?_
    rw [show t = ENNReal.ofReal θ from rfl, ← ENNReal.ofReal_mul hθ.le]
    have hεθ := (le_div_iff₀ (by positivity : 0 < 4*θ)).mp
      (show ε ≤ 1/(4*θ) by rw [one_div]; exact min_le_right ..)
    have h := ENNReal.ofReal_le_ofReal (show θ*(2*ε) ≤ (2 : ℝ)⁻¹ by
      norm_num
      nlinarith only [hεθ])
    rwa [ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)), ENNReal.ofReal_ofNat] at h
  have hBranches := Hsize ρ ((le_max_left ..).trans hρ) x
    (hx.trans (ENNReal.ofReal_le_ofReal (min_le_left ..)))
  have hTrim :
      (32 : ℝ≥0∞) * ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2) =
        ENNReal.ofReal T := by
    dsimp only [T]
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (32 : ℝ)), ENNReal.ofReal_ofNat]
  have hσ : σ ≤ 1 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_one
    exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le
  have hTotal :
      (51/100 : ℝ≥0∞)*x +
        (32 * ENNReal.ofReal (1 + nativePositionPlaneTrimCost κ 1 + nativePositionPlaneTrimCost κ 2)) *
          (ENNReal.ofReal (16*Γ/ρ^2)*x + C*t*(2*x)^2) + (∑ l, weight l * ‖A l‖ₑ) ≤ x := by
    rw [hTrim, ← ENNReal.ofReal_toReal hCt]
    refine (add_le_add hBranches hA).trans_eq ?_
    rw [← add_mul, add_comm σ, tsub_add_cancel_of_le hσ, one_mul]
  have hRows := Hrows i z z' j κ ρ v A x hκ hCap ((le_max_right ..).trans hρ)
    hz hζ hDiv hX hv hSmall (fun _ => hAtoms)
  have hRows' := hRows.trans (by
    simpa only [ite_eq_right hj.ne'] using hTotal)
  exact finiteWindowStagedPlaneSuccessor_of_commonAtoms_and_rowMass D z ζ j κ ρ hκ.le hρpos
    U A x hX hRows'

/-- The common inputs and restored atoms determine the signed grouped
table. Thus a successor produced under one mass cap can be used when
the same step is later priced with a larger cap. -/
theorem StagedOrdinaryGroupedPlaneStep.unique
    {D : AdaptedInfraredCutoffData} {z ζ : ℂ} {j : ℕ} {U : SelectedPlaneWords}
    {A : NativePositionLocalLabel 0 → ℂ} {v v' : ∀ q : SectorWord 0, VM q.1 0}
    (hv : StagedOrdinaryGroupedPlaneStep D z ζ j U A v)
    (hv' : StagedOrdinaryGroupedPlaneStep D z ζ j U A v') :
    v = v' := by
  funext p
  apply VectorMeasure.ext
  intro E hE
  exact (hv p E hE).unique (hv' p E hE)

/-- The incoming grouped table supplies its own ordinary pretrim
envelope at the same spatial exponent, including at the seed. -/
theorem finiteWindowStagedPlaneCut_mass_le_of_incomingMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, ∃ C : ℝ≥0∞, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ C < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a ρ : ℝ) (j : ℕ)
        (v : ∀ q : SectorWord 0, VM q.1 0) (x : ℝ≥0∞),
        let D := packet7C3SelectedChart P i
        let R := stagedScale j
        let U := finiteWindowOrdinaryAsPlaneWords v
        let t := ENNReal.ofReal (2*(B/Γ))
        let I := Σ r, FiniteWindowGroupedCutIndex r
        let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
        let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
        let row (p : I) := finiteWindowGroupedOrdinaryCutAt
          (nativePositionShellGeometryPAtRatio D j z) U p.2
        0 ≤ κ → κ ≤ κ₀ → ‖z‖ < 1/4 → 0 < a → 0 < ρ →
        a+ρ/4 ≤ ρ → Γ ≤ (ρ/4)^2 → a+4*Real.sqrt Γ ≤ ρ →
        x < ⊤ → t*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
        nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ R R
          (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ x →
        nativeJetPlaneFamilyMass (fun p => (K p).degree) κ a R R dirs row ≤ 2*x+C*t*(2*x)^2 := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,C,hC,H⟩ := finiteWindowGroupedOrdinaryCut_planeMass_le_of_wordPrice P
  refine ⟨B,Γ,κ₀,C,hB,hΓ,hκ₀,hC,?_⟩
  intro i z κ a ρ j v x D R U t I K dirs row hκ hκ₀ hz ha hρ hDegree hGram hConnected
    hx hSmall hMass
  obtain ⟨hFinite,hActivity⟩ := ordinaryPlaneWordMass_activity_le κ ρ hρ j v x hx hMass
  have h := H i z κ a ρ j hκ hκ₀ hz ha hρ hDegree hGram hConnected
    U (ordinaryPlaneWordMass κ j v) hFinite
    (fun _ p k => (ordinaryPlaneWordMass_allocated κ j v p k).symm.le)
    ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hActivity)).trans hSmall)
  exact h.trans (by gcongr)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
