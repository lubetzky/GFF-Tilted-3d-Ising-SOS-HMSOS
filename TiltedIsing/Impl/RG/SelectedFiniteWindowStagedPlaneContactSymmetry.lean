-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySlopeSymmetry
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySlopeSymmetry
import TiltedIsing.Impl.RG.SelectedFiniteWindowSeedSymmetryClosure
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedAuxiliaryMeshLimits
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPreparedJet
import all TiltedIsing.Impl.Reference.SelectedOrdinaryRotation
import all TiltedIsing.Impl.Reference.SelectedOrdinaryMomentumAction

/-! # Signed mass and slope cancellations on the staged plane rows -/

public section

open Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The auxiliary ordinary mesh has zero diagonal mass at every evaluation
period where its lifted seed has the quarter-turn symmetry. -/
theorem finiteWindowOrdinary_meshMass_eq_zero_of_seedQuarterTurn
    (w : Window) (g B : ℝ) (hB : 0 < B) (j : ℕ) (ω : ℤˣ)
    (hSeed : nativeQuarterTurnAction (packet7InitialRadius_pos w.D) hB (seed w g B) =
      seed w g B) :
    nativePositionQuadraticMeshRead (packet7InitialRadius w.D) B ω none (ordinary w g j B) = 0 := by
  let c := packet7InitialRadius w.D
  let P := packet7C3Parameters w.D
  have hc : 0 < c := packet7InitialRadius_pos w.D
  let V := ordinary w g j B
  have hQ := ordinary_momentumAction_eq_of_seed w g B nativeQuarterTurnPerm
    (nativeQuarterTurn_mem_irModes hc hB) (Equiv.refl ℤˣ) (fun ω => Complex.I * ((ω : ℤ) : ℂ))
    (native_dispersion_nativeQuarterTurn P B) (nativeQuarterTurn_covariance P hc hB) hSeed j
  rw [nativePositionQuadraticMeshRead_eq_finiteLocalValues]
  exact finiteNu_eq_zero_of_quarterTurn V ω (fun n =>
    twoPointKernel_eq_phase_of_momentumAction nativeQuarterTurnPerm
      (nativeQuarterTurn_mem_irModes hc hB) (Equiv.refl ℤˣ) (fun ω => Complex.I * ((ω : ℤ) : ℂ))
      V hQ n ω)

/-- The six signed quadratic mesh limits annihilate the diagonal mass and
give the two chiral slope relations on the actual grouped plane contact
block. Both normalized slopes use the same outgoing divisor. -/
theorem finiteWindowAuxiliaryPlaneContact_symmetries_of_quadraticMeshLimits
    (w : Window) (hL : 1 ≤ w.L) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords) :
    let Side := {S : ℝ // 0 < S}
    let l : Filter Side := comap Subtype.val atTop
    let c := packet7InitialRadius w.D
    let Q := packet7C3Parameters w.D
    let ζ := 1 + zAt w g (j+1)
    let ω (χ : Bool) : ℤˣ := if χ then 1 else -1
    let lab (χ : Bool) (axis : Option (Fin 2)) : NativePositionLocalLabel 0 :=
      .inl (nativePositionLocalPairColors χ, axis.map (fun i => (1,i)))
    let A (χ : Bool) (axis : Option (Fin 2)) :=
      ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D (zAt w g j) 1 j U (lab χ axis) p
    let D (χ : Bool) (axis : Option (Fin 2)) :=
      ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D (zAt w g j) ζ j U (lab χ axis) p
    (∀ χ axis, Tendsto (fun S : Side =>
      nativePositionQuadraticMeshRead c S.val (ω χ) axis (ordinary w g (j+1) S.val)) l
      (𝓝 ((if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
        else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)) * A χ axis))) →
    (∀ χ, D χ none - finiteWindowKineticContacts (zAt w g (j+1)) 0 (lab χ none) = 0) ∧
    (∀ χ, D χ (some 0) = (-Complex.I * (if χ then 1 else -1)) * D χ (some 1)) ∧
    D false (some 1) = -D true (some 1) := by
  intro Side l c Q ζ ω lab A D hMesh
  letI : l.NeBot := comap_val_atTop_neBot
  have hSeed := finiteWindowAuxiliarySeed_eventually_symmetries w hL g
  refine ⟨?_, ?_⟩
  · intro χ
    have hZero : Tendsto (fun S : Side =>
        nativePositionQuadraticMeshRead c S.val (ω χ) none (ordinary w g (j+1) S.val)) l (𝓝 0) :=
      tendsto_const_nhds.congr' (hSeed.mono fun S h =>
        (finiteWindowOrdinary_meshMass_eq_zero_of_seedQuarterTurn w g S.val S.property (j+1) (ω χ) h.1).symm)
    have hA : A χ none = 0 := by
      have h := tendsto_nhds_unique (hMesh χ none) hZero
      change (((c/2) * Q.sqrtDisc : ℝ) : ℂ) * A χ none = 0 at h
      exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr
        (mul_pos (half_pos (packet7InitialRadius_pos w.D)) Q.sqrtDisc_pos).ne')
    have hD : D χ none = ζ⁻¹ * A χ none := by
      dsimp only [D, A, finiteWindowGroupedPlaneOrdinaryContact]
      have hDegree : nativePositionLocalWordLabels.degree 0 (lab χ none) / 2 = 1 := by
        cases χ <;> decide
      simp_rw [nativePositionContactAmplitude_eq_rescale _ _ _ ζ, hDegree, pow_one, tsum_mul_left]
    rw [hD, hA, mul_zero]
    change 0 - (0 : ℂ) = 0
    exact sub_zero 0
  · exact finiteWindowAuxiliaryPlaneSlopes_symmetries_of_meshLimits w g j U hSeed
      (fun χ axis => hMesh χ (some axis))

/-- The actual reserved auxiliary rows give the signed mass, rotation
and reflection cancellations of their grouped plane contacts. -/
theorem selectedStagedPlaneContacts_symmetries_of_auxiliaryState
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ ρplus L : ℝ)
      (hL : 0 < L) (M j : ℕ) (t : ℝ≥0∞)
      (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
      let z := zAt w g j
      let z' := zAt w g (j+1)
      let R := stagedScale j
      let U := finiteWindowOrdinaryAsPlaneWords v
      let B (lab : NativePositionLocalLabel 0) :=
        ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z (1+z') j U lab p
      let A (lab : NativePositionLocalLabel 0) := B lab - finiteWindowKineticContacts z' 0 lab
      let slope (χ : Bool) (ax : Fin 2) := B (nativePositionKineticLabel χ ax)
      1 ≤ L → 0 < κ → κ < κ' → κ' ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ → ρ ≤ ρplus →
      ‖z‖ < 1/4 → t < ⊤ → ENNReal.ofReal θ * (2*t) ≤ 1/2 →
      StagedOrdinaryAuxiliaryState w g κ ρ ρplus j t u v →
      nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ' ρ R R
        (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ t →
      (∀ᶠ S : ℝ in atTop, scalarPart (ordinary w g j S) = 0) → VacLog w g j →
      (∀ χ, A (.inl (nativePositionLocalPairColors χ, none)) = 0) ∧
      (∀ χ, slope χ 0 = (-Complex.I * (if χ then 1 else -1)) * slope χ 1) ∧
      slope false 1 = -slope true 1 := by
  obtain ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,HL⟩ := selectedStagedAuxiliary_quadraticMeshLimits_of_state P
  refine ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,?_⟩
  intro i g κ κ' ρ ρplus L hL M j t u v w z z' R U B A slope hLarge hκ hRes hκ₀' hρ hρplus
    hz ht hSmall hState hPlane hScalar hVac
  apply finiteWindowAuxiliaryPlaneContact_symmetries_of_quadraticMeshLimits w hLarge g j U
  intro χ axis
  have H := HL i g κ κ' ρ ρplus L hL M j t u v hκ hRes hκ₀' hρ hρplus hz ht hSmall hState hPlane hScalar hVac
  cases χ
  · have hSign : decide ((-1 : ℤˣ) = 1) = false := by decide
    simpa only [Bool.false_eq_true, ite_false, hSign] using H (-1) axis
  · simpa only [ite_true, decide_true] using H 1 axis

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
