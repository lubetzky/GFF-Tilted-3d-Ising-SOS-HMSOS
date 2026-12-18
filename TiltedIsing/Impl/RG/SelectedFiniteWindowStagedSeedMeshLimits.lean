-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryFirstState
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedAuxiliaryMeshLimits
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryFirstState
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedGroupedQuarticRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftCharge
import TiltedIsing.Impl.Reference.PositionOrdinarySeedNeutral
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit

/-! # Signed first-shell contact reads from the compensated seed -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The compensated seed rows give the first auxiliary quadratic and
quartic mesh limits on the same signed cuts. -/
theorem selectedStagedAuxiliary_localMeshLimits_of_seedFibres
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ L : ℝ)
      (hL : 0 < L) (M : ℕ) (bSeed bPlane : ℝ≥0∞)
      (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
      let z := zAt w g 0
      let c := packet7InitialRadius w.D
      let Q := packet7C3Parameters w.D
      let Side := {S : ℝ // 0 < S}
      let l : Filter Side := comap Subtype.val atTop
      let V := finiteWindowOrdinaryAsPlaneWords v
      let t := bSeed+bPlane
      0 < κ → κ < κ' → κ' ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      ‖z‖ < 1/4 → t < ⊤ → ENNReal.ofReal θ * (2*t) ≤ 1/2 →
      FiniteWindowCompensatedPlaneSeedFibres w g v →
      (∀ q, q.1 = 0 → v q = 0) →
      nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ' ρ 1 1
        (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ bPlane →
      (∃ E : PlaneInputIndex → ℝ≥0∞, (∀ p, E p < ⊤) ∧
        (∑' p, envelopeActivity ρ 1 0 E p) ≤ bSeed ∧
        (∀ᶠ S : Side in l, ∀ p, WordMassAt w κ 0 S.val S.property (u S.val) p ≤ E p)) →
      (∀ᶠ S : Side in l, FiniteWindowCompensatedSeedFibres w g S.val S.property (u S.val) ∧
        let R := nativeReceivingLowModeProjection c S.val 0
        let X := gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) S.val z (ordinary w g 0 S.val)
        ∀ k, HasSum (fun p : SelectedScalarInputWord => (basis _).coord k
          (R (finiteWindowTransferWord ⟨w.D,S.val,S.property,w.M⟩ (Prod.fst ∘ p.2)
            (selectedPlaneDirections ∘ p.2) Fin.elim0 (u S.val ⟨p.1.val,p.2,Fin.elim0⟩))))
          ((basis _).coord k (R X))) →
      VacLog w g 0 →
      (∀ (ω : ℤˣ) (axis : Option (Fin 2)),
        let lab : NativePositionLocalLabel 0 :=
          .inl (nativePositionLocalPairColors (decide (ω = 1)), axis.map fun i => (1,i))
        let J : ℂ := if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
          else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)
        Tendsto (fun S : Side => nativePositionQuadraticMeshRead c S.val ω axis
          (ordinary w g 1 S.val)) l
          (𝓝 (J * ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z 1 0 V lab p))) ∧
      Tendsto (fun S : Side => (finiteLocalValues c S.val (ordinary w g 1 S.val)).quartic) l
        (𝓝 ((Q.sqrtDisc : ℂ)^2 * ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z 1 0 V
          (.inr nativePositionLocalQuarticColors) p)) := by
  obtain ⟨κS,hκS,HS⟩ := finiteWindowAuxiliaryGroupedSeed_tendsto_of_signedFibres D₀
  obtain ⟨θ,Γ,κM,hθ,hΓ,hκM,HM⟩ := selectedStagedAuxiliary_localMeshLimits_of_maskedRows P
  refine ⟨θ,Γ,min κS κM,hθ,hΓ,lt_min hκS hκM,?_⟩
  intro i g κ κ' ρ L hL M bSeed bPlane u v w z c Q Side l V t
    hκ hκκ' hκ₀ hρΓ hz ht hSmall hSeed hZero hPlane hEnv hRows hVac
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 16)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  obtain ⟨E,hEF,hE,hDom⟩ := hEnv
  have hDiff := HS w rfl g κ ρ hκ.le (hκκ'.le.trans (hκ₀.trans (min_le_left ..)))
    hρ u v (hRows.mono fun _ h => h.1) hSeed
  have hPlaneFin : bPlane < ⊤ := le_add_self.trans_lt ht
  have hMoving := seedMovingWords_of_massLimit w κ κ' ρ ρ hκ.le hκκ'.le hρ le_rfl u v
    E hEF bSeed bPlane hPlaneFin hE hDom hZero hPlane hDiff
  exact HM i g κ κ' ρ L hL M 0 t u v hκ hκκ' (hκ₀.trans (min_le_right ..)) hρΓ hz ht hSmall
    hMoving (hRows.mono fun _ h => h.2)
    (by simpa only [stagedScale, pow_zero, inv_one] using hPlane.trans le_add_self)
    (.of_forall (finiteWindowOrdinary_zero_scalarPart w g)) hVac

/-- The signed compensated seed fibres supply the first six quadratic
mesh limits. The finite-period receiving read uses the depth-zero mask,
and the plane value uses the same grouped cuts as the stopped recurrence. -/
theorem selectedStagedAuxiliary_quadraticMeshLimits_of_seedFibres
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ κ' ρ L : ℝ)
      (hL : 0 < L) (M : ℕ) (bSeed bPlane : ℝ≥0∞)
      (u : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v : ∀ q : SectorWord 0, VM q.1 0),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
      let z := zAt w g 0
      let c := packet7InitialRadius w.D
      let Q := packet7C3Parameters w.D
      let Side := {S : ℝ // 0 < S}
      let l : Filter Side := comap Subtype.val atTop
      let V := finiteWindowOrdinaryAsPlaneWords v
      let t := bSeed+bPlane
      0 < κ → κ < κ' → κ' ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      ‖z‖ < 1/4 → t < ⊤ → ENNReal.ofReal θ * (2*t) ≤ 1/2 →
      FiniteWindowCompensatedPlaneSeedFibres w g v →
      (∀ q, q.1 = 0 → v q = 0) →
      nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ' ρ 1 1
        (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ bPlane →
      (∃ E : PlaneInputIndex → ℝ≥0∞, (∀ p, E p < ⊤) ∧
        (∑' p, envelopeActivity ρ 1 0 E p) ≤ bSeed ∧
        (∀ᶠ S : Side in l, ∀ p, WordMassAt w κ 0 S.val S.property (u S.val) p ≤ E p)) →
      (∀ᶠ S : Side in l, FiniteWindowCompensatedSeedFibres w g S.val S.property (u S.val) ∧
        let R := nativeReceivingLowModeProjection c S.val 0
        let X := gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) S.val z (ordinary w g 0 S.val)
        ∀ k, HasSum (fun p : SelectedScalarInputWord => (basis _).coord k
          (R (finiteWindowTransferWord ⟨w.D,S.val,S.property,w.M⟩ (Prod.fst ∘ p.2)
            (selectedPlaneDirections ∘ p.2) Fin.elim0 (u S.val ⟨p.1.val,p.2,Fin.elim0⟩))))
          ((basis _).coord k (R X))) →
      VacLog w g 0 →
      ∀ (ω : ℤˣ) (axis : Option (Fin 2)),
        let lab : NativePositionLocalLabel 0 :=
          .inl (nativePositionLocalPairColors (decide (ω = 1)), axis.map fun i => (1,i))
        let J : ℂ := if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I
          else ((((c/2) * Q.sqrtDisc) : ℝ) : ℂ)
        Tendsto (fun S : Side => nativePositionQuadraticMeshRead c S.val ω axis
          (ordinary w g 1 S.val)) l
          (𝓝 (J * ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D z 1 0 V lab p)) := by
  obtain ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,H⟩ := selectedStagedAuxiliary_localMeshLimits_of_seedFibres P D₀
  refine ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,?_⟩
  intro i g κ κ' ρ L hL M bSeed bPlane u v w z c Q Side l V t
    hκ hκ' hκ₀' hρΓ hz ht hSmall hSeed hZero hPlane hEnv hRows hVac
  exact (H i g κ κ' ρ L hL M bSeed bPlane u v hκ hκ' hκ₀' hρΓ hz ht hSmall
    hSeed hZero hPlane hEnv hRows hVac).1

/-- The actual lifted seed remains flavour neutral after signed grouping.
The bare rows use the chirality selection rule and the compensation rows
are diagonal pairs. -/
theorem finiteWindowCompensatedPlaneSeedFibres_neutral
    (w : Window) (g : ℝ) (v : ∀ q : SectorWord 0, VM q.1 0)
    (hv : FiniteWindowCompensatedPlaneSeedFibres w g v) :
    ∀ q : SectorWord 0, PlaneFlavourNeutral w.D (Prod.fst ∘ q.2.1) ∨ v q = 0 := by
  classical
  let X (k n : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) :=
    (lift w (n+1) Fin.elim0 β (.inl ⟨0,by omega⟩)).plane.map
      (fun x => (packet7InitialRadius w.D/2) • x)
  let U := auxiliaryCompensatedPlaneSeed w.D g (zAt w g 0) X
  have hRow (a : AuxiliaryCompensatedWord)
      (ha : ¬ PlaneFlavourNeutral w.D (auxiliaryCompensatedColors a)) : U a = 0 := by
    rcases a with ⟨k,n,β⟩ | χ
    · change ¬ PlaneFlavourNeutral w.D β at ha
      have h : ¬ ∀ ω : Bool,
          (∑ i, if (β i).1 = ω then (if (β i).2 then (1 : ℤ) else -1) else 0) = 0 :=
        fun H => ha (planeFlavourNeutral_of_retainedChiralityCharge w.D β H)
      push Not at h
      obtain ⟨ω,hω⟩ := h
      letI nonemptyVertices : Nonempty (Fin ((n+1)+0)) := ⟨⟨0,by omega⟩⟩
      have hLift := finiteWindowLift_plane_eq_zero_of_chiralityCharge (r := n+1) (q := 0)
        w Fin.elim0 β (.inl ⟨0,by omega⟩) ω hω
      have hX : X k n β = 0 := by
        change ((lift w (n+1) Fin.elim0 β (.inl ⟨0,by omega⟩)).plane.map _) = 0
        rw [hLift, VectorMeasure.map_zero]
      change auxiliaryPositiveBareWordFactor w.D g (zAt w g 0) k n β • X k n β = 0
      rw [hX, smul_zero]
    · exfalso
      apply ha
      have hCol : auxiliaryCompensatedColors (.inr χ) =
          nativePositionLocalPairColors (decide (χ = 1)) := by
        funext k
        fin_cases k <;> rfl
      rw [hCol]
      exact planeFlavourNeutral_localPairColors w.D _
  intro q
  by_cases h : PlaneFlavourNeutral w.D (Prod.fst ∘ q.2.1)
  · exact Or.inl h
  · right
    apply VectorMeasure.ext
    intro F hF
    have hs := hv q F hF
    have hz (a : auxiliaryCompensatedSectorWord ⁻¹' {q}) :
        U a.val = 0 := by
      apply hRow
      have ha : auxiliaryCompensatedSectorWord a.val = q := a.property
      change ¬ PlaneFlavourNeutral w.D (Prod.fst ∘ (auxiliaryCompensatedSectorWord a.val).2.1)
      rwa [ha]
    have hzSum : HasSum (fun a : auxiliaryCompensatedSectorWord ⁻¹' {q} =>
        (cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
          (show auxiliaryCompensatedSectorWord a.val = q from a.property)) (U a.val)) F) 0 := by
      convert (hasSum_zero : HasSum (fun _ : auxiliaryCompensatedSectorWord ⁻¹' {q} => (0 : ℂ)) 0)
        using 1
      funext a
      have hCast (p q : SectorWord 0) (h : p = q) :
          cast (congrArg (fun y : SectorWord 0 => VM y.1 0) h) (0 : VM p.1 0) = 0 := by
        subst q
        rfl
      rw [hz a]
      exact congrArg (fun μ : VM q.1 0 => μ F)
        (hCast (auxiliaryCompensatedSectorWord a.val) q a.property)
    exact hs.unique hzSum

/-- The second quadratic mesh coordinate on the positive chirality is
the undivided auxiliary kinetic stencil, with the same grouped plane limit. -/
theorem finiteWindowStagedKineticLimit_of_canonicalMeshLimit
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords) :
    let Side := {S : ℝ // 0 < S}
    let l : Filter Side := comap Subtype.val atTop
    let c := packet7InitialRadius w.D
    let Δ : ℂ := (packet7C3Parameters w.D).sqrtDisc
    let z := zAt w g j
    let lab := nativePositionKineticLabel true 1
    let A (ζ : ℂ) := finiteWindowGroupedPlaneOrdinaryContact w.D z ζ j U lab
    Tendsto (fun S : Side => nativePositionQuadraticMeshRead c S.val 1 (some 1)
      (ordinary w g (j+1) S.val)) l (𝓝 ((Δ * Complex.I) * (∑' p, A 1 p))) →
    Tendsto (fun B : ℝ => nativeKineticTestTwo c B (ordinary w g (j+1) B))
      atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead w.D z j U p)) := by
  intro Side l c Δ z lab A hMesh
  have hValue : (∑' p, finiteWindowGroupedKineticPlaneRead w.D z j U p) =
      (Δ * Complex.I) * ∑' p, A 1 p := by
    change (∑' p, Δ * (Complex.I * A 1 p)) = _
    simp only [tsum_mul_left, mul_assoc]
  rw [hValue]
  apply (tendsto_comap'_iff (i := (Subtype.val : Side → ℝ))
    ((eventually_gt_atTop (0 : ℝ)).mono fun B hB => ⟨⟨B,hB⟩,rfl⟩)).mp
  refine hMesh.congr fun S => ?_
  simp only [Function.comp_apply, nativeKineticTestTwo_eq_grad,
    nativePositionQuadraticMeshRead_eq_finiteLocalValues, show (1 : Fin 2) ≠ 0 by decide, ite_false]

/-- The canonical quadratic mesh limit cancels the restored kinetic atom
at the actual outgoing divisor. This also applies to the seed step. -/
theorem finiteWindowStagedCanonicalContact_sub_kinetic_eq_of_meshLimit
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords) :
    let Side := {S : ℝ // 0 < S}
    let l : Filter Side := comap Subtype.val atTop
    let c := packet7InitialRadius w.D
    let Δ : ℂ := (packet7C3Parameters w.D).sqrtDisc
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let lab := nativePositionKineticLabel true 1
    let A (ζ : ℂ) := finiteWindowGroupedPlaneOrdinaryContact w.D z ζ j U lab
    Tendsto (fun S : Side => nativePositionQuadraticMeshRead c S.val 1 (some 1)
      (ordinary w g (j+1) S.val)) l (𝓝 ((Δ * Complex.I) * (∑' p, A 1 p))) →
    (∑' p, A (1+z') p) - finiteWindowKineticContacts z' 0 lab = 0 := by
  intro Side l c Δ z z' lab A hMesh
  have hLimit := finiteWindowStagedKineticLimit_of_canonicalMeshLimit w g j U hMesh
  have hRatio := finiteWindowStagedRatio_eq_undividedGroupedContact_of_kineticLimit w g j U hLimit
  have hRaw : (∑' p, A 1 p) = Complex.I * z' := by
    change z' = -(Complex.I * ∑' p, A 1 p) at hRatio
    rw [hRatio]
    linear_combination (∑' p, A 1 p) * Complex.I_sq
  have hNorm (p : Σ r, FiniteWindowGroupedCutIndex r) :
      A (1 + z') p = (1 + z')⁻¹ * A 1 p := by
    dsimp only [A, finiteWindowGroupedPlaneOrdinaryContact]
    rw [nativePositionContactAmplitude_eq_rescale,
      show nativePositionLocalWordLabels.degree 0 lab / 2 = 1 by decide, pow_one]
  apply sub_eq_zero.mpr
  simp_rw [hNorm]
  rw [tsum_mul_left, hRaw]
  simp only [lab, nativePositionKineticLabel, finiteWindowKineticContacts, Fin.cases_zero,
    nativePositionLocalPairColors, Matrix.cons_val_zero, and_self, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, ite_false, mul_one]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
