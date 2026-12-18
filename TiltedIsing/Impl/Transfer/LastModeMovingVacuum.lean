-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeSourceFormula
public import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussian
import TiltedIsing.Impl.Transfer.LastModeMovingDeletedFactor
import TiltedIsing.Impl.Transfer.LastModeStoppedQuadratic

/-! # The discarded Gaussian moment of the actual stopped polynomial -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge

private theorem lastMode_restrict_ordered_diagonalExp {n m : ℕ}
    (h : n = m + 2) (perm : Fin n ≃ Fin (m + 2))
    (e : GeneratorSpace (m + 2) ≃ₗ[ℂ] GeneratorSpace (m + 2))
    (a b : ℂ) (he : ∀ i : Fin (m + 2),
      e (blackVector i) = a • blackVector (perm (Fin.cast h.symm i)) ∧
      e (whiteVector i) = b • whiteVector (perm (Fin.cast h.symm i)))
    (d : Fin n → ℂ) :
    ExteriorAlgebra.map (firstTreeOutputRestriction (Fin.castAdd 2))
      (ExteriorAlgebra.map e.toLinearMap (lastModeCarrierCast h
        (bilinearExp n (Matrix.diagonal d)))) =
      bilinearExp m (Matrix.diagonal fun i => (a * b) * d (perm.symm (Fin.castAdd 2 i))) := by
  subst n
  let R := lastModeDiscardedRestriction rfl e
  have hR : R (bilinearForm (m + 2) (Matrix.diagonal d)) =
      bilinearForm m (Matrix.diagonal fun i => (a * b) * d (perm.symm (Fin.castAdd 2 i))) :=
    lastMode_discardedQuadratic rfl e perm a b he d
  let B := Matrix.diagonal fun i : Fin m => (a * b) * d (perm.symm (Fin.castAdd 2 i))
  change R (bilinearExp (m + 2) (Matrix.diagonal d)) = bilinearExp m B
  calc
    _ = finiteExp (m + 2 + 1) (bilinearForm m B) := by
      simp only [bilinearExp, finiteExp, map_sum, map_smul, map_pow, hR, B]
    _ = _ := (bilinearExp_eq_finiteExp B (by omega)).symm

private theorem lastMode_moving_prod_discarded {n m : ℕ} (χ : Fin n → ℝ)
    (order : Fin (m + 2) ≃ FirstStepConvolutionSlow χ) (f : Fin n → ℂ) :
    (∏ i : Fin m, f (order (Fin.castAdd 2 i)).val) =
      ∏ j ∈ Finset.univ.filter (fun j => 0 < χ j) \
        {(order (Fin.natAdd m 0)).val, (order (Fin.natAdd m 1)).val}, f j := by
  classical
  have hne (i : Fin m) (ω : Fin 2) :
      (order (Fin.castAdd 2 i)).val ≠ (order (Fin.natAdd m ω)).val := by
    intro he
    have hi := congrArg Fin.val (order.injective (Subtype.ext he))
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hi
    omega
  apply Finset.prod_bij (fun i _ => (order (Fin.castAdd 2 i)).val)
  · intro i _
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (order _).property⟩,
      by simp [hne]⟩
  · intro i _ j _ hij
    exact Fin.castAdd_injective _ _ (order.injective (Subtype.ext hij))
  · intro j hj
    obtain ⟨hχ, hj⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨k, hk⟩ := order.surjective ⟨j, (Finset.mem_filter.mp hχ).2⟩
    revert hk
    refine Fin.addCases (fun i hk => ⟨i, Finset.mem_univ _, congrArg Subtype.val hk⟩)
      (fun ω hk => ?_) k
    have hv : (order (Fin.natAdd m ω)).val = j := congrArg Subtype.val hk
    refine (hj ?_).elim
    rw [← hv]
    fin_cases ω <;> simp
  · simp

/-- In the moving first-step coordinates, the scalar coefficient before the
last integration equals the deleted determinant times the normalized
discarded Gaussian moment. The moment acts on the actual first polynomial
with its compensating jet. The coordinate Jacobian leaves only the factor
from the two retained pairs (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastModeMovingStoppedPolynomial_scalar_eq_deletedMoment_of_plateau
    (T : RGTorusShape) (y : Fin 3 → ℂ) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) {m : ℕ}
    (order : Fin (m + 2) ≃ FirstStepConvolutionSlow
      (witnessMovingModeCutoff T y (sourceFastSetup F z)))
    (t Z : ℂ) (ht : t ≠ 0) (htZ : t ^ 2 = (T.scale : ℂ) / Z)
    (X : WitnessMovingRetainedAlgebra T y F z) :
    let P := sourceFastSetup F z
    let χ := witnessMovingModeCutoff T y P
    let p i := torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm i)
    let h := (Fintype.card_congr order.symm).trans (Fintype.card_fin (m + 2))
    let perm := (finCongr h.symm).trans ((Fintype.equivFin _).symm.trans order.symm)
    let e := lastModeMovingFieldChange T perm t ht
    let i (j : Fin m) := (order (Fin.castAdd 2 j)).val
    let sel (ω : Fin 2) := (order (Fin.natAdd m ω)).val
    let ΔD := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgDressedFourierDispersion P) (rgFourierProjection (p (sel 0))) (rgFourierProjection (p (sel 1)))
    χ (sel 0) = 1 → χ (sel 1) = 1 → ΔD ≠ 0 →
    let K := movingSlowQuadraticKernel
      (fun j => t ^ 2 * physicalDressedDispersion P (p (i j))) (fun j => (χ (i j) : ℂ))
    let I :=
      ExteriorAlgebra.map (firstTreeOutputRestriction (Fin.castAdd 2))
        (ExteriorAlgebra.map e.toLinearMap (lastModeCarrierCast h X)) *
      bilinearExp m (movingSlowJetKernel fun j => t ^ 2 * witnessMovingCompensatingJet P (p (i j)))
    grassmannScalarPart 2 (lastModeMovingStoppedPolynomial T y F z h e X) =
      (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
        (Z / (T.scale : ℂ)) ^ 2 * ΔD * movingSlowGaussianDensity K I := by
  intro P χ p h perm e i sel ΔD hp hm hΔ K I
  let f j := physicalDressedDispersion P (p j) / (χ j : ℂ)
  let b := Pi.basisFun ℂ (Fin (2 * (m + 2)))
  let aB := lastModeFourierNormalization T * t
  let aW := t / lastModeFourierNormalization T
  have ha : aB * aW = t ^ 2 := by
    have hnorm : lastModeFourierNormalization T ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    dsimp only [aB, aW]
    field_simp
  have hfree := lastMode_movingFreeFactor_eq_deletedDeterminant_of_plateau T y F z
    (sel 0) (sel 1) hp hm
  change firstStepConvolutionNormalization (P.mu ∘ p) χ *
    (∏ j ∈ Finset.univ.filter (fun j => 0 < χ j) \ {sel 0, sel 1}, f j) = ΔD at hfree
  rw [← lastMode_moving_prod_discarded χ order f] at hfree
  change firstStepConvolutionNormalization (P.mu ∘ p) χ * (∏ j, f (i j)) = ΔD at hfree
  have hprod := right_ne_zero_of_mul (hfree.symm ▸ hΔ)
  have hK : K.det = ∏ j, t ^ 2 * f (i j) := by
    rw [show K = Matrix.diagonal (fun j => t ^ 2 * f (i j)) by
      simp only [K, movingSlowQuadraticKernel, f, mul_div_assoc], Matrix.det_diagonal]
  have hKne : K.det ≠ 0 := by
    rw [hK, Finset.prod_mul_distrib]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ ht) hprod
  let d (k : Fin (Fintype.card (FirstStepConvolutionSlow χ))) := (Fintype.equivFin _).symm k
  let s (k : Fin (Fintype.card (FirstStepConvolutionSlow χ))) :=
    physicalDressedDispersion P (p (d k).val) / (χ (d k).val : ℂ)
  let J (k : Fin (Fintype.card (FirstStepConvolutionSlow χ))) :=
    witnessMovingCompensatingJet P (p (d k).val)
  let R := (ExteriorAlgebra.map (firstTreeOutputRestriction (Fin.castAdd 2))).comp
    ((ExteriorAlgebra.map e.toLinearMap).comp (lastModeCarrierCast h))
  let π := (finCongr h).trans perm
  have he := lastModeMovingFieldChange_spec T perm t ht
  have hidx (j : Fin m) : d (π.symm (Fin.castAdd 2 j)) = order (Fin.castAdd 2 j) := by
    simp [d, π, perm, χ, P]
  have hjet : R (bilinearExp _ (movingSlowJetKernel J)) =
      bilinearExp m (movingSlowJetKernel fun j => t ^ 2 * witnessMovingCompensatingJet P (p (i j))) := by
    change _ = bilinearExp m (Matrix.diagonal _)
    simpa only [R, AlgHom.comp_apply, ha, J, hidx, i, movingSlowJetKernel] using
      lastMode_restrict_ordered_diagonalExp h π e aB aW he J
  have hquad : R (bilinearExp _ (firstStepConvolutionSlowKernel
        (physicalDressedDispersion P ∘ p) χ)) = bilinearExp m K := by
    simpa only [R, AlgHom.comp_apply, ha, s, hidx, i, K, firstStepConvolutionSlowKernel, movingSlowQuadraticKernel,
      Function.comp_apply, mul_div_assoc] using
      lastMode_restrict_ordered_diagonalExp h π e aB aW he s
  have hjac : (LinearMap.toMatrix b b e.toLinearMap).det⁻¹ * K.det =
      (Z / (T.scale : ℂ)) ^ 2 * ∏ j, f (i j) := by
    rw [hK]
    exact lastModeMovingFieldChange_inv_mul_discardedProduct T perm t Z ht htZ (fun j => f (i j))
  change grassmannScalarPart 2 ((_ : ℂ) • firstStepFastBerezinPartial m 2
    (ExteriorAlgebra.map e.toLinearMap (lastModeCarrierCast h
      ((X * bilinearExp _ (movingSlowJetKernel J)) *
        bilinearExp _ (firstStepConvolutionSlowKernel (physicalDressedDispersion P ∘ p) χ))))) = _
  rw [map_smul, smul_eq_mul, lastMode_fastBerezin_scalar_eq_restrict]
  change ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
    firstStepConvolutionNormalization (P.mu ∘ p) χ *
      (LinearMap.toMatrix b b e.toLinearMap).det⁻¹) *
    berezin m (R ((X * bilinearExp _ (movingSlowJetKernel J)) *
      bilinearExp _ (firstStepConvolutionSlowKernel (physicalDressedDispersion P ∘ p) χ))) = _
  rw [map_mul R, map_mul R, hjet, hquad]
  change _ * berezin m (I * bilinearExp m K) = _
  have hmoment : berezin m (I * bilinearExp m K) = K.det * movingSlowGaussianDensity K I := by
    rw [movingSlowGaussianDensity]
    field_simp
  rw [hmoment]
  calc
    _ = (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
        firstStepConvolutionNormalization (P.mu ∘ p) χ *
        ((Z / (T.scale : ℂ)) ^ 2 * ∏ j, f (i j)) *
        movingSlowGaussianDensity K I := by
          rw [← hjac]
          ring
    _ = _ := by
      rw [← hfree]
      ring

/-- Physical momentum at a discarded positive-cutoff coordinate. -/
noncomputable def LastModeMovingCoordinates.discardedMomentum
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (j : Fin S.discarded) : ℝ × ℝ :=
  torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm
    (S.order (Fin.castAdd 2 j)).val)

/-- The first polynomial after setting the selected fields to zero and
inserting the moving compensating jet, in the stopping field units. -/
noncomputable def LastModeMovingCoordinates.discardedInteraction
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (F : Finset FirstSourceEdge)
    (A : CoefficientRgFiniteSource F) : Algebra S.discarded :=
  let P := sourceFastSetup S.family S.member
  let h := (Fintype.card_congr S.order.symm).trans (Fintype.card_fin (S.discarded + 2))
  let perm := (finCongr h.symm).trans ((Fintype.equivFin _).symm.trans S.order.symm)
  let e := lastModeMovingFieldChange T perm S.scale S.scale_ne
  ExteriorAlgebra.map (firstTreeOutputRestriction (Fin.castAdd 2))
    (ExteriorAlgebra.map e.toLinearMap (lastModeCarrierCast h (S.firstPolynomial D β ξ hT w F A))) *
  bilinearExp S.discarded (movingSlowJetKernel fun j =>
    S.scale ^ 2 * witnessMovingCompensatingJet P (S.discardedMomentum j))

/-- The normalized moment of the compensated first polynomial on the
discarded positive-cutoff modes of the moving stopping coordinates. -/
noncomputable def LastModeMovingCoordinates.discardedMoment
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (F : Finset FirstSourceEdge)
    (A : CoefficientRgFiniteSource F) : ℂ :=
  let P := sourceFastSetup S.family S.member
  let χ := witnessMovingModeCutoff T y P
  let K := movingSlowQuadraticKernel
    (fun j => S.scale ^ 2 * physicalDressedDispersion P (S.discardedMomentum j))
    (fun j => (χ (S.order (Fin.castAdd 2 j)).val : ℂ))
  movingSlowGaussianDensity K (S.discardedInteraction D β ξ hT w F A)

/-- Assign the actual discarded modes to their matched outer shell charts.
This identifies the Gaussian in the zero-source discarded moment with the
outer matched cutoff and dispersion, in the same stopping field units
(§5.4.3 [`sec:physical-matching`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingDiscardedMoment_eq_outerShell_of_profile
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori}
    {w : LiquidHoneycombWeights} {y : Fin 3 → ℂ} {Dk : FourierTorus → ℂ} {δ : ℝ}
    {M : LastModeMatchedDispersion β w Dk δ} (S : LastModeMovingCoordinates T y)
    (F : Finset FirstSourceEdge)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi) :
    ∃ ω : Fin S.discarded → Fin 2,
      let q j := physicalTorusChartDifference (S.discardedMomentum j) (M.infrared.shell.p (ω j))
      (∀ j, 0 < adaptedInfraredCutoff M.infrared 0 (q j)) ∧
      S.discardedMoment D β ξ hT w F 0 =
        movingSlowGaussianDensity (movingSlowQuadraticKernel
          (fun j => S.scale ^ 2 * localDispersion M.infrared.shell (ω j) (q j))
          (fun j => (adaptedInfraredCutoff M.infrared 0 (q j) : ℂ)))
          (S.discardedInteraction D β ξ hT w F 0) := by
  have hcut (j : Fin S.discarded) :
      0 < physicalDispersionCutoff (sourceFastSetup S.family S.member) (S.discardedMomentum j) :=
    (S.order (Fin.castAdd 2 j)).property
  have hpositive (j : Fin S.discarded) :
      0 < physicalDispersionCutoff M.physical (S.discardedMomentum j) := hP ▸ hcut j
  choose ω hω using fun j => M.activeOuterMode_of_movingProfile S.family S.member hP hχ
    (S.discardedMomentum j) (hpositive j)
  refine ⟨ω, fun j => (hω j).1 ▸ hpositive j, ?_⟩
  unfold LastModeMovingCoordinates.discardedMoment
  dsimp only
  congr 1
  apply congrArg₂ movingSlowQuadraticKernel
  · funext j
    rw [hP]
    have heq : physicalDressedDispersion M.physical (S.discardedMomentum j) =
        Dk (rgFourierProjection (S.discardedMomentum j)) :=
      (rgDressedFourierDispersion_projection M.physical (S.discardedMomentum j)).symm.trans
        (congrFun M.symbol_eq _).symm
    rw [heq, (hω j).2]
  · funext j
    change (physicalDispersionCutoff (sourceFastSetup S.family S.member) (S.discardedMomentum j) : ℂ) = _
    rw [hP, (hω j).1]

/-- The discarded moment for the actual zero-source stopped history. The
deleted determinant and the retained Jacobian use the same matched
dispersion and stopping scale (Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingScalar_eq_matchedDiscardedMoment_of_plateau
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori}
    {w : LiquidHoneycombWeights} {y : Fin 3 → ℂ} {Dk : FourierTorus → ℂ} {δ : ℝ}
    {M : LastModeMatchedDispersion β w Dk δ} {S : LastModeMovingCoordinates T y}
    (F : Finset FirstSourceEdge)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hp : ∀ ω, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
      (S.order (Fin.natAdd S.discarded ω)).val = 1)
    (hscale : S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J)
    (hzero : ∀ k, Dk k = 0 ↔ k = rgFourierProjection M.bulk.pPlus ∨
      k = rgFourierProjection M.bulk.pMinus)
    (hplus : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgFourierProjection M.bulk.pPlus) (S.mode 0))
    (hminus : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgFourierProjection M.bulk.pMinus) (S.mode 1)) :
    grassmannScalarPart 2 (S.polynomial D β ξ hT w F 0) =
      (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
        (M.torusHistory.Z S.J / (T.scale : ℂ)) ^ 2 *
        deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          Dk (S.mode 0) (S.mode 1) * S.discardedMoment D β ξ hT w F 0 := by
  have hsymbol : rgDressedFourierDispersion (sourceFastSetup S.family S.member) = Dk :=
    (congrArg rgDressedFourierDispersion hP).trans M.symbol_eq.symm
  have hdeleted := lastMode_deletedDeterminant_ne_zero_of_nearest hzero hplus hminus
  have heq := lastModeMovingStoppedPolynomial_scalar_eq_deletedMoment_of_plateau T y
    S.family S.member S.order S.scale (M.torusHistory.Z S.J) S.scale_ne hscale
    (S.firstPolynomial D β ξ hT w F 0)
  dsimp only at heq
  rw [hsymbol] at heq
  have hmode (ω : Fin 2) : S.mode ω = rgFourierProjection
      (torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm
        (S.order (Fin.natAdd S.discarded ω)).val)) := by
    simp only [LastModeMovingCoordinates.mode, LastModeMovingCoordinates.momentum,
      Equiv.symm_apply_apply]
  rw [← hmode 0, ← hmode 1] at heq
  exact heq (hp 0) (hp 1) hdeleted

end TiltedIsing.Impl.Transfer
