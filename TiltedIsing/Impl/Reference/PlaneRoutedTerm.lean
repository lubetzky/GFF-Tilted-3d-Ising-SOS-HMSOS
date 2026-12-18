-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneWickTerm
public import TiltedIsing.Impl.Reference.PlaneInputPhase
public import TiltedIsing.Impl.Reference.PlaneRoutedSpectrum
public import TiltedIsing.Impl.Reference.PlaneCenterIntegrable
import Mathlib.Tactic

/-! # The routed term of one connected matching at fixed incoming blocks

Step (b3) of the plane readout, piece 5.  For a connected colour-matched matching `σ` and a placed
configuration `y` of the incoming blocks, the center integral over the vertex translations of
the retained phase and the plane Wick coefficient is `sign σ * s^(2n)` times the integral over the
independent loop momenta of the routed integrand `planeRoutedIntegrand`: the phases of the routed
line momenta at the black-minus-white displacements, times the routed spectra of the lines.  The
integrand of the vertex translations is moreover integrable. -/

public section

open Classical MeasureTheory
open scoped BigOperators ContDiff SchwartzMap FourierTransform

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- The black derivative lists of the lines, indexed by the black occurrence. -/
abbrev planeBlackDirs (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (i : Fin q) : List (Fin 2) :=
  dirs (pick (.inl i)).1 (pick (.inl i)).2

/-- The white derivative lists of the lines, indexed by the white occurrence. -/
abbrev planeWhiteDirs (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (i : Fin q) : List (Fin 2) :=
  dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2

/-- The routed integrand of a connected matching `σ` at the incoming blocks `y`: the phases of the
routed line momenta at the black-minus-white displacements times the routed spectra of the lines.
The loop momenta `k` are the independent ones of the incidence of `σ`. -/
@[expose] noncomputable def planeRoutedIntegrand
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (y : PlacedBlocks f src)
    (k : {e : Fin q // e ∉ Set.range
      (diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).parentLine} →
        ReferenceSamplingPlane) : ℂ :=
  let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
  let mm := G.routeMomenta (retainedCharge (retainedVertex pick keepSource) κ) k
  (∏ e : Fin q, Complex.exp (planeLinePairing (packet7C3Parameters D) (planeHalf_pos D) (mm e)
      (placedBlack pick y (σ e) - placedWhite pick y e))) *
    ∏ e : Fin q, planeWickSpectrum D g j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
      (planeWhiteDirs pick dirs e) (mm e)

/-- The plane line is bounded. -/
theorem planeLine_bounded (P : GMT20Parameters) {s : ℝ} (hs : 0 < s) {M : ℝ × ℝ → ℂ}
    (hM : ContDiff ℝ ∞ M) (hc : HasCompactSupport M) :
    ∃ C : ℝ, ∀ y : ℝ × ℝ, ‖shellInverseFourierInterpolation M (s⁻¹ • y)‖ ≤ C := by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 (𝓕 (planeLineSchwartz P hM hc)), fun y => ?_⟩
  rw [planeLine_eq_fourier P hs hM hc y]
  exact SchwartzMap.norm_le_seminorm ℝ _ _

theorem prod_routed_split {V : Type*} [Fintype V] [DecidableEq V] (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane) (φ : Fin q → ReferenceSamplingPlane → ℂ)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) :
    ∏ e : Fin q, φ e (G.routeMomenta a k e) =
      (∏ e : {e : Fin q // e ∉ Set.range G.parentLine}, φ e.val (k e)) *
        ∏ v : {v : V // v ≠ G.root}, φ (G.parentLine v) (G.routeMomenta a k (G.parentLine v)) := by
  rw [← G.treeLoopEquiv.prod_comp, Fintype.prod_sum_type]
  simp only [G.treeLoopEquiv_inl, G.treeLoopEquiv_inr, DiracConnectedIncidence.routeMomenta_loop]
  rw [mul_comm]

/-- The integrand of the vertex translations of one connected colour-matched term is the sign times
the product of the plane lines with the center phase. -/
theorem planeWickTerm_integrand_eq
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (σ : Equiv.Perm (Fin q))
    (hconn : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hflav : ∀ e, χ (σ e) = ψ e)
    (a : Fin (r + 1) → ReferenceSamplingPlane) (y : PlacedBlocks f src)
    (Z : {v : Fin (r + 1) // v ≠ root} → ℝ × ℝ) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hconn
    let b (e : Fin q) := placedBlack pick y (σ e) - placedWhite pick y e
    Complex.exp (∑ u, planeLinePairing (packet7C3Parameters D) (planeHalf_pos D) (a u)
            (extendTranslation root Z u)) *
          gaussianMomentCoefficient
            (nativeSquarePlanarPlacementCovariance D g j χ ψ
              (placedBlack pick (nativePositionVertexPlacement root y Z))
              (placedWhite pick (nativePositionVertexPlacement root y Z))
              (planeBlackDirs pick dirs) (planeWhiteDirs pick dirs)) σ =
      (Equiv.Perm.sign σ : ℤ) *
        (Complex.exp (∑ u, planeLinePairing (packet7C3Parameters D) (planeHalf_pos D) (a u)
              (extendTranslation G.root Z u)) *
          ∏ e, (planeLineConst D (planeBlackDirs pick dirs (σ e)) (planeWhiteDirs pick dirs e) *
            shellInverseFourierInterpolation
              (planeLineMult D g j (χ (σ e))
                ((planeBlackDirs pick dirs (σ e)).count 0 + (planeWhiteDirs pick dirs e).count 0)
                ((planeBlackDirs pick dirs (σ e)).count 1 + (planeWhiteDirs pick dirs e).count 1))
              ((packet7InitialRadius D / 2)⁻¹ •
                (extendTranslation G.root Z (G.source e) - extendTranslation G.root Z (G.target e) +
                  b e)))) := by
  intro G b
  have hs := planeHalf_pos D
  unfold gaussianMomentCoefficient
  have hprod : (∏ e, nativeSquarePlanarPlacementCovariance D g j χ ψ
        (placedBlack pick (nativePositionVertexPlacement root y Z))
        (placedWhite pick (nativePositionVertexPlacement root y Z))
        (planeBlackDirs pick dirs) (planeWhiteDirs pick dirs) (σ e) e) =
      ∏ e, (planeLineConst D (planeBlackDirs pick dirs (σ e)) (planeWhiteDirs pick dirs e) *
        shellInverseFourierInterpolation
          (planeLineMult D g j (χ (σ e))
            ((planeBlackDirs pick dirs (σ e)).count 0 + (planeWhiteDirs pick dirs e).count 0)
            ((planeBlackDirs pick dirs (σ e)).count 1 + (planeWhiteDirs pick dirs e).count 1))
          ((packet7InitialRadius D / 2)⁻¹ •
            (extendTranslation G.root Z (G.source e) - extendTranslation G.root Z (G.target e) +
              b e))) := by
    apply Finset.prod_congr rfl
    intro e _
    rw [nativeSquarePlanarPlacementCovariance_apply_of_eq D g j hz χ ψ _ _ (planeBlackDirs pick dirs)
      (planeWhiteDirs pick dirs) (σ e) e (hflav e)]
    congr 2
    have h1 : extendTranslation root Z (pick (.inl (σ e))).1 =
        extendTranslation root Z (G.source e) := by
      rw [hb (σ e)]; rfl
    have h2 : extendTranslation root Z (pick (.inr (.inl e))).1 =
        extendTranslation root Z (G.target e) := by
      rw [hw e]; rfl
    have h3 : placedBlack pick (nativePositionVertexPlacement root y Z) (σ e) =
        placedBlack pick y (σ e) + extendTranslation root Z (pick (.inl (σ e))).1 := rfl
    have h4 : placedWhite pick (nativePositionVertexPlacement root y Z) e =
        placedWhite pick y e + extendTranslation root Z (pick (.inr (.inl e))).1 := rfl
    rw [h3, h4, h1, h2]
    congr 1
    show (placedBlack pick y (σ e) + extendTranslation root Z (G.source e)) -
        (placedWhite pick y e + extendTranslation root Z (G.target e)) =
      extendTranslation root Z (G.source e) - extendTranslation root Z (G.target e) +
        (placedBlack pick y (σ e) - placedWhite pick y e)
    abel
  have hexp : (∑ u, planeLinePairing (packet7C3Parameters D) hs (a u)
        (extendTranslation root Z u)) = ∑ u, planeLinePairing (packet7C3Parameters D) hs (a u)
        (extendTranslation G.root Z u) := rfl
  rw [hprod, hexp]
  ring

/-- The integrand of the vertex translations of one connected colour-matched term is integrable. -/
theorem planeWickTerm_integrand_integrable
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (σ : Equiv.Perm (Fin q))
    (hconn : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hflav : ∀ e, χ (σ e) = ψ e)
    (a : Fin (r + 1) → ReferenceSamplingPlane) (y : PlacedBlocks f src) :
    Integrable (fun Z : {v : Fin (r + 1) // v ≠ root} → ℝ × ℝ =>
      Complex.exp (∑ u, planeLinePairing (packet7C3Parameters D) (planeHalf_pos D) (a u)
            (extendTranslation root Z u)) *
          gaussianMomentCoefficient
            (nativeSquarePlanarPlacementCovariance D g j χ ψ
              (placedBlack pick (nativePositionVertexPlacement root y Z))
              (placedWhite pick (nativePositionVertexPlacement root y Z))
              (planeBlackDirs pick dirs) (planeWhiteDirs pick dirs)) σ)
      (Measure.pi (fun _ => (volume : Measure (ℝ × ℝ)))) := by
  have hs := planeHalf_pos D
  let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hconn
  let b (e : Fin q) := placedBlack pick y (σ e) - placedWhite pick y e
  let c : Fin q → ℂ := fun e =>
    planeLineConst D (planeBlackDirs pick dirs (σ e)) (planeWhiteDirs pick dirs e)
  let M : Fin q → ℝ × ℝ → ℂ := fun e => planeLineMult D g j (χ (σ e))
    ((planeBlackDirs pick dirs (σ e)).count 0 + (planeWhiteDirs pick dirs e).count 0)
    ((planeBlackDirs pick dirs (σ e)).count 1 + (planeWhiteDirs pick dirs e).count 1)
  have hM : ∀ e, ContDiff ℝ ∞ (M e) := fun e => contDiff_planeLineMult D g j hz _ _ _
  have hMc : ∀ e, HasCompactSupport (M e) := fun e => hasCompactSupport_planeLineMult D g j _ _ _
  have hint := planeCenterIntegrand_integrable (X := ReferenceSamplingPlane) G
    (planeLinePairing (packet7C3Parameters D) hs)
    (measurable_planeLinePairing' (packet7C3Parameters D) hs)
    (norm_exp_planeLinePairing (packet7C3Parameters D) hs) a b
    (fun e y => c e * shellInverseFourierInterpolation (M e) ((packet7InitialRadius D / 2)⁻¹ • y))
    (fun e => measurable_const.mul
      (continuous_planeLine (packet7C3Parameters D) hs (hM e) (hMc e)).measurable)
    (fun e => by
      obtain ⟨C, hC⟩ := planeLine_bounded (packet7C3Parameters D) hs (hM e) (hMc e)
      exact ⟨‖c e‖ * C, fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)⟩)
    (fun v => (integrable_planeLine (packet7C3Parameters D) hs (hM _) (hMc _)).const_mul _)
  refine (hint.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)).congr (ae_of_all _ fun Z => ?_)
  exact (planeWickTerm_integrand_eq D g j hz A pick root hb hw χ ψ dirs σ hconn hflav a y Z).symm

end

end TiltedIsing.Impl.Reference.Packet7R1
