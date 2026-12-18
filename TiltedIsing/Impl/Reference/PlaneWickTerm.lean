-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneCovarianceEntry
public import TiltedIsing.Impl.Reference.PlaneWickRouted
public import TiltedIsing.Impl.Reference.PlaneHistoryReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalOnsiteCovariance
import Mathlib.Tactic

/-! # The plane center integral of one connected Wick term is its routed loop integral

Step (b2) of the plane readout, piece 4.  For a connected matching `σ` of colour-matched lines, the
integral over the vertex translations of the center phase and the Wick coefficient of the plane
covariance at the placed endpoints is `sign σ * s^(2n)` times the routed loop integral, every line
carrying the routed spectrum `planeWickSpectrum`.  The explicit form of that spectrum is
`(√Δ/s) s^-(|d|+|e|) (-1)^|e|` times the derivative symbol `(i q)^α` of the adapted momentum
`q = chartInv (referenceWickAngularMomentum p)` times the shell multiplier at `q`. -/

public section

open Classical MeasureTheory
open scoped BigOperators ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

theorem list_count_fin_two (d : List (Fin 2)) : d.count 0 + d.count 1 = d.length := by
  induction d with
  | nil => rfl
  | cons i d ih => fin_cases i <;> simp [List.count_cons] <;> omega

/-- The routed spectrum of a differentiated plane line of colour `w` with black derivatives `dl`
and white derivatives `el`, at the Euclidean momentum `p`. -/
@[expose] noncomputable def planeWickSpectrum (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (w : Bool) (dl el : List (Fin 2)) (p : ReferenceSamplingPlane) : ℂ :=
  planeLineConst D dl el *
    planeLineMult D g j w (dl.count 0 + el.count 0) (dl.count 1 + el.count 1)
      (planeSpectrumEquiv (packet7C3Parameters D) p)

/-- The explicit form of the routed spectrum: only the white derivatives contribute a sign. -/
theorem planeWickSpectrum_eq (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (w : Bool) (dl el : List (Fin 2)) (p : ReferenceSamplingPlane) :
    planeWickSpectrum D g j w dl el p =
      (((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) *
        ((((packet7InitialRadius D / 2 : ℝ) : ℂ)⁻¹) ^ (dl.length + el.length) *
          (-1 : ℂ) ^ el.length) *
        infraredMomentumPower (dl.count 0 + el.count 0) (dl.count 1 + el.count 1)
          (planeSpectrumEquiv (packet7C3Parameters D) p) *
        (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
          (if w then 1 else -1) (planeSpectrumEquiv (packet7C3Parameters D) p) := by
  have hab := list_count_fin_two dl
  have hab' := list_count_fin_two el
  have hpow : ∀ (a b : ℕ) (q : ℝ × ℝ), infraredMomentumPower a b (-q) =
      (-1 : ℂ) ^ (a + b) * infraredMomentumPower a b q := by
    intro a b q
    unfold infraredMomentumPower
    rw [Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg, Complex.ofReal_neg, mul_neg, mul_neg,
      neg_pow, neg_pow, pow_add]
    ring
  have hlen : (-1 : ℂ) ^ (dl.count 0 + el.count 0 + (dl.count 1 + el.count 1)) =
      (-1 : ℂ) ^ dl.length * (-1 : ℂ) ^ el.length := by
    rw [← pow_add]
    congr 1
    omega
  have hsq : ((-1 : ℂ) ^ dl.length) * ((-1 : ℂ) ^ dl.length) = 1 := by
    rw [← mul_pow]; simp
  unfold planeWickSpectrum planeLineConst planeLineMult
  rw [hpow, (packet7C3Parameters D).shellMultiplier_neg, hlen]
  calc _ = (((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) *
          ((((packet7InitialRadius D / 2 : ℝ) : ℂ)⁻¹) ^ (dl.length + el.length)) *
          (((-1 : ℂ) ^ dl.length) * ((-1 : ℂ) ^ dl.length)) * (-1 : ℂ) ^ el.length *
          (infraredMomentumPower (dl.count 0 + el.count 0) (dl.count 1 + el.count 1)
            (planeSpectrumEquiv (packet7C3Parameters D) p) *
          (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
            (if w then 1 else -1) (planeSpectrumEquiv (packet7C3Parameters D) p)) := by ring
    _ = _ := by rw [hsq]; ring

/-- The positivity of the scale `s = c / 2` of the plane chart. -/
theorem planeHalf_pos (D : AdaptedInfraredCutoffData) : 0 < packet7InitialRadius D / 2 :=
  half_pos (packet7InitialRadius_pos D)

section wick

variable {r q t : ℕ} {f src : Fin (r + 1) → ℕ}

/-- The center integral of one colour-matched connected Wick term of the plane covariance, at
placed endpoints `placement y Z`, is `sign σ * s^(2n)` times the routed loop integral with the
routed spectra of the lines.  The orientation is that of `diracWickConnectedIncidence`: source the
black endpoint, target the white endpoint; the line offsets are the black minus white positions of
the incoming blocks. -/
theorem planeWickTerm_centerIntegral_eq_routed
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
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hconn
    let dB (i : Fin q) := dirs (pick (.inl i)).1 (pick (.inl i)).2
    let dW (i : Fin q) := dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2
    let b (e : Fin q) := placedBlack pick y (σ e) - placedWhite pick y e
    (∫ Z : {v : Fin (r + 1) // v ≠ root} → ℝ × ℝ,
        Complex.exp (∑ u, planeLinePairing (packet7C3Parameters D) (planeHalf_pos D) (a u)
            (extendTranslation root Z u)) *
          gaussianMomentCoefficient
            (nativeSquarePlanarPlacementCovariance D g j χ ψ
              (placedBlack pick (nativePositionVertexPlacement root y Z))
              (placedWhite pick (nativePositionVertexPlacement root y Z)) dB dW) σ
        ∂Measure.pi (fun _ => (volume : Measure (ℝ × ℝ)))) =
      (Equiv.Perm.sign σ : ℤ) *
        (((((packet7InitialRadius D / 2) ^ 2 : ℝ)) : ℂ) ^
            (Fintype.card {v : Fin (r + 1) // v ≠ root}) *
          ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
            (∏ e : {e : Fin q // e ∉ Set.range G.parentLine},
              Complex.exp (planeLinePairing (packet7C3Parameters D) (planeHalf_pos D) (k e)
                  (b e.val)) *
                planeWickSpectrum D g j (χ (σ e.val)) (dB (σ e.val)) (dW e.val) (k e)) *
            ∏ v : {v : Fin (r + 1) // v ≠ root},
              let e := G.parentLine v
              let p := G.routeMomenta a k e
              Complex.exp (planeLinePairing (packet7C3Parameters D) (planeHalf_pos D) p (b e)) *
                planeWickSpectrum D g j (χ (σ e)) (dB (σ e)) (dW e) p
            ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane))) := by
  intro G dB dW b
  have hs := planeHalf_pos D
  let c : Fin q → ℂ := fun e => planeLineConst D (dB (σ e)) (dW e)
  let M : Fin q → ℝ × ℝ → ℂ := fun e => planeLineMult D g j (χ (σ e))
    ((dB (σ e)).count 0 + (dW e).count 0) ((dB (σ e)).count 1 + (dW e).count 1)
  have hroot : G.root = root := rfl
  have h := planeLineCenterIntegral_eq_routed (packet7C3Parameters D) hs G a b c M
    (fun e => contDiff_planeLineMult D g j hz _ _ _)
    (fun e => hasCompactSupport_planeLineMult D g j _ _ _)
  have hpt : ∀ Z : {v : Fin (r + 1) // v ≠ root} → ℝ × ℝ,
      Complex.exp (∑ u, planeLinePairing (packet7C3Parameters D) hs (a u)
            (extendTranslation root Z u)) *
          gaussianMomentCoefficient
            (nativeSquarePlanarPlacementCovariance D g j χ ψ
              (placedBlack pick (nativePositionVertexPlacement root y Z))
              (placedWhite pick (nativePositionVertexPlacement root y Z)) dB dW) σ =
        (Equiv.Perm.sign σ : ℤ) *
        (Complex.exp (∑ u, planeLinePairing (packet7C3Parameters D) hs (a u)
              (extendTranslation G.root Z u)) *
          ∏ e, (c e * shellInverseFourierInterpolation (M e) ((packet7InitialRadius D / 2)⁻¹ •
            (extendTranslation G.root Z (G.source e) - extendTranslation G.root Z (G.target e) +
              b e)))) := by
    intro Z
    unfold gaussianMomentCoefficient
    have hprod : (∏ e, nativeSquarePlanarPlacementCovariance D g j χ ψ
          (placedBlack pick (nativePositionVertexPlacement root y Z))
          (placedWhite pick (nativePositionVertexPlacement root y Z)) dB dW (σ e) e) =
        ∏ e, (c e * shellInverseFourierInterpolation (M e) ((packet7InitialRadius D / 2)⁻¹ •
            (extendTranslation G.root Z (G.source e) - extendTranslation G.root Z (G.target e) +
              b e))) := by
      apply Finset.prod_congr rfl
      intro e _
      rw [nativeSquarePlanarPlacementCovariance_apply_of_eq D g j hz χ ψ _ _ dB dW (σ e) e
        (hflav e)]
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
  rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul]
  exact (congrArg (fun x : ℂ => ((Equiv.Perm.sign σ : ℤ) : ℂ) * x) h).trans rfl

end wick

end TiltedIsing.Impl.Reference.Packet7R1
