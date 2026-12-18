-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeEndpointTests
public import TiltedIsing.Impl.RG.RenormalizedTreeLocalEndpoints
import Mathlib.Tactic

/-!
# The test-functional induction for the constructed GN amplitude

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The induction must control functionals on coupled tests,
with either value of the pinning and root flags. Bounds only on Fourier
values do not supply the induction hypothesis needed by an internal
vertex. The test predicate below may include any required mixed spatial
derivative bounds; it is not restricted to Fourier tests.

This module is an induction reduction, explicitly named `_of_vertexEstimate`.
Its vertex estimate is still an obligation, not a source hypothesis or an
assertion that the short-memory node has been proved. The endpoint cases
use absolutely convergent sums of the actual endpoint integrands. In
particular no value of a nonconvergent `tsum` is used to close a leaf.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Positive anchor evaluation for a summable endpoint envelope
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). The distinguished endpoint is pinned at zero. -/
@[expose] noncomputable def renormalizedAnchorEnvelope (pinned : Bool)
    (w : (ℤ × ℤ) → ℝ) : ℝ :=
  if pinned then w (0, 0) else ∑' a, w a

/-- An anchor envelope is required to be summable only for an unpinned
endpoint. This is a raw endpoint condition, before any contraction. -/
@[expose] def RenormalizedAnchorSummable (pinned : Bool)
    (w : (ℤ × ℤ) → ℝ) : Prop := pinned = false → Summable w

/-- Bound the actual anchor operation without interpreting a divergent
sum as a vanishing amplitude (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedAnchorSum_bound (pinned : Bool) (F : (ℤ × ℤ) → ℂ)
    (w : (ℤ × ℤ) → ℝ)
    (hs : RenormalizedAnchorSummable pinned w) (hb : ∀ a, ‖F a‖ ≤ w a) :
    ‖renormalizedAnchorSum pinned F‖ ≤ renormalizedAnchorEnvelope pinned w := by
  cases pinned with
  | true => exact hb (0, 0)
  | false =>
      have hw := hs rfl
      have hf := hw.of_nonneg_of_le (fun _ => norm_nonneg _) hb
      exact (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum hb hw)

/-- Absolute initial-endpoint envelope, retaining both the R insertion
and the ordered child-kernel factorial (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def renormalizedInitialTestMass
    (V₀ : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 2) → Fin 4) (pinned : Bool) (F : RenormalizedTest (k + 2)) : ℝ :=
  (Nat.factorial (k + 2) : ℝ)⁻¹ * renormalizedAnchorEnvelope pinned (fun a =>
    ∑' x : RGAnchoredPositionTuple (k + 1),
      ‖V₀.coefficient (k + 2) α x.1 *
        renormalizedTestRemainder (k + 2) α F
          (fun i => rgIntegerDisplacement (x.1 i + a))‖)

/-- The initial leaf bound on an arbitrary coupled test. Absolute
convergence is required at each relative sum and at the unpinned anchor
sum, separately. No derivative/sum interchange is implicit here. -/
theorem renormalizedInitialEndpoint_bound
    (V₀ : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 2) → Fin 4) (pinned : Bool) (F : RenormalizedTest (k + 2))
    (hi : ∀ a : ℤ × ℤ, Summable (fun x : RGAnchoredPositionTuple (k + 1) =>
      ‖V₀.coefficient (k + 2) α x.1 *
        renormalizedTestRemainder (k + 2) α F
          (fun i => rgIntegerDisplacement (x.1 i + a))‖))
    (ha : RenormalizedAnchorSummable pinned (fun a =>
      ∑' x : RGAnchoredPositionTuple (k + 1),
        ‖V₀.coefficient (k + 2) α x.1 *
          renormalizedTestRemainder (k + 2) α F
            (fun i => rgIntegerDisplacement (x.1 i + a))‖)) :
    ‖renormalizedInitialEndpoint V₀ k α pinned F‖ ≤
      renormalizedInitialTestMass V₀ k α pinned F := by
  unfold renormalizedInitialEndpoint renormalizedInitialTestMass
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply renormalizedAnchorSum_bound pinned _ _ ha
  exact fun a => norm_tsum_le_tsum_norm (hi a)

/-- The strengthened induction statement. The same initial interaction
and history are used at every child; all coupled tests and both flags
are quantified. A jet-aware test predicate and budget can therefore be
used without weakening the induction hypothesis to Fourier values. -/
@[expose] def RenormalizedTreeTestBound
    (V₀ : RGTranslationInvariantOrderedKernel) (H : RenormalizedPrescribedHistory)
    (Q : (n : ℕ) → Bool → Bool → RenormalizedTest n → Prop)
    (B : {n : ℕ} → {α : Fin n → Fin 4} → RenormalizedTree n α →
      Bool → Bool → RenormalizedTest n → ℝ)
    {n : ℕ} {α : Fin n → Fin 4} (τ : RenormalizedTree n α) : Prop :=
  τ.IsAdmissible → ∀ pinned root F, Q n pinned root F →
    ‖renormalizedTreeFunctional V₀ H τ pinned root F‖ ≤ B τ pinned root F

/-- Structural induction for the actual constructed amplitude. The four
leaf cases are discharged by raw absolute endpoint envelopes. The ONLY
recursive obligation is the displayed estimate on an actual normalized
spatial block, with the full test-functional child bounds available.

This is a conditional induction skeleton, not the short-memory node.
In particular `hvertex` must be proved from shell/Gram bounds and coupled
Taylor insertions before the source result can cite this reduction. -/
theorem renormalizedTreeFunctional_bound_of_vertexEstimate
    (V₀ : RGTranslationInvariantOrderedKernel) (H : RenormalizedPrescribedHistory)
    (Q : (n : ℕ) → Bool → Bool → RenormalizedTest n → Prop)
    (B : {n : ℕ} → {α : Fin n → Fin 4} → RenormalizedTree n α →
      Bool → Bool → RenormalizedTest n → ℝ)
    (hinitial : ∀ k heven α pinned root F, Q (k + 2) pinned root F →
      (∀ a : ℤ × ℤ, Summable (fun x : RGAnchoredPositionTuple (k + 1) =>
        ‖V₀.coefficient (k + 2) α x.1 *
          renormalizedTestRemainder (k + 2) α F
            (fun i => rgIntegerDisplacement (x.1 i + a))‖)) ∧
      RenormalizedAnchorSummable pinned (fun a =>
        ∑' x : RGAnchoredPositionTuple (k + 1),
          ‖V₀.coefficient (k + 2) α x.1 *
            renormalizedTestRemainder (k + 2) α F
              (fun i => rgIntegerDisplacement (x.1 i + a))‖) ∧
      renormalizedInitialTestMass V₀ k α pinned F ≤
        B (.initial k heven α) pinned root F)
    (hconstant : ∀ h ω pinned root F, Q 2 pinned root F →
      RenormalizedAnchorSummable pinned (fun a => ‖F (fun _ => rgIntegerDisplacement a)‖) ∧
      ‖((infraredScale (H.shellData h) h : ℝ) : ℂ) *
          (H.localCoefficients h).quadraticConstant ω‖ *
        renormalizedAnchorEnvelope pinned (fun a => ‖F (fun _ => rgIntegerDisplacement a)‖) ≤
          B (.quadraticConstant h ω) pinned root F)
    (hslope : ∀ h ω axis pinned root F, Q 2 pinned root F →
      RenormalizedAnchorSummable pinned (fun a => ‖renormalizedLocalDerivative axis F a‖) ∧
      ‖(H.localCoefficients h).quadraticSlope ω axis‖ *
        renormalizedAnchorEnvelope pinned (fun a => ‖renormalizedLocalDerivative axis F a‖) ≤
          B (.quadraticSlope h ω axis) pinned root F)
    (hquartic : ∀ h pinned root F, Q 4 pinned root F →
      RenormalizedAnchorSummable pinned (fun a => ‖F (fun _ => rgIntegerDisplacement a)‖) ∧
      ‖(H.localCoefficients h).quarticValue‖ *
        renormalizedAnchorEnvelope pinned (fun a => ‖F (fun _ => rgIntegerDisplacement a)‖) ≤
          B (.quartic h) pinned root F)
    (hvertex : ∀ h s q n α black white
      (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)) heven child,
      (RenormalizedTree.vertex h s q n α black white a heven child).IsAdmissible →
      (∀ i, RenormalizedTreeTestBound V₀ H Q B (child i)) →
      ∀ pinned root F, Q n pinned root F →
        ‖(H.normalizationRatio h)⁻¹ ^ (n / 2) *
          renormalizedSpatialBlock a (renormalizedVertexCovariance H h black white)
            (fun i => renormalizedTreeFunctional V₀ H (child i)
              (pinned && decide (i = 0)) false)
            (if root then F else renormalizedTestRemainder n α F)‖ ≤
          B (.vertex h s q n α black white a heven child) pinned root F)
    {n : ℕ} {α : Fin n → Fin 4} (τ : RenormalizedTree n α) :
    RenormalizedTreeTestBound V₀ H Q B τ := by
  induction τ with
  | initial k heven α =>
      intro _ pinned root F hF
      obtain ⟨hi, ha, hb⟩ := hinitial k heven α pinned root F hF
      exact (renormalizedInitialEndpoint_bound V₀ k α pinned F hi ha).trans hb
  | quadraticConstant h ω =>
      intro _ pinned root F hF
      obtain ⟨hs, hb⟩ := hconstant h ω pinned root F hF
      have ha := renormalizedAnchorSum_bound pinned
        (fun a => F (fun _ => rgIntegerDisplacement a)) _ hs
        (fun _ => le_rfl)
      change ‖_ * _ * renormalizedAnchorSum pinned _‖ ≤ _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans hb
  | quadraticSlope h ω axis =>
      intro _ pinned root F hF
      obtain ⟨hs, hb⟩ := hslope h ω axis pinned root F hF
      have ha := renormalizedAnchorSum_bound pinned (renormalizedLocalDerivative axis F) _
        hs (fun _ => le_rfl)
      change ‖_ * renormalizedAnchorSum pinned _‖ ≤ _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans hb
  | quartic h =>
      intro _ pinned root F hF
      obtain ⟨hs, hb⟩ := hquartic h pinned root F hF
      have ha := renormalizedAnchorSum_bound pinned
        (fun a => F (fun _ => rgIntegerDisplacement a)) _ hs
        (fun _ => le_rfl)
      change ‖_ * renormalizedAnchorSum pinned _‖ ≤ _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans hb
  | vertex h s q n α black white a heven child ih =>
      intro hτ
      exact hvertex h s q n α black white a heven child hτ ih

end TiltedIsing.Impl.RG
