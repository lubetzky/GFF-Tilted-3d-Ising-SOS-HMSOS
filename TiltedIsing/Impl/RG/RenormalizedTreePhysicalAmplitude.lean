-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredLocalizationPhysical
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexClosure
public import TiltedIsing.Impl.RG.RenormalizedTreeExteriorClosure
import Mathlib.Tactic

/-!
# Renormalized trees on physical quasi-particle interactions

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The initial kernel carries
its full Fermi phase, including the center-coordinate phase. The shell
covariances are unphased. The external Fourier carrier conserves
physical momentum; the external fields are images of the scale cutoff.

The local-resonant auxiliary kernel must not replace the full interaction
in this recursion: nonresonant higher-degree sectors can still contribute
away from zero quasi-momentum. This module constructs the physical
recursion and records its endpoint and forest identities. It does not
assert the remaining marked weighted vertex estimate.
-/

public section
open Classical
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Initial R₀ endpoint of the actual Fermi-decomposed interaction. Its
center phase is retained even when this endpoint is unpinned. -/
@[expose] noncomputable def renormalizedPhysicalInitialEndpoint
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 2) → Fin 4) (pinned : Bool) (F : RenormalizedTest (k + 2)) : ℂ :=
  (Nat.factorial (k + 2) : ℂ)⁻¹ * renormalizedAnchorSum pinned (fun a =>
    ∑' x : RGAnchoredPositionTuple (k + 1),
      W.kernel (k + 2) α (fun i => x.1 i + a) *
        renormalizedTestRemainder (k + 2) α F
          (fun i => rgIntegerDisplacement (x.1 i + a)))

/-- The physical endpoint has exactly the same absolute spatial moments
as the underlying lattice endpoint, uniformly in its center. -/
theorem renormalizedPhysicalInitialKernel_norm
    (W : RenormalizedQuasiparticleInteraction) (n : ℕ)
    (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) (a : ℤ × ℤ) :
    ‖W.kernel n α (fun i => x i + a)‖ = ‖W.lattice.coefficient n α x‖ := by
  rw [W.kernel_norm, W.lattice.translation_invariant]

/-- The absolute initial-leaf estimate transfers to the actual physical
endpoint. The full Fermi phases cost exactly one in every spatial sum,
including an unpinned center sum; no projected local kernel replaces W. -/
theorem renormalizedPhysicalInitialEndpoint_bound
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 2) → Fin 4) (pinned : Bool) (F : RenormalizedTest (k + 2))
    (hi : ∀ a : ℤ × ℤ, Summable (fun x : RGAnchoredPositionTuple (k + 1) =>
      ‖W.lattice.coefficient (k + 2) α x.1 *
        renormalizedTestRemainder (k + 2) α F
          (fun i => rgIntegerDisplacement (x.1 i + a))‖))
    (ha : RenormalizedAnchorSummable pinned (fun a =>
      ∑' x : RGAnchoredPositionTuple (k + 1),
        ‖W.lattice.coefficient (k + 2) α x.1 *
          renormalizedTestRemainder (k + 2) α F
            (fun i => rgIntegerDisplacement (x.1 i + a))‖)) :
    ‖renormalizedPhysicalInitialEndpoint W k α pinned F‖ ≤
      renormalizedInitialTestMass W.lattice k α pinned F := by
  unfold renormalizedPhysicalInitialEndpoint renormalizedInitialTestMass
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply renormalizedAnchorSum_bound pinned _ _ ha
  intro a
  have hnorm (x : RGAnchoredPositionTuple (k + 1)) :
      ‖W.kernel (k + 2) α (fun i => x.1 i + a) *
        renormalizedTestRemainder (k + 2) α F
          (fun i => rgIntegerDisplacement (x.1 i + a))‖ =
      ‖W.lattice.coefficient (k + 2) α x.1 *
        renormalizedTestRemainder (k + 2) α F
          (fun i => rgIntegerDisplacement (x.1 i + a))‖ := by
    rw [norm_mul, renormalizedPhysicalInitialKernel_norm, norm_mul]
  have hs : Summable (fun x : RGAnchoredPositionTuple (k + 1) =>
      ‖W.kernel (k + 2) α (fun i => x.1 i + a) *
        renormalizedTestRemainder (k + 2) α F
          (fun i => rgIntegerDisplacement (x.1 i + a))‖) := by
    simpa only [hnorm] using hi a
  simpa only [hnorm] using norm_tsum_le_tsum_norm hs

/-- Actual physical GN recursion. Every recursive child uses the SAME
physical interaction and prescribed history. Every input test is projected
to its exterior representative before localization or contraction. Local
endpoints already have
zero total Fermi momentum and distinct labels, so their exterior projection
is the identity. Internal R insertions remain ordered. -/
@[expose] noncomputable def renormalizedPhysicalTreeFunctional
    (W : RenormalizedQuasiparticleInteraction) (history : RenormalizedPrescribedHistory) :
    {n : ℕ} → {α : Fin n → Fin 4} → RenormalizedTree n α →
      Bool → Bool → RenormalizedTest n → ℂ
  | _, _, .initial k _ α, pinned, _, F =>
      renormalizedPhysicalInitialEndpoint W k α pinned (renormalizedExteriorTest α F)
  | _, _, .quadraticConstant h flavor, pinned, _, F =>
      ((infraredScale (history.shellData h) h : ℝ) : ℂ) *
        (history.localCoefficients h).quadraticConstant flavor *
          renormalizedAnchorSum pinned (fun a => F (fun _ => rgIntegerDisplacement a))
  | _, _, .quadraticSlope h flavor axis, pinned, _, F =>
      (history.localCoefficients h).quadraticSlope flavor axis *
        renormalizedAnchorSum pinned (renormalizedLocalDerivative axis F)
  | _, _, .quartic h, pinned, _, F =>
      (history.localCoefficients h).quarticValue *
        renormalizedAnchorSum pinned (fun a => F (fun _ => rgIntegerDisplacement a))
  | n, α, .vertex h s _ _ _ black white a _ child, pinned, root, F =>
      (history.normalizationRatio h)⁻¹ ^ (n / 2) *
        renormalizedSpatialBlock a (renormalizedVertexCovariance history h black white)
          (fun i => renormalizedPhysicalTreeFunctional W history (child i)
            (pinned && decide (i = 0)) false)
          (if root then renormalizedExteriorTest α F
            else renormalizedTestRemainder n α (renormalizedExteriorTest α F))

/-- Every external field slot is an image of the scale cutoff. The
small-infrared-scale relation places those images within the Fermi
neighborhoods of the physical interaction. -/
structure RenormalizedPhysicalScaleFields (W : RenormalizedQuasiparticleInteraction)
    (D : InfraredShellData) (h n : ℕ) where
  field : Fin n → RenormalizedScaleField D h
  infraredSize : 2 * infraredScale D h ≤ W.radius

/-- Full quasi-particle Fourier test. A physical Fermi-decomposed kernel
is translation covariant; subtracting the first external position from
this phase would incorrectly erase the balancing quasi-momentum phase
when total quasi-momentum is nonzero. Physical conservation is instead
carried by `RenormalizedPhysicalMomenta`. -/
@[expose] noncomputable def renormalizedPhysicalOutputFourierTest {n : ℕ}
    (α : Fin n → Fin 4) (q : Fin n → ℝ × ℝ) : RenormalizedTest n :=
  fun x => Complex.exp (Complex.I * ((∑ i,
    sourceMomentumDot (infraredSignedMomentum (α i) (q i)) (x i)) : ℂ))

/-- Source Fourier amplitude on the physical momentum carrier and actual
scale-cutoff images, rather than on unrestricted external plane waves. -/
@[expose] noncomputable def renormalizedPhysicalTreeAmplitude
    (W : RenormalizedQuasiparticleInteraction) (history : RenormalizedPrescribedHistory)
    {n : ℕ} {α : Fin n → Fin 4} (τ : RenormalizedTree n α)
    (φ : RenormalizedPhysicalScaleFields W (history.shellData τ.scale) τ.scale n)
    (q : RenormalizedPhysicalMomenta W α) : ℂ :=
  renormalizedPhysicalTreeFunctional W history τ true true
    (renormalizedPhysicalOutputFourierTest α q.quasi) *
      renormalizedScaleFieldProduct φ.field q.quasi

/-- The momentum restriction follows from the field-image definition in
every slot; it is not an additional premise of a source theorem. -/
theorem renormalizedPhysicalTreeAmplitude_support
    (W : RenormalizedQuasiparticleInteraction) (history : RenormalizedPrescribedHistory)
    {n : ℕ} {α : Fin n → Fin 4} (τ : RenormalizedTree n α)
    (φ : RenormalizedPhysicalScaleFields W (history.shellData τ.scale) τ.scale n)
    (q : RenormalizedPhysicalMomenta W α)
    (hz : renormalizedPhysicalTreeAmplitude W history τ φ q ≠ 0) :
    ∀ i, momentumNorm (q.quasi i) < 2 * infraredScale (history.shellData τ.scale) τ.scale := by
  have hf : renormalizedScaleFieldProduct φ.field q.quasi ≠ 0 := by
    intro h
    exact hz (by simp only [renormalizedPhysicalTreeAmplitude, h, mul_zero])
  exact renormalizedScaleFieldProduct_support φ.field q.quasi hf

/-- There are no balanced cross-flavor quadratic Fourier tree amplitudes
on the physical carrier, regardless of the tree or its recursive children. -/
theorem renormalizedPhysicalTreeAmplitude_crossFlavor_isEmpty
    (W : RenormalizedQuasiparticleInteraction) (α : Fin 2 → Fin 4)
    (hb : InfraredBalancedLabels α)
    (hne : infraredLabelFlavor (α 0) ≠ infraredLabelFlavor (α 1)) :
    IsEmpty (RenormalizedPhysicalMomenta W α) := W.crossFlavor_isEmpty α hb hne

/-- The physical vertex has the actual integrated forest representation,
with its actual physical recursive children. No estimated vertex array is
substituted for these children. -/
theorem renormalizedPhysicalTreeFunctional_vertex_eq_forest
    (W : RenormalizedQuasiparticleInteraction) (history : RenormalizedPrescribedHistory)
    (h s q n : ℕ) (α : Fin n → Fin 4) (black white : Fin q → Fin 2)
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (child : (i : Fin (s + 1)) → RenormalizedTree (a.words i).length
      (fun j => renormalizedOccurrenceLabels black white α ((a.words i).get j)))
    (pinned root : Bool) (F : RenormalizedTest n) :
    renormalizedPhysicalTreeFunctional W history
      (.vertex h s q n α black white a heven child) pinned root F =
      (history.normalizationRatio h)⁻¹ ^ (n / 2) *
        ((Nat.factorial (s + 1) : ℂ)⁻¹ * renormalizedTensorEvaluation
          (fun i => (a.words i).length)
          (fun i => renormalizedPhysicalTreeFunctional W history (child i)
            (pinned && decide (i = 0)) false)
          (fun x => let y := renormalizedOccurrencePositions a x
            gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors n)
              (renormalizedVertexCovariance history h black white y)
              (renormalizedExternalMonomial n) *
                (if root then renormalizedExteriorTest α F
                  else renormalizedTestRemainder n α (renormalizedExteriorTest α F))
                  (renormalizedExternalPositions y))) := by
  rw [renormalizedPhysicalTreeFunctional, renormalizedSpatialBlock_eq_forest a heven]

/-- At an actual internal quartic vertex every flavor sector uses one
Taylor insertion after exterior projection. The recursive children and
their order are unchanged, and derivatives act on the whole coupled test. -/
theorem renormalizedPhysicalTreeFunctional_quartic_vertex_eq_integral
    (W : RenormalizedQuasiparticleInteraction) (history : RenormalizedPrescribedHistory)
    (h s q : ℕ) (α : Fin 4 → Fin 4) (black white : Fin q → Fin 2)
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + 4))
    (heven : ∀ i, Even (a.words i).length)
    (child : (i : Fin (s + 1)) → RenormalizedTree (a.words i).length
      (fun j => renormalizedOccurrenceLabels black white α ((a.words i).get j)))
    (pinned : Bool) (F : RenormalizedTest 4) (hF : ContDiff ℝ ∞ F) :
    renormalizedPhysicalTreeFunctional W history
      (.vertex h s q 4 α black white a heven child) pinned false F =
      (history.normalizationRatio h)⁻¹ ^ (4 / 2) *
        renormalizedSpatialBlock a (renormalizedVertexCovariance history h black white)
          (fun i => renormalizedPhysicalTreeFunctional W history (child i)
            (pinned && decide (i = 0)) false)
          (fun x => ∫ t in (0 : ℝ)..1,
            renormalizedDirectionalInsertions (renormalizedExteriorTest α F)
              [x - renormalizedCollapsed x] (renormalizedTaylorPath x t)) := by
  rw [renormalizedPhysicalTreeFunctional]
  simp only [Bool.false_eq_true, ite_false]
  congr 2
  funext x
  exact renormalizedExteriorQuarticRemainder_eq_insertion_integral α F hF x

end TiltedIsing.Impl.RG
