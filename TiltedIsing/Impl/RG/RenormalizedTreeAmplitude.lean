-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeContraction
import Mathlib.Tactic

/-!
# Construction from one initial interaction and one prescribed history

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. We adopt the ordered GN
convention of GMT20 §6.3, items (1)–(4), and Appendix B, Eq. (B.4),
https://arxiv.org/abs/1904.07526: endpoints are initial R₀ kernels or
prescribed local monomials; each complete child word has its actual field
selection; the vertex is its normalized Gaussian truncated expectation;
non-root internal vertices carry R; the root is kept unlocalized, or tested
against L for a beta coefficient. Children contribute 1/s! at an s-child
vertex. Ordered initial kernels are inserted with 1/n!; choosing a root
occurrence converts this to the endpoint norm's 1/(n−1)!.

The definition uses the ordered kernel and actual shell
interpolation, and the actual cumulant has the proved integrated forest
representation. Local linear monomials are derivatives of evaluation on
tests, not arbitrary coefficients assigned to spatial blocks. One endpoint
anchor is fixed at zero; all other anchors are summed over ℤ². This is the
translation-reduced, infinite-volume coefficient convention.

This module constructs the formula. Absolute convergence and the
short-memory comparison of this formula with the previous scalar
majorants are separate assertions, not fields of any carrier here.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A prescribed history, rather than the solution of a flow equation
(Theorem 5.17 [`thm:conditional-renormalized-trees`]). These are the local dimensionless coefficients,
normalization ratios and normalized shell data themselves. There is no
field asserting an estimate of a contracted amplitude. -/
structure RenormalizedPrescribedHistory where
  localCoefficients : ℕ → RGOrderedKernelLocalPart
  normalizationRatio : ℕ → ℂ
  shellData : ℕ → InfraredShellData

/-- Ordered field-selected GN trees (Theorem 5.17 [`thm:conditional-renormalized-trees`]). The occurrence
partition is the field-selection data: every complete child word is kept
in its original order. The output degree may be zero for the vacuum term.
Evenness applies to complete vertices, not to their integrated subwords.
Scale admissibility is stated separately, so this carrier has no estimate
among its constructors. -/
inductive RenormalizedTree : (n : ℕ) → (Fin n → Fin 4) → Type where
  | initial (k : ℕ) (heven : Even (k + 2)) (α : Fin (k + 2) → Fin 4) :
      RenormalizedTree (k + 2) α
  | quadraticConstant (h : ℕ) (ω : Fin 2) :
      RenormalizedTree 2 (rgLocalQuadraticLabels ω)
  | quadraticSlope (h : ℕ) (ω : Fin 2) (axis : Fin 2) :
      RenormalizedTree 2 (rgLocalQuadraticLabels ω)
  | quartic (h : ℕ) : RenormalizedTree 4 rgLocalQuarticLabels
  | vertex (h s q n : ℕ) (α : Fin n → Fin 4)
      (black white : Fin q → Fin 2)
      (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
      (heven : ∀ i, Even (a.words i).length)
      (child : (i : Fin (s + 1)) → RenormalizedTree (a.words i).length
        (fun j => renormalizedOccurrenceLabels black white α ((a.words i).get j))) :
      RenormalizedTree n α

/-- Scale of the endpoint or internal root of a GN subtree. -/
@[expose] def RenormalizedTree.scale : {n : ℕ} → {α : Fin n → Fin 4} →
    RenormalizedTree n α → ℕ
  | _, _, .initial _ _ _ => 0
  | _, _, .quadraticConstant h _ => h
  | _, _, .quadraticSlope h _ _ => h
  | _, _, .quartic h => h
  | _, _, .vertex h _ _ _ _ _ _ _ _ _ => h

/-- Local endpoint role, independent of the indexed output type. -/
@[expose] def RenormalizedTree.IsLocalEndpoint : {n : ℕ} → {α : Fin n → Fin 4} →
    RenormalizedTree n α → Prop
  | _, _, .quadraticConstant _ _ => True
  | _, _, .quadraticSlope _ _ _ => True
  | _, _, .quartic _ => True
  | _, _, _ => False

/-- Internal vertex role, independent of the indexed output type. -/
@[expose] def RenormalizedTree.IsInternal : {n : ℕ} → {α : Fin n → Fin 4} →
    RenormalizedTree n α → Prop
  | _, _, .vertex _ _ _ _ _ _ _ _ _ _ => True
  | _, _, _ => False

/-- Integrated black and white labels enumerate their first appearance in
child order. This removes the artificial q!² relabeling of integrated
occurrences when decorated trees are summed (GMT20 §6.3). -/
@[expose] def renormalizedCanonicalIntegratedOrder {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n)) : Prop :=
  let word := (List.ofFn a.words).flatten
  word.filter (fun j => j.val < q) =
    List.ofFn (fun i : Fin q => Fin.castAdd n (Fin.castAdd q i)) ∧
  word.filter (fun j => q ≤ j.val ∧ j.val < q + q) =
    List.ofFn (fun i : Fin q => Fin.castAdd n (Fin.natAdd q i))

/-- Source scale nesting in the convention j=−h. Local endpoints occur
at branching vertices; a chain may precede an initial R₀ endpoint.
Empty-output subtrees cannot be children of an internal vertex. -/
@[expose] def RenormalizedTree.IsAdmissible : {n : ℕ} → {α : Fin n → Fin 4} →
    RenormalizedTree n α → Prop
  | _, _, .initial _ _ _ => True
  | _, _, .quadraticConstant _ _ => True
  | _, _, .quadraticSlope _ _ _ => True
  | _, _, .quartic _ => True
  | _, _, .vertex h s _ _ _ _ _ a _ child =>
      renormalizedCanonicalIntegratedOrder a ∧
      ∀ i, 2 ≤ (a.words i).length ∧ (child i).IsAdmissible ∧ (child i).scale ≤ h ∧
        ((child i).IsLocalEndpoint → 1 ≤ s ∧ (child i).scale = h) ∧
        ((child i).IsInternal → (child i).scale < h)

/-- Fix the unique distinguished endpoint anchor; every other endpoint
anchor is summed. There is no volume cutoff (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def renormalizedAnchorSum (pinned : Bool)
    (F : (ℤ × ℤ) → ℂ) : ℂ := if pinned then F (0, 0) else ∑' a, F a

/-- The spatial action of an initial ordered R₀ endpoint, selected from
one V₀. Flavor, occurrence order, all relative positions, and the initial
Taylor subtraction are retained (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def renormalizedInitialEndpoint
    (V₀ : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 2) → Fin 4) (pinned : Bool) (F : RenormalizedTest (k + 2)) : ℂ :=
  (Nat.factorial (k + 2) : ℂ)⁻¹ * renormalizedAnchorSum pinned (fun a =>
    ∑' x : RGAnchoredPositionTuple (k + 1), V₀.coefficient (k + 2) α x.1 *
      renormalizedTestRemainder (k + 2) α F
        (fun i => rgIntegerDisplacement (x.1 i + a)))

/-- The canonical position direction for a local quadratic derivative.
The first field stays fixed (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] def renormalizedLocalDirection (axis : Fin 2) : RenormalizedPositions 2 :=
  fun i => if i = 1 then (if axis = 0 then (1, 0) else (0, 1)) else (0, 0)

/-- In position space a local Fourier multiplier q_a is −i times a
coordinate derivative of the test. This fixes the Fourier convention at
local endpoints (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def renormalizedLocalDerivative (axis : Fin 2)
    (F : RenormalizedTest 2) (a : ℤ × ℤ) : ℂ :=
  -Complex.I * deriv (fun t : ℝ =>
    F (fun i => rgIntegerDisplacement a + t • renormalizedLocalDirection axis i)) 0

/-- The physical shell covariance between actual occurrence positions,
with the Fermi phase already removed as required. -/
@[expose] noncomputable def renormalizedVertexCovariance
    (history : RenormalizedPrescribedHistory) (h : ℕ) {q n : ℕ}
    (black white : Fin q → Fin 2) (x : RenormalizedPositions (q + q + n)) :
    Matrix (Fin q) (Fin q) ℂ := fun i j =>
  if black i = white j then
    shellCovarianceInterpolation (history.shellData h) h (black i)
      (x (Fin.castAdd n (Fin.castAdd q i)) - x (Fin.castAdd n (Fin.natAdd q j)))
  else 0

/-- The actual prescribed-history GN amplitude as a functional of an
external test. A child uses its own endpoint data from the SAME V₀ and
history. All non-root internal outputs are acted on by the dual R.
The Gaussian cumulant supplies the field-selection signs and all forest
interpolations. Normalization ratios are retained at every internal vertex,
as in GMT20 Appendix B, Eq. (B.4) (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def renormalizedTreeFunctional
    (V₀ : RGTranslationInvariantOrderedKernel) (history : RenormalizedPrescribedHistory) :
    {n : ℕ} → {α : Fin n → Fin 4} → RenormalizedTree n α →
      Bool → Bool → RenormalizedTest n → ℂ
  | _, _, .initial k _ α, pinned, _, F => renormalizedInitialEndpoint V₀ k α pinned F
  | _, _, .quadraticConstant h ω, pinned, _, F =>
      ((infraredScale (history.shellData h) h : ℝ) : ℂ) *
        (history.localCoefficients h).quadraticConstant ω *
          renormalizedAnchorSum pinned (fun a => F (fun _ => rgIntegerDisplacement a))
  | _, _, .quadraticSlope h ω axis, pinned, _, F =>
      (history.localCoefficients h).quadraticSlope ω axis *
        renormalizedAnchorSum pinned (renormalizedLocalDerivative axis F)
  | _, _, .quartic h, pinned, _, F =>
      (history.localCoefficients h).quarticValue *
        renormalizedAnchorSum pinned (fun a => F (fun _ => rgIntegerDisplacement a))
  | n, α, .vertex h s _ _ _ black white a _ child, pinned, root, F =>
      (history.normalizationRatio h)⁻¹ ^ (n / 2) *
        renormalizedSpatialBlock a (renormalizedVertexCovariance history h black white)
          (fun i => renormalizedTreeFunctional V₀ history (child i)
            (pinned && decide (i = 0)) false)
          (if root then F else renormalizedTestRemainder n α F)

/-- Fourier test also in the zero-field (vacuum) sector. -/
@[expose] noncomputable def renormalizedOutputFourierTest :
    (n : ℕ) → (Fin n → ℝ × ℝ) → RenormalizedTest n
  | 0, _ => fun _ => 1
  | _ + 1, q => renormalizedFourierTest q

/-- One infinite-volume, translation-reduced GN Fourier amplitude from a
single initial interaction and prescribed history (Theorem 5.17 [`thm:conditional-renormalized-trees`]).
Convergence is an obligation proved separately; it is not a field supplied
with τ or the history. -/
@[expose] noncomputable def renormalizedTreeAmplitude
    (V₀ : RGTranslationInvariantOrderedKernel) (history : RenormalizedPrescribedHistory)
    {n : ℕ} {α : Fin n → Fin 4} (τ : RenormalizedTree n α)
    (q : Fin n → ℝ × ℝ) : ℂ :=
  renormalizedTreeFunctional V₀ history τ true true (renormalizedOutputFourierTest n q)

/-- Root localization of the SAME GN amplitude gives a beta-function term
(Theorem 5.17 [`thm:conditional-renormalized-trees`]). Internal R insertions are unchanged. -/
@[expose] noncomputable def renormalizedTreeBetaAmplitude
    (V₀ : RGTranslationInvariantOrderedKernel) (history : RenormalizedPrescribedHistory)
    {n : ℕ} {α : Fin n → Fin 4} (τ : RenormalizedTree n α)
    (q : Fin n → ℝ × ℝ) : ℂ :=
  renormalizedTreeFunctional V₀ history τ true true
    (renormalizedTestLocalization n α (renormalizedOutputFourierTest n q))

/-- Transport of the constructed tree vertex to the factorial-normalized
spatial block with the actual forest integral. This identity retains the
actual recursively constructed child functionals and the actual ordered R.
It does not replace them with arbitrary endpoint or vertex arrays. -/
theorem renormalizedTreeFunctional_vertex_eq_forest
    (V₀ : RGTranslationInvariantOrderedKernel) (history : RenormalizedPrescribedHistory)
    (h s q n : ℕ) (α : Fin n → Fin 4) (black white : Fin q → Fin 2)
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (child : (i : Fin (s + 1)) → RenormalizedTree (a.words i).length
      (fun j => renormalizedOccurrenceLabels black white α ((a.words i).get j)))
    (pinned root : Bool) (F : RenormalizedTest n) :
    renormalizedTreeFunctional V₀ history
      (.vertex h s q n α black white a heven child) pinned root F =
      (history.normalizationRatio h)⁻¹ ^ (n / 2) *
        ((Nat.factorial (s + 1) : ℂ)⁻¹ * renormalizedTensorEvaluation
          (fun i => (a.words i).length)
          (fun i => renormalizedTreeFunctional V₀ history (child i)
            (pinned && decide (i = 0)) false)
          (fun x => let y := renormalizedOccurrencePositions a x
            gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors n)
              (renormalizedVertexCovariance history h black white y)
              (renormalizedExternalMonomial n) *
                (if root then F else renormalizedTestRemainder n α F)
                  (renormalizedExternalPositions y))) := by
  rw [renormalizedTreeFunctional,
    renormalizedSpatialBlock_eq_forest a heven]

end TiltedIsing.Impl.RG
