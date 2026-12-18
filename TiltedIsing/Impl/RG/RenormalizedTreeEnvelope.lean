-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreePhysicalAmplitude
public import TiltedIsing.Impl.RG.ShortMemoryExponents
import Mathlib.Tactic

/-!
# Summable weighted jets as a tree induction invariant

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. An envelope certificate retains the
individual coefficients of an actual series, their summability, and
their dimensional mass. In particular a bound on the evaluated series
alone is not an envelope certificate. Derivative orders have separate
weights, as required for coupled Taylor insertions.

The structural induction below concerns the physical exterior recursion.
Its conclusion carries the certificates, so a parent receives them from
the child induction hypotheses. The local vertex closure is an explicit
obligation of the distinctly named conditional helper; this module does
not declare the source short-memory theorem.
-/

public section
open Classical
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- A weighted jet envelope of an actual raw series (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).
The mass is specified before choosing the coefficient envelope. All
mixed derivatives are operator norms on the full parameter space. -/
structure RenormalizedJetEnvelope {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : I → E → ℂ) (W : ℕ → E → ℝ) (mass : ℕ → ℝ) where
  coefficient : ℕ → I → ℝ
  weight_continuous : ∀ d, Continuous (W d)
  weight_nonneg : ∀ d z, 0 ≤ W d z
  smooth : ∀ p, ContDiff ℝ ∞ (J p)
  nonneg : ∀ d p, 0 ≤ coefficient d p
  summable : ∀ d, Summable (coefficient d)
  mass_le : ∀ d, (∑' p, coefficient d p) ≤ mass d
  jet_le : ∀ d p z, ‖iteratedFDeriv ℝ d (J p) z‖ ≤ coefficient d p * W d z

/-- Absolute convergence, smoothness, and termwise differentiation follow
from the certificate. No convention for a divergent series is used. -/
theorem RenormalizedJetEnvelope.evaluate {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : I → E → ℂ} {W : ℕ → E → ℝ} {mass : ℕ → ℝ}
    (h : RenormalizedJetEnvelope J W mass) :
    ContDiff ℝ ∞ (fun z => ∑' p, J p z) ∧ ∀ d z,
      Summable (fun p => ‖iteratedFDeriv ℝ d (J p) z‖) ∧
      iteratedFDeriv ℝ d (fun y => ∑' p, J p y) z =
        ∑' p, iteratedFDeriv ℝ d (J p) z ∧
      ‖iteratedFDeriv ℝ d (fun y => ∑' p, J p y) z‖ ≤ mass d * W d z := by
  have hs := renormalizedWeightedSeries_orderWeights J h.coefficient W
    h.weight_continuous h.weight_nonneg h.smooth h.summable h.nonneg h.jet_le
  refine ⟨hs.1, fun d z => ⟨(hs.2 d z).1, (hs.2 d z).2.1, ?_⟩⟩
  exact (hs.2 d z).2.2.trans
    (mul_le_mul_of_nonneg_right (h.mass_le d) (h.weight_nonneg d z))

/-- Enlarging the dimensional budget leaves the raw coefficients intact.
This is useful when the degree reserve is applied after the Wick sum. -/
@[expose] def RenormalizedJetEnvelope.mono {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : I → E → ℂ} {W : ℕ → E → ℝ} {mass mass' : ℕ → ℝ}
    (h : RenormalizedJetEnvelope J W mass) (hm : ∀ d, mass d ≤ mass' d) :
    RenormalizedJetEnvelope J W mass' :=
  { h with mass_le := fun d => (h.mass_le d).trans (hm d) }

/-- Normalizations, endpoint activities and ordered factorials multiply
every raw jet coefficient by their modulus. They are not discarded when
forming the induction invariant. -/
@[expose] noncomputable def RenormalizedJetEnvelope.const_mul {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : I → E → ℂ} {W : ℕ → E → ℝ} {mass : ℕ → ℝ}
    (h : RenormalizedJetEnvelope J W mass) (c : ℂ) :
    RenormalizedJetEnvelope (fun p z => c * J p z) W (fun d => ‖c‖ * mass d) where
  coefficient d p := ‖c‖ * h.coefficient d p
  weight_continuous := h.weight_continuous
  weight_nonneg := h.weight_nonneg
  smooth p := (h.smooth p).const_smul c
  nonneg d p := mul_nonneg (norm_nonneg _) (h.nonneg d p)
  summable d := (h.summable d).mul_left _
  mass_le d := by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (h.mass_le d) (norm_nonneg _)
  jet_le d p z := by
    change ‖iteratedFDeriv ℝ d (fun z => c • J p z) z‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((h.smooth p).of_le (by simp)).contDiffAt,
      norm_smul]
    exact (mul_le_mul_of_nonneg_left (h.jet_le d p z) (norm_nonneg _)).trans_eq
      (by ring)

/-- Form a certificate from the finite marked Wick channels. The child
envelopes supply `w` and their masses `N`; spanning-shell rows supply `B`.
The construction proves joint summability and the mass bound, rather
than taking either as an input on the evaluated vertex. Derivative orders
may use different weights. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
@[expose] noncomputable def renormalizedJetEnvelope_of_wickChannels
    {I V X E : Type*} [Fintype I] [Fintype V] [AddCommGroup X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : I → Type*}
    (root : V) (channels : ℕ → ℕ)
    (G : (d : ℕ) → Fin (channels d) → SimpleGraph V)
    (hc : ∀ d j, (G d j).Connected) (branches : ℕ)
    (c : (d : ℕ) → Fin (channels d) → ℝ) (hc0 : ∀ d j, 0 ≤ c d j)
    (w : (d : ℕ) → Fin (channels d) → (i : I) → Y i → ℝ)
    (N : (d : ℕ) → Fin (channels d) → I → ℝ)
    (hw : ∀ d j i y, 0 ≤ w d j i y) (hsw : ∀ d j i, Summable (w d j i))
    (hN : ∀ d j i, ∑' y, w d j i y ≤ N d j i)
    (row : (d : ℕ) → Fin (channels d) → ((i : I) → Y i) →
      {v : V // v ≠ root} → X → ℝ)
    (B : (d : ℕ) → Fin (channels d) → {v : V // v ≠ root} → ℝ)
    (hB : ∀ d j i, 0 ≤ B d j i) (hr : ∀ d j y i x, 0 ≤ row d j y i x)
    (hsr : ∀ d j y i, Summable (row d j y i))
    (hrB : ∀ d j y i, ∑' x, row d j y i x ≤ B d j i)
    (J : ((i : I) → Y i) × {x : V → X // x root = 0} → E → ℂ)
    (W : ℕ → E → ℝ) (hW : ∀ d, Continuous (W d))
    (hW0 : ∀ d x, 0 ≤ W d x) (hJ : ∀ p, ContDiff ℝ ∞ (J p))
    (hd : ∀ d p x, ‖iteratedFDeriv ℝ d (J p) x‖ ≤
      (∑ j, renormalizedJointWickEnvelope (G d j) (hc d j) root
        (c d j) branches (w d j) (row d j) p) * W d x) :
    RenormalizedJetEnvelope J W (fun d =>
      ∑ j, c d j * (Nat.factorial branches : ℝ)⁻¹ *
        (∏ i, N d j i) * ∏ i, B d j i) := by
  have he d j := renormalizedJointWickEnvelope_summable (G d j) (hc d j) root
    (c d j) (hc0 d j) branches (w d j) (N d j) (hw d j) (hsw d j) (hN d j)
    (row d j) (B d j) (hB d j) (hr d j) (hsr d j) (hrB d j)
  refine ⟨(fun d p => ∑ j, renormalizedJointWickEnvelope (G d j) (hc d j) root
      (c d j) branches (w d j) (row d j) p), hW, hW0, hJ, ?_, ?_, ?_, hd⟩
  · intro d p
    apply Finset.sum_nonneg
    intro j _
    unfold renormalizedJointWickEnvelope
    exact mul_nonneg (mul_nonneg (mul_nonneg (hc0 d j) (by positivity))
      (Finset.prod_nonneg (fun i _ => hw d j i _)))
      (Finset.prod_nonneg (fun i _ => hr d j _ i _))
  · intro d
    exact summable_sum (fun j _ => (he d j).1)
  · intro d
    rw [Summable.tsum_finsetSum (fun j _ => (he d j).1)]
    exact Finset.sum_le_sum (fun j _ => (he d j).2)

/-- Engineering mass of a root coefficient before localization, the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Here σ is the positive momentum scale, not its index. -/
@[expose] noncomputable def renormalizedTreeEngineeringMass (f : ℕ) (σ : ℝ) : ℝ :=
  σ ^ ((2 : ℝ) - (f : ℝ) / 2)

/-- The complete normalized child/parent scale factor. The exponent
contains engineering rescaling, the child's R gain, and the prescribed
normalization loss (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). A zero gap contributes exactly one. -/
@[expose] noncomputable def renormalizedTreeEnvelopeGap
    (loss : ℝ) (f gap : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(((f : ℝ) / 2 + shortMemoryLocalizationGain f - 2 - loss * f) *
    (gap : ℝ)))

/-- The same fixed smallness choice controls all child degrees and every
scale gap; it is made before the tree, its range, or its derivative order.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem renormalizedTreeEnvelopeGap_le {loss : ℝ} (hloss : loss ≤ 1 / 96)
    (f gap : ℕ) (hf : Even f) (hf₂ : 2 ≤ f) :
    renormalizedTreeEnvelopeGap loss f gap ≤
      (2 : ℝ) ^ (-((15 / 16 : ℝ) * (gap : ℝ))) := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact neg_le_neg (mul_le_mul_of_nonneg_right
    (shortMemory_degree_uniform_reserve f hf hf₂ hloss) (Nat.cast_nonneg gap))

/-- Reserving the marked-path exponent leaves an actually summable
factor at every scale gap. No cutoff on tree height is needed. -/
theorem renormalizedTreeEnvelopeGap_marked {loss : ℝ} (hloss : loss ≤ 1 / 96)
    (f gap : ℕ) (hf : Even f) (hf₂ : 2 ≤ f) :
    renormalizedTreeEnvelopeGap loss f gap ≤
      (2 : ℝ) ^ (-(recursionDerivativeExponent * (gap : ℝ))) *
        ((2 : ℝ) ^ (-(1 / 16 : ℝ))) ^ gap := by
  rw [← shortMemory_chain_reserve gap]
  exact renormalizedTreeEnvelopeGap_le hloss f gap hf hf₂

/-- The center-coordinate Fermi phase is constant in the free test
parameters. It preserves the individual jet coefficients and their
dimensional mass, even for an unpinned endpoint (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def RenormalizedJetEnvelope.unit_twist {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : I → E → ℂ} {W : ℕ → E → ℝ} {mass : ℕ → ℝ}
    (h : RenormalizedJetEnvelope J W mass) (phase : I → ℂ)
    (hphase : ∀ p, ‖phase p‖ = 1) :
    RenormalizedJetEnvelope (fun p z => phase p * J p z) W mass where
  coefficient := h.coefficient
  weight_continuous := h.weight_continuous
  weight_nonneg := h.weight_nonneg
  smooth p := (h.smooth p).const_smul (phase p)
  nonneg := h.nonneg
  summable := h.summable
  mass_le := h.mass_le
  jet_le d p z := by
    change ‖iteratedFDeriv ℝ d (fun z => phase p • J p z) z‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((h.smooth p).of_le (by simp)).contDiffAt,
      norm_smul, hphase, one_mul]
    exact h.jet_le d p z

/-- Construct the pinned initial-leaf coefficient envelope from the
kernel's spatial moments and a normalized raw test-jet budget. No
summability or estimate of the evaluated initial child is assumed.
The remainder and exterior projection have already been applied in G,
so the test budget can use their two/one localization moments.
Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
@[expose] noncomputable def renormalizedInitialJetEnvelope_of_momentTestJets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V₀ : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 2) → Fin 4)
    (G : RGAnchoredPositionTuple (k + 1) → E → ℂ)
    (order : ℕ → ℕ) (W : ℕ → E → ℝ)
    (hW : ∀ d, Continuous (W d)) (hW0 : ∀ d z, 0 ≤ W d z)
    (hG : ∀ x, ContDiff ℝ ∞ (G x))
    (hjet : ∀ d x z, ‖iteratedFDeriv ℝ d (G x) z‖ ≤
      (1 + rgAnchoredTupleLength x) ^ order d * W d z) :
    RenormalizedJetEnvelope
      (fun x z => V₀.coefficient (k + 2) α x.1 * G x z) W
      (fun d => ∑' x : RGAnchoredPositionTuple (k + 1),
        ‖V₀.coefficient (k + 2) α x.1‖ *
          (1 + rgAnchoredTupleLength x) ^ order d) where
  coefficient d x := ‖V₀.coefficient (k + 2) α x.1‖ *
    (1 + rgAnchoredTupleLength x) ^ order d
  weight_continuous := hW
  weight_nonneg := hW0
  smooth x := (hG x).const_smul (V₀.coefficient (k + 2) α x.1)
  nonneg d x := by
    have hL : 0 ≤ rgAnchoredTupleLength x :=
      Finset.sum_nonneg (fun _ _ => momentumNorm_nonneg _)
    positivity
  summable d := V₀.moment_summable (k + 1) α (order d)
  mass_le _ := le_rfl
  jet_le d x z := by
    change ‖iteratedFDeriv ℝ d (fun z => V₀.coefficient (k + 2) α x.1 • G x z) z‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((hG x).of_le (by simp)).contDiffAt, norm_smul]
    exact (mul_le_mul_of_nonneg_left (hjet d x z) (norm_nonneg _)).trans_eq (by ring)

/-- Exact physical initial series: its center phase is retained, and
exterior projection precedes the ordered remainder. The coefficients
include the initial factorial. -/
@[expose] noncomputable def renormalizedPhysicalInitialJetSeries {E : Type*}
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 2) → Fin 4) (pinned : Bool)
    (F : E → RenormalizedTest (k + 2))
    (p : (ℤ × ℤ) × RGAnchoredPositionTuple (k + 1)) (z : E) : ℂ :=
  (Nat.factorial (k + 2) : ℂ)⁻¹ *
    (infraredFermiPhase W.fermiPoint α (fun i => p.2.1 i + p.1) *
      renormalizedInitialMixedIntegrand W.lattice k α pinned
        (fun z => renormalizedExteriorTest α (F z)) p z)

/-- Express a physical test in coordinates relative to a chosen spatial
anchor (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] def renormalizedTranslateTest {n : ℕ} (a : ℤ × ℤ)
    (F : RenormalizedTest n) : RenormalizedTest n :=
  fun x => F (fun i => x i + rgIntegerDisplacement a)

/-- Exterior projection commutes with changing the spatial origin. -/
theorem renormalizedExteriorTest_translate {n : ℕ} (α : Fin n → Fin 4)
    (a : ℤ × ℤ) (F : RenormalizedTest n) (x : RenormalizedPositions n) :
    renormalizedExteriorTest α (renormalizedTranslateTest a F) x =
      renormalizedExteriorTest α F (fun i => x i + rgIntegerDisplacement a) := by
  rfl

/-- Localization changes relative positions only; its dual Taylor
operator commutes with changing the anchor. -/
theorem renormalizedTestRemainder_translate (n : ℕ) (α : Fin n → Fin 4)
    (a : ℤ × ℤ) (F : RenormalizedTest n) (x : RenormalizedPositions n) :
    renormalizedTestRemainder n α (renormalizedTranslateTest a F) x =
      renormalizedTestRemainder n α F (fun i => x i + rgIntegerDisplacement a) := by
  have hpath {k : ℕ} (y : RenormalizedPositions (k + 1)) (t : ℝ) :
      (fun i => renormalizedTaylorPath y t i + rgIntegerDisplacement a) =
        renormalizedTaylorPath (fun i => y i + rgIntegerDisplacement a) t := by
    funext i
    simp only [renormalizedTaylorPath, add_sub_add_right_eq_sub]
    abel
  unfold renormalizedTestRemainder
  by_cases h₂ : n = 2
  · subst n
    simp only [renormalizedTestLocalization]
    split_ifs
    · have hd : deriv (fun t => renormalizedTranslateTest a F
          (renormalizedTaylorPath x t)) 0 =
          deriv (fun t => F (renormalizedTaylorPath
            (fun i => x i + rgIntegerDisplacement a) t)) 0 := by
        apply congrArg (fun g : ℝ → ℂ => deriv g 0)
        funext t
        exact congrArg F (hpath x t)
      dsimp only [renormalizedTranslateTest, renormalizedCollapsed] at hd ⊢
      rw [hd]
      rfl
    · rfl
  · by_cases h₄ : n = 4
    · subst n
      simp only [renormalizedTestLocalization]
      split_ifs <;> rfl
    · cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
          cases n with
          | zero => exact (h₂ rfl).elim
          | succ n =>
            cases n with
            | zero => rfl
            | succ n =>
              cases n with
              | zero => exact (h₄ rfl).elim
              | succ n => rfl

/-- The center Fermi character retained by a translated physical tree.
Contracted black/white phases cancel, leaving the external character. -/
@[expose] noncomputable def renormalizedTreeAnchorPhase
    (W : RenormalizedQuasiparticleInteraction) {n : ℕ}
    (α : Fin n → Fin 4) (a : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * ((sourceMomentumDot
    (∑ i, infraredSignedMomentum (α i) (W.fermiPoint (infraredLabelFlavor (α i))))
    (rgIntegerDisplacement a)) : ℂ))

/-- Actual physical tree action with its distinguished position at a.
The origin recursion is evaluated in relative coordinates, and the full
center Fermi character is retained. No absolute anchor sum is taken. -/
@[expose] noncomputable def renormalizedPhysicalTreeFunctionalAtAnchor
    (W : RenormalizedQuasiparticleInteraction) (H : RenormalizedPrescribedHistory)
    {n : ℕ} {α : Fin n → Fin 4} (τ : RenormalizedTree n α)
    (a : ℤ × ℤ) (root : Bool) (F : RenormalizedTest n) : ℂ :=
  renormalizedTreeAnchorPhase W α a *
    renormalizedPhysicalTreeFunctional W H τ true root (renormalizedTranslateTest a F)

/-- The anchored family at zero is precisely the original physical
amplitude convention. -/
theorem renormalizedPhysicalTreeFunctionalAtAnchor_zero
    (W : RenormalizedQuasiparticleInteraction) (H : RenormalizedPrescribedHistory)
    {n : ℕ} {α : Fin n → Fin 4} (τ : RenormalizedTree n α)
    (root : Bool) (F : RenormalizedTest n) :
    renormalizedPhysicalTreeFunctionalAtAnchor W H τ 0 root F =
      renormalizedPhysicalTreeFunctional W H τ true root F := by
  have ht : renormalizedTranslateTest 0 F = F := by
    funext x
    change F (fun i => x i + rgIntegerDisplacement 0) = F x
    apply congrArg F
    funext i
    have hz : rgIntegerDisplacement 0 = (0 : ℝ × ℝ) := by
      ext <;> norm_num [rgIntegerDisplacement]
    rw [hz, add_zero]
  simp [renormalizedPhysicalTreeFunctionalAtAnchor, renormalizedTreeAnchorPhase,
    sourceMomentumDot, rgIntegerDisplacement, ht]

/-- Pinned weighted jets, Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. `a` is
one unsummed anchor; `p` consists of relative positions and channel choices.
The SAME summable coefficient dominates every anchor. Thus the mass is
an upper bound on the supremum of the relative sums, with no sum over a.
The weight uses coordinates relative to a and is independent of a. -/
structure RenormalizedPinnedJetEnvelope {A E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : A → I → E → ℂ) (W : ℕ → E → ℝ) (mass : ℕ → ℝ) where
  coefficient : ℕ → I → ℝ
  at_anchor : ∀ a, RenormalizedJetEnvelope (J a) W mass
  coefficient_eq : ∀ a, (at_anchor a).coefficient = coefficient

/-- Relative summation and differentiation at an arbitrary anchor. The
bound is uniform in that anchor, so no anchor summability is needed. -/
theorem RenormalizedPinnedJetEnvelope.evaluate {A E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : A → I → E → ℂ} {W : ℕ → E → ℝ} {mass : ℕ → ℝ}
    (h : RenormalizedPinnedJetEnvelope J W mass) (a : A) :
    ContDiff ℝ ∞ (fun z => ∑' p, J a p z) ∧ ∀ d z,
      Summable (fun p => ‖iteratedFDeriv ℝ d (J a p) z‖) ∧
      iteratedFDeriv ℝ d (fun y => ∑' p, J a p y) z =
        ∑' p, iteratedFDeriv ℝ d (J a p) z ∧
      ‖iteratedFDeriv ℝ d (fun y => ∑' p, J a p y) z‖ ≤ mass d * W d z :=
  (h.at_anchor a).evaluate

/-- The sum of absolute relative jets, uniformly in the unsummed anchor.
This controls the pinned kernel norm itself, before cancellation in the
relative series. -/
theorem RenormalizedPinnedJetEnvelope.relativeMass_le {A E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : A → I → E → ℂ} {W : ℕ → E → ℝ} {mass : ℕ → ℝ}
    (h : RenormalizedPinnedJetEnvelope J W mass) (d : ℕ) (a : A) (z : E) :
    (∑' p, ‖iteratedFDeriv ℝ d (J a p) z‖) ≤ mass d * W d z := by
  have e := h.at_anchor a
  calc
    _ ≤ ∑' p, e.coefficient d p * W d z :=
      ((h.evaluate a).2 d z).1.tsum_le_tsum (fun p => e.jet_le d p z)
        ((e.summable d).mul_right _)
    _ = (∑' p, e.coefficient d p) * W d z := tsum_mul_right
    _ ≤ _ := mul_le_mul_of_nonneg_right (e.mass_le d) (e.weight_nonneg d z)

/-- Supremum-over-one-anchor form of the pinned norm, with absolute
summation only over the relative coefficient index. -/
theorem RenormalizedPinnedJetEnvelope.pinnedNorm_le {A E I : Type*} [Nonempty A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : A → I → E → ℂ} {W : ℕ → E → ℝ} {mass : ℕ → ℝ}
    (h : RenormalizedPinnedJetEnvelope J W mass) (d : ℕ) (z : E) :
    (⨆ a, ∑' p, ‖iteratedFDeriv ℝ d (J a p) z‖) ≤ mass d * W d z := by
  exact ciSup_le (fun a => h.relativeMass_le d a z)

/-- Uniform dimensional budget enlargement at every anchor. -/
@[expose] def RenormalizedPinnedJetEnvelope.mono {A E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : A → I → E → ℂ} {W : ℕ → E → ℝ} {mass mass' : ℕ → ℝ}
    (h : RenormalizedPinnedJetEnvelope J W mass) (hm : ∀ d, mass d ≤ mass' d) :
    RenormalizedPinnedJetEnvelope J W mass' where
  coefficient := h.coefficient
  at_anchor a := (h.at_anchor a).mono hm
  coefficient_eq a := h.coefficient_eq a

/-- Normalization ratios multiply relative coefficients and their masses,
without introducing a summation over the anchor. -/
@[expose] noncomputable def RenormalizedPinnedJetEnvelope.const_mul {A E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : A → I → E → ℂ} {W : ℕ → E → ℝ} {mass : ℕ → ℝ}
    (h : RenormalizedPinnedJetEnvelope J W mass) (c : ℂ) :
    RenormalizedPinnedJetEnvelope (fun a p z => c * J a p z) W
      (fun d => ‖c‖ * mass d) where
  coefficient d p := ‖c‖ * h.coefficient d p
  at_anchor a := (h.at_anchor a).const_mul c
  coefficient_eq a := by
    funext d p
    change ‖c‖ * (h.at_anchor a).coefficient d p = _
    rw [h.coefficient_eq a]

/-- A local pinned leaf has a singleton relative index, uniformly over
all translations. Smoothness and normalized test jets are properties of
the test carrier; no absolute-position envelope is assumed. -/
@[expose] noncomputable def RenormalizedPinnedJetEnvelope.singleton {A E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : A → E → ℂ) (W : ℕ → E → ℝ) (mass : ℕ → ℝ)
    (hW : ∀ d, Continuous (W d)) (hW0 : ∀ d z, 0 ≤ W d z)
    (hm : ∀ d, 0 ≤ mass d) (hJ : ∀ a, ContDiff ℝ ∞ (J a))
    (hj : ∀ d a z, ‖iteratedFDeriv ℝ d (J a) z‖ ≤ mass d * W d z) :
    RenormalizedPinnedJetEnvelope (fun a (_ : Unit) z => J a z) W mass where
  coefficient d _ := mass d
  at_anchor a :=
    { coefficient := fun d _ => mass d
      weight_continuous := hW
      weight_nonneg := hW0
      smooth := fun _ => hJ a
      nonneg := fun d _ => hm d
      summable := fun _ => (hasSum_fintype _).summable
      mass_le := fun _ => by simp
      jet_le := fun d _ z => hj d a z }
  coefficient_eq _ := rfl

/-- Uniform pinned tree induction state. The position anchor is outside
the raw index and outside every infinite sum. All relative spatial sums,
Taylor/Wick channel sums and derivative orders remain in the certificate.
This replaces the former absolute-anchor tree invariant. -/
structure TreeEnvelope {A E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ℝ) (f : ℕ) (K : ℕ → ℝ)
    (value : A → E → ℂ) (J : A → I → E → ℂ) (W : ℕ → E → ℝ) where
  jets : RenormalizedPinnedJetEnvelope J W
    (fun d => K d * renormalizedTreeEngineeringMass f σ)
  represents : ∀ a z, value a z = ∑' p, J a p z

/-- The supremum over the anchor is controlled by the same dimensional
mass. Derivatives and relative sums are identified before taking norms. -/
theorem TreeEnvelope.bound {A E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} {f : ℕ} {K : ℕ → ℝ} {value : A → E → ℂ}
    {J : A → I → E → ℂ} {W : ℕ → E → ℝ}
    (h : TreeEnvelope σ f K value J W) (a : A) :
    ContDiff ℝ ∞ (value a) ∧ ∀ d z,
      Summable (fun p => ‖iteratedFDeriv ℝ d (J a p) z‖) ∧
      iteratedFDeriv ℝ d (value a) z = ∑' p, iteratedFDeriv ℝ d (J a p) z ∧
      ‖iteratedFDeriv ℝ d (value a) z‖ ≤
        K d * renormalizedTreeEngineeringMass f σ * W d z := by
  have he : value a = fun z => ∑' p, J a p z := funext (h.represents a)
  rw [he]
  exact h.jets.evaluate a

/-- A pinned initial relative series, with the physical Fermi phase at
its actual anchor. There is no absolute-anchor summation. -/
@[expose] noncomputable def renormalizedPhysicalInitialPinnedJetSeries {E : Type*}
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 2) → Fin 4)
    (G : (ℤ × ℤ) → RGAnchoredPositionTuple (k + 1) → E → ℂ)
    (a : ℤ × ℤ) (x : RGAnchoredPositionTuple (k + 1)) (z : E) : ℂ :=
  (Nat.factorial (k + 2) : ℂ)⁻¹ *
    W.kernel (k + 2) α (fun i => x.1 i + a) * G a x z

/-- The physical initial kernel has one relative moment envelope for ALL
anchors. Translation covariance and unit Fermi phases remove the anchor
from its absolute coefficient; the ordered factorial is retained. -/
@[expose] noncomputable def renormalizedPhysicalInitialPinnedJetEnvelope_of_momentTestJets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 2) → Fin 4)
    (G : (ℤ × ℤ) → RGAnchoredPositionTuple (k + 1) → E → ℂ)
    (order : ℕ → ℕ) (W : ℕ → E → ℝ)
    (hW : ∀ d, Continuous (W d)) (hW0 : ∀ d z, 0 ≤ W d z)
    (hG : ∀ a x, ContDiff ℝ ∞ (G a x))
    (hjet : ∀ d a x z, ‖iteratedFDeriv ℝ d (G a x) z‖ ≤
      (1 + rgAnchoredTupleLength x) ^ order d * W d z) :
    RenormalizedPinnedJetEnvelope (renormalizedPhysicalInitialPinnedJetSeries V k α G) W
      (fun d => (Nat.factorial (k + 2) : ℝ)⁻¹ *
        ∑' x : RGAnchoredPositionTuple (k + 1),
          ‖V.lattice.coefficient (k + 2) α x.1‖ *
            (1 + rgAnchoredTupleLength x) ^ order d) := by
  let b := fun d (x : RGAnchoredPositionTuple (k + 1)) =>
    (Nat.factorial (k + 2) : ℝ)⁻¹ *
      (‖V.lattice.coefficient (k + 2) α x.1‖ *
        (1 + rgAnchoredTupleLength x) ^ order d)
  have hb d x : 0 ≤ b d x := by
    have hL : 0 ≤ rgAnchoredTupleLength x :=
      Finset.sum_nonneg (fun _ _ => momentumNorm_nonneg _)
    dsimp [b]
    positivity
  refine ⟨b, ?_, ?_⟩
  · intro a
    refine ⟨b, hW, hW0, ?_, hb, ?_, ?_, ?_⟩
    · intro x
      exact (hG a x).const_smul
        ((Nat.factorial (k + 2) : ℂ)⁻¹ * V.kernel (k + 2) α (fun i => x.1 i + a))
    · intro d
      exact (V.lattice.moment_summable (k + 1) α (order d)).mul_left _
    · intro d
      exact le_of_eq (tsum_mul_left)
    · intro d x z
      change ‖iteratedFDeriv ℝ d (fun z =>
        ((Nat.factorial (k + 2) : ℂ)⁻¹ *
          V.kernel (k + 2) α (fun i => x.1 i + a)) • G a x z) z‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' ((hG a x).of_le (by simp)).contDiffAt,
        norm_smul, norm_mul, norm_inv, Complex.norm_natCast,
        renormalizedPhysicalInitialKernel_norm]
      exact (mul_le_mul_of_nonneg_left (hjet d a x z)
        (mul_nonneg (by positivity) (norm_nonneg _))).trans_eq (by dsimp [b]; ring)
  · intro a
    rfl

/-- Relative-series identity for the actual physical initial endpoint at
an arbitrary anchor. Exterior projection and R precede every norm. -/
theorem renormalizedPhysicalInitialAtAnchor_eq_relativeSeries
    {E : Type*} (V : RenormalizedQuasiparticleInteraction)
    (H : RenormalizedPrescribedHistory) (k : ℕ) (heven : Even (k + 2))
    (α : Fin (k + 2) → Fin 4) (root : Bool) (F : E → RenormalizedTest (k + 2))
    (anchor : ℤ × ℤ) (z : E) :
    renormalizedPhysicalTreeFunctionalAtAnchor V H (.initial k heven α) anchor root (F z) =
      ∑' x, renormalizedPhysicalInitialPinnedJetSeries V k α
        (fun a x z => renormalizedTestRemainder (k + 2) α
          (renormalizedExteriorTest α (F z))
          (fun i => rgIntegerDisplacement (x.1 i + a))) anchor x z := by
  unfold renormalizedPhysicalTreeFunctionalAtAnchor renormalizedPhysicalTreeFunctional
    renormalizedPhysicalInitialEndpoint renormalizedAnchorSum
  simp only [ite_true]
  have hz (b : ℤ × ℤ) : b + (0, 0) = b := by ext <;> simp
  simp_rw [hz]
  calc
    _ = ∑' x : RGAnchoredPositionTuple (k + 1),
        renormalizedTreeAnchorPhase V α anchor *
          ((Nat.factorial (k + 2) : ℂ)⁻¹ *
            (V.kernel (k + 2) α x.1 *
              renormalizedTestRemainder (k + 2) α
                (renormalizedExteriorTest α (renormalizedTranslateTest anchor (F z)))
                (fun i => rgIntegerDisplacement (x.1 i)))) := by
      rw [tsum_mul_left, tsum_mul_left]
    _ = _ := by
      apply tsum_congr
      intro x
      have ht : renormalizedExteriorTest α (renormalizedTranslateTest anchor (F z)) =
          renormalizedTranslateTest anchor (renormalizedExteriorTest α (F z)) :=
        funext (renormalizedExteriorTest_translate α anchor (F z))
      rw [ht, renormalizedTestRemainder_translate]
      simp only [renormalizedPhysicalInitialPinnedJetSeries,
        V.kernel_translate, renormalizedTreeAnchorPhase]
      have hd (b : ℤ × ℤ) : rgIntegerDisplacement (b + anchor) =
          rgIntegerDisplacement b + rgIntegerDisplacement anchor := by
        simp [rgIntegerDisplacement]
      simp_rw [hd]
      ring

/-- Initial R₀ leaf transfer in the pinned norm. Its hypothesis concerns
only the relative polynomial moments of normalized test jets. Uniformity
in the anchor is built into the conclusion, rather than an absolute
anchor-summability premise. -/
@[expose] noncomputable def renormalizedPhysicalInitial_treeEnvelope_of_momentTestJets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : RenormalizedQuasiparticleInteraction) (H : RenormalizedPrescribedHistory)
    (k : ℕ) (heven : Even (k + 2)) (α : Fin (k + 2) → Fin 4)
    (root : Bool) (F : E → RenormalizedTest (k + 2))
    (order : ℕ → ℕ) (W : ℕ → E → ℝ) (K : ℕ → ℝ)
    (hW : ∀ d, Continuous (W d)) (hW0 : ∀ d z, 0 ≤ W d z)
    (hG : ∀ a (x : RGAnchoredPositionTuple (k + 1)), ContDiff ℝ ∞ (fun z => renormalizedTestRemainder (k + 2) α
      (renormalizedExteriorTest α (F z))
        (fun i => rgIntegerDisplacement (x.1 i + a))))
    (hjet : ∀ d a x z, ‖iteratedFDeriv ℝ d (fun z =>
      renormalizedTestRemainder (k + 2) α (renormalizedExteriorTest α (F z))
        (fun i => rgIntegerDisplacement (x.1 i + a))) z‖ ≤
      (1 + rgAnchoredTupleLength x) ^ order d * W d z)
    (hm : ∀ d, (Nat.factorial (k + 2) : ℝ)⁻¹ *
      (∑' x : RGAnchoredPositionTuple (k + 1),
        ‖V.lattice.coefficient (k + 2) α x.1‖ *
          (1 + rgAnchoredTupleLength x) ^ order d) ≤
        K d * renormalizedTreeEngineeringMass (k + 2) (infraredScale (H.shellData 0) 0)) :
    TreeEnvelope (infraredScale (H.shellData 0) 0) (k + 2) K
      (fun a z => renormalizedPhysicalTreeFunctionalAtAnchor V H (.initial k heven α) a root (F z))
      (renormalizedPhysicalInitialPinnedJetSeries V k α
        (fun a x z => renormalizedTestRemainder (k + 2) α
          (renormalizedExteriorTest α (F z))
          (fun i => rgIntegerDisplacement (x.1 i + a)))) W := by
  refine ⟨(renormalizedPhysicalInitialPinnedJetEnvelope_of_momentTestJets V k α
    _ order W hW hW0 hG hjet).mono hm, ?_⟩
  exact renormalizedPhysicalInitialAtAnchor_eq_relativeSeries V H k heven α root F

/-- The local quartic has zero total Fermi momentum. -/
theorem renormalizedTreeAnchorPhase_quartic
    (W : RenormalizedQuasiparticleInteraction) (a : ℤ × ℤ) :
    renormalizedTreeAnchorPhase W rgLocalQuarticLabels a = 1 := by
  have hs : (∑ i : Fin 4, infraredSignedMomentum (rgLocalQuarticLabels i)
      (W.fermiPoint (infraredLabelFlavor (rgLocalQuarticLabels i)))) = 0 := by
    simp [Fin.sum_univ_succ, rgLocalQuarticLabels, infraredSignedMomentum,
      infraredLabelFlavor]
  simp [renormalizedTreeAnchorPhase, hs, sourceMomentumDot]

/-- Actual local quartic action at one arbitrary anchor. -/
theorem renormalizedPhysicalQuartic_atAnchor
    (W : RenormalizedQuasiparticleInteraction) (H : RenormalizedPrescribedHistory)
    (h : ℕ) (a : ℤ × ℤ) (root : Bool) (F : RenormalizedTest 4) :
    renormalizedPhysicalTreeFunctionalAtAnchor W H (.quartic h) a root F =
      (H.localCoefficients h).quarticValue * F (fun _ => rgIntegerDisplacement a) := by
  unfold renormalizedPhysicalTreeFunctionalAtAnchor
  rw [renormalizedTreeAnchorPhase_quartic]
  simp only [one_mul, renormalizedPhysicalTreeFunctional, renormalizedAnchorSum, ite_true]
  congr 1
  change F (fun _ => rgIntegerDisplacement (0, 0) + rgIntegerDisplacement a) = _
  have hz : rgIntegerDisplacement (0, 0) = (0 : ℝ × ℝ) := by
    ext <;> norm_num [rgIntegerDisplacement]
  rw [hz]
  simp only [zero_add]

/-- The actual quartic leaf has a uniform PINNED singleton certificate.
The normalized diagonal test jets may be translated arbitrarily; there
is no summability premise on those translations. This is the pinned
replacement of the impossible absolute-anchor leaf certificate. -/
@[expose] noncomputable def renormalizedPhysicalQuartic_pinnedJetEnvelope_of_testJets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : RenormalizedQuasiparticleInteraction) (H : RenormalizedPrescribedHistory)
    (h : ℕ) (root : Bool) (F : E → RenormalizedTest 4)
    (W : ℕ → E → ℝ) (mass : ℕ → ℝ)
    (hW : ∀ d, Continuous (W d)) (hW0 : ∀ d z, 0 ≤ W d z)
    (hm : ∀ d, 0 ≤ mass d)
    (hF : ∀ a, ContDiff ℝ ∞ (fun z => F z (fun _ => rgIntegerDisplacement a)))
    (hj : ∀ d a z, ‖iteratedFDeriv ℝ d
      (fun z => F z (fun _ => rgIntegerDisplacement a)) z‖ ≤ mass d * W d z) :
    RenormalizedPinnedJetEnvelope
      (fun a (_ : Unit) z =>
        renormalizedPhysicalTreeFunctionalAtAnchor V H (.quartic h) a root (F z)) W
      (fun d => ‖(H.localCoefficients h).quarticValue‖ * mass d) := by
  let e := (RenormalizedPinnedJetEnvelope.singleton
    (fun a z => F z (fun _ => rgIntegerDisplacement a)) W mass hW hW0 hm hF hj).const_mul
      (H.localCoefficients h).quarticValue
  have he : (fun a (_ : Unit) z =>
      renormalizedPhysicalTreeFunctionalAtAnchor V H (.quartic h) a root (F z)) =
      (fun a (_ : Unit) z => (H.localCoefficients h).quarticValue *
        F z (fun _ => rgIntegerDisplacement a)) := by
    funext a p z
    exact renormalizedPhysicalQuartic_atAnchor V H h a root (F z)
  rw [he]
  exact e

end TiltedIsing.Impl.RG
