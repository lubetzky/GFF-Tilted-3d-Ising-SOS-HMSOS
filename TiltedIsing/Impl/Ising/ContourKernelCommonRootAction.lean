-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceSamplingStationarity
public import TiltedIsing.Impl.Ising.ContourKernelCommonRootGeometry

import Mathlib.Tactic

/-! # The common-root action on interface history and spins

The source action is horizontal physical translation followed by one common vertical rerooting
of the interface history and spin configuration (Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). The reroot amount depends on the interface state. -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface
open MeasureTheory ProbabilityTheory Filter

/-- The rooted-law translation group is the transverse horizontal lattice `ℤ × ℤ`. -/
abbrev ContourKernelCommonRootGroup := Multiplicative (ℤ × ℤ)

/-- A common-root state carries the complete rooted interface history and its bulk spins. -/
abbrev ContourKernelCommonRootJointConfiguration (n Θ₁ Θ₂ : ℕ+) :=
  PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ × (Cube → Bool)

/-- The horizontal physical displacement represented by an element of the rooted-law group. -/
def contourKernelCommonRootVector (g : ContourKernelCommonRootGroup) : Cube :=
  (g.toAdd.1, g.toAdd.2, 0)

private theorem physicalInterfaceCubeTranslateAction_vertical_commute
    {n Θ₁ Θ₂ : ℕ+} (v : Cube) (k : ℤ)
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    physicalInterfaceCubeTranslateAction v (physicalInterfaceVerticalAction k I) =
      physicalInterfaceVerticalAction k (physicalInterfaceCubeTranslateAction v I) := by
  apply Subtype.ext
  change physicalInterfaceCubeTranslate v (interfaceVerticalTranslate I.1 k) =
    interfaceVerticalTranslate (physicalInterfaceCubeTranslate v I.1) k
  funext c
  change I.1 (((c - v) + (0, 0, -k))) = I.1 ((c + (0, 0, -k)) - v)
  have hcoord : (c - v) + (0, 0, -k) = (c + (0, 0, -k)) - v := by
    ext <;> simp [Prod.sub_def, Prod.add_def] <;> ring
  rw [hcoord]

/-- Rerooting after a horizontal translate is a genuine action on rooted interfaces. -/
private theorem physicalInterfaceRootOf_horizontal_add
    {n Θ₁ Θ₂ : ℕ+} (g h : ℤ × ℤ)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    physicalInterfaceRootOf
        (physicalInterfaceCubeTranslateAction (g.1, g.2, 0)
          (physicalInterfaceRootOf
            (physicalInterfaceCubeTranslateAction (h.1, h.2, 0) I.1)).1) =
      physicalInterfaceRootOf
        (physicalInterfaceCubeTranslateAction (g.1 + h.1, g.2 + h.2, 0) I.1) := by
  let v : Cube := (g.1, g.2, 0)
  let w : Cube := (h.1, h.2, 0)
  let q := -physicalInterfaceRootHeight (physicalInterfaceCubeTranslateAction w I.1)
  have hroot : (physicalInterfaceRootOf (physicalInterfaceCubeTranslateAction w I.1)).1 =
      physicalInterfaceVerticalAction q (physicalInterfaceCubeTranslateAction w I.1) := rfl
  change physicalInterfaceRootOf
      (physicalInterfaceCubeTranslateAction v
        (physicalInterfaceRootOf (physicalInterfaceCubeTranslateAction w I.1)).1) =
    physicalInterfaceRootOf
      (physicalInterfaceCubeTranslateAction (v + w) I.1)
  rw [hroot, physicalInterfaceCubeTranslateAction_vertical_commute,
    physicalInterfaceRootOf_action, physicalInterfaceCubeTranslateAction_add]

/-- The common-root translation of the interface-history coordinate. -/
def contourKernelCommonRootHistoryTranslate {n Θ₁ Θ₂ : ℕ+}
    (g : ContourKernelCommonRootGroup)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ :=
  let e : PhysicalInterfaceRoot n Θ₁ Θ₂ ≃
      PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ :=
    physicalInterface_commonRootHistoryEquiv
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
  e (physicalInterfaceRootOf
    (physicalInterfaceCubeTranslateAction (contourKernelCommonRootVector g)
      (e.symm P).1))

private theorem contourKernelCommonRootHistoryTranslate_mul
    {n Θ₁ Θ₂ : ℕ+} (g h : ContourKernelCommonRootGroup)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    contourKernelCommonRootHistoryTranslate (g * h) P =
      contourKernelCommonRootHistoryTranslate g
        (contourKernelCommonRootHistoryTranslate h P) := by
  let e : PhysicalInterfaceRoot n Θ₁ Θ₂ ≃
      PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ :=
    physicalInterface_commonRootHistoryEquiv
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
  let I := e.symm P
  calc
    contourKernelCommonRootHistoryTranslate (g * h) P =
        e (physicalInterfaceRootOf
          (physicalInterfaceCubeTranslateAction (contourKernelCommonRootVector (g * h))
            I.1)) := rfl
    _ = e (physicalInterfaceRootOf
          (physicalInterfaceCubeTranslateAction (contourKernelCommonRootVector g)
            (physicalInterfaceRootOf
              (physicalInterfaceCubeTranslateAction (contourKernelCommonRootVector h)
                I.1)).1)) := by
          exact congrArg e
            (physicalInterfaceRootOf_horizontal_add g.toAdd h.toAdd I).symm
    _ = contourKernelCommonRootHistoryTranslate g
          (contourKernelCommonRootHistoryTranslate h P) := by
          simp [contourKernelCommonRootHistoryTranslate, e, I]

/-- The vertical correction selected by the translated reference interface. -/
def contourKernelCommonRootCorrection {n Θ₁ Θ₂ : ℕ+}
    (g : ContourKernelCommonRootGroup)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) : ℤ :=
  -physicalInterfaceRootHeight
    (physicalInterfaceCubeTranslateAction (contourKernelCommonRootVector g)
      ((physicalInterface_commonRootHistoryEquiv.symm P).1))

private theorem contourKernelCommonRootCorrection_add
    {n Θ₁ Θ₂ : ℕ+} (g h : ContourKernelCommonRootGroup)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) :
    contourKernelCommonRootCorrection h P +
        contourKernelCommonRootCorrection g (contourKernelCommonRootHistoryTranslate h P) =
      contourKernelCommonRootCorrection (g * h) P := by
  let e : PhysicalInterfaceRoot n Θ₁ Θ₂ ≃
      PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ :=
    physicalInterface_commonRootHistoryEquiv
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
  let I := e.symm P
  let v := contourKernelCommonRootVector g
  let w := contourKernelCommonRootVector h
  let q := contourKernelCommonRootCorrection h P
  have htranslated : e.symm (contourKernelCommonRootHistoryTranslate h P) =
      physicalInterfaceRootOf (physicalInterfaceCubeTranslateAction w I.1) := by
    simp [contourKernelCommonRootHistoryTranslate, e, I, w]
  have hroot :
      (physicalInterfaceRootOf (physicalInterfaceCubeTranslateAction w I.1)).1 =
        physicalInterfaceVerticalAction q (physicalInterfaceCubeTranslateAction w I.1) := rfl
  have hheight :
      physicalInterfaceRootHeight
          (physicalInterfaceCubeTranslateAction v
            (physicalInterfaceRootOf (physicalInterfaceCubeTranslateAction w I.1)).1) =
        physicalInterfaceRootHeight
            (physicalInterfaceCubeTranslateAction (v + w) I.1) + q := by
    rw [hroot, physicalInterfaceCubeTranslateAction_vertical_commute,
      physicalInterfaceCubeTranslateAction_add, physicalInterfaceRootHeight_action]
  rw [show contourKernelCommonRootCorrection h P = q by rfl,
    show contourKernelCommonRootCorrection g
        (contourKernelCommonRootHistoryTranslate h P) =
      -physicalInterfaceRootHeight
        (physicalInterfaceCubeTranslateAction v
          (physicalInterfaceRootOf (physicalInterfaceCubeTranslateAction w I.1)).1) by
      simp [contourKernelCommonRootCorrection, htranslated, e, I, v],
    show contourKernelCommonRootCorrection (g * h) P =
      -physicalInterfaceRootHeight (physicalInterfaceCubeTranslateAction (v + w) I.1) by
      simp [contourKernelCommonRootCorrection, contourKernelCommonRootVector,
        e, I, v, w]]
  rw [hheight]
  ring

/-- Translate the interface history and spins together, using the same state-dependent
vertical correction on both coordinates. -/
@[expose] def contourKernelCommonRootJointTranslate {n Θ₁ Θ₂ : ℕ+}
    (g : ContourKernelCommonRootGroup)
    (Pσ : ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂) :
    ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂ :=
  (contourKernelCommonRootHistoryTranslate g Pσ.1,
    physicalInterfaceCubeTranslate
      (contourKernelCommonRootVector g +
        (0, 0, contourKernelCommonRootCorrection g Pσ.1)) Pσ.2)

instance contourKernelCommonRootJointAction {n Θ₁ Θ₂ : ℕ+} :
    MulAction ContourKernelCommonRootGroup
      (ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂) where
  smul := contourKernelCommonRootJointTranslate
  one_smul := by
    intro Pσ
    rcases Pσ with ⟨P, σ⟩
    let I := (physicalInterface_commonRootHistoryEquiv
      (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)).symm P
    have hI : physicalInterfaceRootHeight I.1 = 0 := I.2
    have hcorr : contourKernelCommonRootCorrection 1 P = 0 := by
      simp [contourKernelCommonRootCorrection, contourKernelCommonRootVector,
        physicalInterfaceCubeTranslateAction_zero, I, hI]
    apply Prod.ext
    · let e : PhysicalInterfaceRoot n Θ₁ Θ₂ ≃
          PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ :=
        physicalInterface_commonRootHistoryEquiv
          (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
      change e (physicalInterfaceRootOf
        (physicalInterfaceCubeTranslateAction (0, 0, 0) (e.symm P).1)) = P
      rw [physicalInterfaceCubeTranslateAction_zero, physicalInterfaceRootOf_root]
      exact Equiv.apply_symm_apply e P
    · change physicalInterfaceCubeTranslate
        ((0, 0, 0) + (0, 0, contourKernelCommonRootCorrection 1 P)) σ = σ
      rw [hcorr]
      change physicalInterfaceCubeTranslate (0, 0, 0) σ = σ
      funext c
      simp [physicalInterfaceCubeTranslate, Prod.sub_def]
  mul_smul := by
    intro g h Pσ
    rcases Pσ with ⟨P, σ⟩
    change contourKernelCommonRootJointTranslate (g * h) (P, σ) =
      contourKernelCommonRootJointTranslate g
        (contourKernelCommonRootJointTranslate h (P, σ))
    apply Prod.ext
    · change contourKernelCommonRootHistoryTranslate (g * h) P =
        contourKernelCommonRootHistoryTranslate g
          (contourKernelCommonRootHistoryTranslate h P)
      exact contourKernelCommonRootHistoryTranslate_mul g h P
    · simp only [contourKernelCommonRootJointTranslate]
      change physicalInterfaceCubeTranslate
        (contourKernelCommonRootVector (g * h) +
          (0, 0, contourKernelCommonRootCorrection (g * h) P)) σ =
        physicalInterfaceCubeTranslate
          (contourKernelCommonRootVector g +
            (0, 0, contourKernelCommonRootCorrection g
              (contourKernelCommonRootHistoryTranslate h P)))
          (physicalInterfaceCubeTranslate
            (contourKernelCommonRootVector h +
              (0, 0, contourKernelCommonRootCorrection h P)) σ)
      have hcorrection := contourKernelCommonRootCorrection_add g h P
      have hcorrection' :
          contourKernelCommonRootCorrection g
              (contourKernelCommonRootHistoryTranslate h P) +
            contourKernelCommonRootCorrection h P =
          contourKernelCommonRootCorrection (g * h) P := by
        calc
          _ = contourKernelCommonRootCorrection h P +
                contourKernelCommonRootCorrection g
                  (contourKernelCommonRootHistoryTranslate h P) := add_comm _ _
          _ = _ := hcorrection
      have hvector :
          contourKernelCommonRootVector (g * h) +
              (0, 0, contourKernelCommonRootCorrection (g * h) P) =
            (contourKernelCommonRootVector g +
              (0, 0, contourKernelCommonRootCorrection g
                (contourKernelCommonRootHistoryTranslate h P))) +
              (contourKernelCommonRootVector h +
                (0, 0, contourKernelCommonRootCorrection h P)) := by
        ext <;> simp [contourKernelCommonRootVector, hcorrection'] <;> abel
      calc
        _ = physicalInterfaceCubeTranslate
            ((contourKernelCommonRootVector g +
              (0, 0, contourKernelCommonRootCorrection g
                (contourKernelCommonRootHistoryTranslate h P))) +
              (contourKernelCommonRootVector h +
                (0, 0, contourKernelCommonRootCorrection h P))) σ := by rw [hvector]
        _ = _ := (physicalInterfaceCubeTranslate_add
          (contourKernelCommonRootVector g +
            (0, 0, contourKernelCommonRootCorrection g
              (contourKernelCommonRootHistoryTranslate h P)))
          (contourKernelCommonRootVector h +
            (0, 0, contourKernelCommonRootCorrection h P)) σ).symm

/-- The inverse common-root translation induces a reference-dependent reindexing of bulk
spins. Its vertical component is the common correction selected by the history. -/
def contourKernelCommonRootReindex {n Θ₁ Θ₂ : ℕ+}
    (g : ContourKernelCommonRootGroup)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) : Cube → Cube :=
  fun x => x - (contourKernelCommonRootVector g +
    (0, 0, contourKernelCommonRootCorrection g P))

theorem contourKernelCommonRootJointTranslate_snd_eq_reindex
    {n Θ₁ Θ₂ : ℕ+} (g : ContourKernelCommonRootGroup)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) (σ : Cube → Bool) :
    (contourKernelCommonRootJointTranslate g (P, σ)).2 =
      σ ∘ contourKernelCommonRootReindex g P := by
  rfl

theorem contourKernelCommonRootReindex_inv_apply
    {n Θ₁ Θ₂ : ℕ+} (g : ContourKernelCommonRootGroup)
    (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂) (x : Cube) :
    contourKernelCommonRootReindex g⁻¹ P x =
      x + (g.toAdd.1, g.toAdd.2,
        -contourKernelCommonRootCorrection g⁻¹ P) := by
  rcases x with ⟨x₁, x₂, x₃⟩
  simp [contourKernelCommonRootReindex, contourKernelCommonRootVector,
    Prod.sub_def, Prod.add_def]
  ring

/-- A conditional-law carrier on the source joint space (common-root history, bulk spins).
The base is the rooted interface history, and each conditional law is a spin measure. -/
structure ContourKernelCommonRootConditionalData {n Θ₁ Θ₂ : ℕ+}
    [MeasurableSpace (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂)] where
  referenceLaw : ℕ → Measure (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂)
  referenceProbability : ∀ m, IsProbabilityMeasure (referenceLaw m)
  conditionalLaw : ℕ → PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ → Measure (Cube → Bool)
  conditionalProbability : ∀ m P, IsProbabilityMeasure (conditionalLaw m P)

/-- The conditional covariance field for the state-dependent common-root action. -/
def ContourKernelCommonRootConditionalCovarianceDecay {n Θ₁ Θ₂ : ℕ+}
    [MeasurableSpace (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂)]
    (D : ContourKernelCommonRootConditionalData (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)) : Prop :=
  ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (ε : ℝ), 0 < ε →
    ∀ᶠ g : ContourKernelCommonRootGroup in Filter.cofinite,
      ∀ᶠ m in Filter.atTop,
        letI := D.referenceProbability m
        ∀ᵐ P ∂D.referenceLaw m,
          letI := D.conditionalProbability m P
          |TiltedIsing.Impl.jointLimitCovariance (D.conditionalLaw m P) f.eval
            (fun σ => h.eval
              ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2))| ≤ ε

/-- The fixed-reference covariance estimate in (a), uniform over the height cutoff and
reference, implies the common-root conditional-covariance field in (b). The horizontal escape
bound is uniform in the common vertical correction, so the finite-reference estimate applies
for every history once the horizontal translation leaves a finite set. -/
theorem contourKernelCommonRootConditionalCovarianceDecay_of_fixedReferenceBound
    {n Θ₁ Θ₂ : ℕ+}
    [MeasurableSpace (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂)]
    (D : ContourKernelCommonRootConditionalData (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂))
    (hfixed : ∀ (f h : TiltedIsing.Impl.JointLimitCylinder Cube Bool) (ε : ℝ), 0 < ε →
      ∃ R : ℕ, ∀ (m : ℕ) (P : PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂)
        (u : Cube → Cube),
        letI := D.conditionalProbability m P
        (∀ a ∈ f.window, ∀ b ∈ (h.reindex u).window,
          R < contourKernelCubeDistance a b) →
        |TiltedIsing.Impl.jointLimitCovariance (D.conditionalLaw m P) f.eval
          (h.reindex u).eval| ≤ ε) :
    ContourKernelCommonRootConditionalCovarianceDecay D := by
  classical
  unfold ContourKernelCommonRootConditionalCovarianceDecay
  intro f h ε hε
  obtain ⟨R, hR⟩ := hfixed f h ε hε
  obtain ⟨N, hseparate⟩ :=
    contourKernelCommonRootTranslation_eventually_separated f.window h.window R
  have hlarge : ∀ᶠ g : ContourKernelCommonRootGroup in Filter.cofinite,
      N ≤ max g.toAdd.1.natAbs g.toAdd.2.natAbs := by
    let ball : Set ContourKernelCommonRootGroup :=
      {g | max g.toAdd.1.natAbs g.toAdd.2.natAbs < N}
    have hball : ball.Finite := by
      let I : Set ℤ := Set.Icc (-(N : ℤ)) (N : ℤ)
      have hI : I.Finite := Set.finite_Icc _ _
      letI : Finite {x : ℤ // x ∈ I} := hI.to_subtype
      let enc : {g : ContourKernelCommonRootGroup // g ∈ ball} →
          {x : ℤ // x ∈ I} × {x : ℤ // x ∈ I} := fun g => by
        have h₁ : |g.1.toAdd.1| < (N : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) g.2)
        have h₂ : |g.1.toAdd.2| < (N : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) g.2)
        refine (⟨g.1.toAdd.1, ?_⟩, ⟨g.1.toAdd.2, ?_⟩)
        · exact ⟨le_of_lt (abs_lt.mp h₁).1, le_of_lt (abs_lt.mp h₁).2⟩
        · exact ⟨le_of_lt (abs_lt.mp h₂).1, le_of_lt (abs_lt.mp h₂).2⟩
      have henc : Function.Injective enc := by
        intro x y h
        apply Subtype.ext
        apply Multiplicative.ofAdd.injective
        exact Prod.ext (congrArg (fun z => z.1.val) h)
          (congrArg (fun z => z.2.val) h)
      exact Set.finite_coe_iff.mpr (Finite.of_injective enc henc)
    filter_upwards [hball.compl_mem_cofinite] with g hg
    have hnot : ¬ max g.toAdd.1.natAbs g.toAdd.2.natAbs < N := by
      simpa [ball] using hg
    exact le_of_not_gt hnot
  filter_upwards [hlarge] with g hg
  refine Filter.Eventually.of_forall ?_
  intro m
  letI : IsProbabilityMeasure (D.referenceLaw m) := D.referenceProbability m
  apply ae_of_all
  intro P
  letI : DecidableEq Cube := Classical.decEq Cube
  let u := contourKernelCommonRootReindex g⁻¹ P
  have hsep : ∀ a ∈ f.window, ∀ b ∈ (h.reindex u).window,
      R < contourKernelCubeDistance a b := by
    intro a ha b hb
    rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, hbEq⟩
    subst b
    have hdist := hseparate g.toAdd hg
      (-contourKernelCommonRootCorrection g⁻¹ P) a ha b₀ hb₀
    simpa [u, contourKernelCommonRootReindex_inv_apply] using hdist
  letI : IsProbabilityMeasure (D.conditionalLaw m P) := D.conditionalProbability m P
  have hcov := hR m P u hsep
  have hfun :
      (fun σ => h.eval
        ((contourKernelCommonRootJointTranslate g⁻¹ (P, σ)).2)) =
        (h.reindex u).eval := by
    funext σ
    simp [u, contourKernelCommonRootJointTranslate_snd_eq_reindex,
      TiltedIsing.Impl.JointLimitCylinder.reindex_eval]
  rw [hfun]
  exact hcov

/- Statement — `contourKernelCommonRootConditionalCovarianceDecay_of_fixedReferenceBound`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem contourKernelCommonRootConditionalCovarianceDecay_of_fixedReferenceBound
 {n Θ₁ Θ₂ : ℕ+}
 [MeasurableSpace (PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂)]
 (D: ContourKernelCommonRootConditionalData (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂))
 (hfixed: ∀ (f h: TiltedIsing.Impl.JointLimitCylinder Cube Bool) (ε : ℝ), 0 < ε →
 ∃ R: ℕ, ∀ (m: ℕ) (P: PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂)
 (u: Cube → Cube),
 letI := D.conditionalProbability m P
 (∀ a ∈ f.window, ∀ b ∈ (h.reindex u).window,
 R < contourKernelCubeDistance a b) →
 |TiltedIsing.Impl.jointLimitCovariance (D.conditionalLaw m P) f.eval
 (h.reindex u).eval| ≤ ε):
 ContourKernelCommonRootConditionalCovarianceDecay D
```

- `D` supplies the finite-height rooted-reference laws and their conditional spin laws.
- `hfixed` is the uniform fixed-reference estimate, with no group-action premise.
- The conclusion is the conditional-covariance field under the common-root joint action.
- The finite window for the shifted observable is reindexed by the translated history's shared
 vertical correction; `contourKernelCommonRootTranslation_eventually_separated` gives escape
 uniformly in that correction.
- The translation group is the transverse horizontal `ℤ²` rooted-law mixing group, as recorded
 in the joint-action statement above. -/

/-! **Statement — the common-root joint action**
(Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim declarations:

```lean
abbrev ContourKernelCommonRootGroup := Multiplicative (ℤ × ℤ)

abbrev ContourKernelCommonRootJointConfiguration (n Θ₁ Θ₂ : ℕ+) :=
  PhysicalInterfaceCommonRootHistory n Θ₁ Θ₂ × (Cube → Bool)

def contourKernelCommonRootJointTranslate {n Θ₁ Θ₂ : ℕ+}
    (g : ContourKernelCommonRootGroup)
    (Pσ : ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂) :
    ContourKernelCommonRootJointConfiguration n Θ₁ Θ₂
```

- The translation group is the transverse horizontal `ℤ × ℤ` group; it acts by the natural
  physical horizontal displacement on the first two cube coordinates.
- The interface-history coordinate is translated and then rerooted as one common history.
- The spin coordinate receives the same interface-dependent vertical correction as the history.
- `contourKernelCommonRootJointAction` proves identity and composition, so the joint map is a
  genuine group action.
- The arbitrary vertical correction does not affect escape of the horizontal windows, as shown
  by `contourKernelCommonRootTranslation_eventually_separated`.
- The source's rooted-law mixing group is this horizontal action with common rerooting, not pure
  vertical translations (Theorem 6.2 [`thm:sos-gff-complete`]; Proposition 6.19 [`prop:physical-interface-law`]). -/

end TiltedIsing.Impl.Ising
end
