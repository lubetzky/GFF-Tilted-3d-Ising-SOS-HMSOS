-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledQuadraticPretrim
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import Mathlib.Tactic

/-! # Quadratic Taylor branches of a signed native coefficient -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Reanchoring a signed quadratic coefficient preserves its spatial
weight pointwise and can only decrease its mass. -/
theorem ordinaryJetMass_reanchor_le
    (T κ ρ s r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)]
    (dirs : Fin 2 → List (Fin 2)) (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    ordinaryJetMass T κ ρ s r dirs (referenceUV_wrappedCoefficientReanchor T (.inl 0) μ) ≤
      ordinaryJetMass T κ ρ s r dirs μ := by
  let b : Fin 2 ⊕ Fin 0 := .inl 0
  let W (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := referenceUV_torusSteinerWeight (r*T) κ (r • x)
  have hw : Measurable W := (referenceUV_torusSteinerWeight_measurable _ _).comp
    (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul r)
  unfold ordinaryJetMass
  refine mul_le_mul' le_rfl ?_
  change (∫⁻ x, W x ∂(referenceUV_wrappedCoefficientReanchor T b μ).variation) ≤
    ∫⁻ x, W x ∂μ.variation
  refine (lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le T b μ)
    le_rfl).trans_eq ?_
  rw [lintegral_map hw (referenceUV_wrapReanchor_measurable T b)]
  exact lintegral_congr (referencePlanar_scaledTorusSteinerWeight_wrap T r κ b)

/-- The signed branch used in the finite quadratic trim has the same
depth-independent pretrim estimate before and after reanchoring. -/
theorem nativeQuadraticWrappedBranch_mass_le
    (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (k p : ℕ) (m : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ℝ) (hm : Measurable m)
    (dirs out : Fin 2 → List (Fin 2)) (horder : ordinaryJetOrder out = ordinaryJetOrder dirs + p) :
    let u (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := referenceUV_wrapReanchor T (.inl 0) x (.inl 1)
    let η := referenceUV_wrappedCoefficientReanchor T (.inl 0) μ
    let ν := referencePlanar_p115_taylorJetMeasure k η u m
    (∀ x, ‖m x‖ ≤ ‖u x‖^p) →
    ordinaryJetMass T κ ρ (r/2) (r/2) out (ν.map nativeQuadraticJetPin) ≤
      ENNReal.ofReal ((1/2 : ℝ)^p * (((2*p).factorial : ℝ) / (κ/2)^(2*p))) *
        ordinaryJetMass T κ ρ (r/2) r dirs μ := by
  intro u η ν hmom
  let b : Fin 2 ⊕ Fin 0 := .inl 0
  have : IsFiniteMeasure η.variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T b μ)
  have hu : (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => referenceUV_squareCellLift T
      (referenceUV_toSquareTorus T (x (.inl 1)) - referenceUV_toSquareTorus T (x b))) = u := by
    funext x
    apply congrArg (referenceUV_squareCellLift T)
    exact Prod.ext (AddCircle.coe_sub T (x (.inl 1)).1 (x b).1).symm
      (AddCircle.coe_sub T (x (.inl 1)).2 (x b).2).symm
  have h := nativeQuadraticJetPin_mass_le T κ ρ r hr hκ η k p m hm dirs out horder
  dsimp only at h
  rw [show (Sum.inl 0 : Fin 2 ⊕ Fin 0) = b from rfl, hu] at h
  exact (h hmom).trans (mul_le_mul' le_rfl (ordinaryJetMass_reanchor_le T κ ρ (r/2) r dirs μ))

/-- After subtraction of the finite contact, each first-order branch
carries one extra derivative on the moving field. -/
theorem nativeOrdinaryPinnedPair_firstOrderPretrim
    (c L T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (a : ℂ) (β : Fin 2 → Bool × Bool) (d e : List (Fin 2))
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let η := referenceUV_wrappedCoefficientReanchor T (.inl 0) μ
    let u (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := referenceUV_wrapReanchor T (.inl 0) x (.inl 1)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let coord (v : ℝ × ℝ) : Fin 2 → ℝ := ![v.1,v.2]
    let J (i : Fin 2) := (referencePlanar_p115_taylorJetMeasure 0 η u
      (fun x => coord (u x) i)).map nativeQuadraticJetPin
    (∑ i, ordinaryJetMass T κ ρ (r/2) (r/2) ![d,i::e] (J i)) ≤
      ENNReal.ofReal (2 / (κ/2)^2) * ordinaryJetMass T κ ρ (r/2) r ![d,e] μ ∧
    ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
      (∀ (y : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ),
        nativeOrdinaryLabelledRetainedRead c L T a read β ![d.map E,e.map E]
          (fun i => y i+z) =
        nativeOrdinaryLabelledRetainedRead c L T a read β ![d.map E,e.map E] y) →
      let B := ContinuousLinearMap.mul ℝ ℂ
      let F := nativeOrdinaryLabelledRetainedRead c L T a read β ![d.map E,e.map E]
      (∫ᵛ x, F (x ∘ Sum.inl) ∂[B; μ]) - (∫ᵛ _, F ![0,0] ∂[B; η]) =
        ∑ i, ∫ᵛ x, nativeOrdinaryLabelledRetainedRead c L T a read β
          ![d.map E,E i :: e.map E] (x ∘ Sum.inl) ∂[B; J i] := by
  intro η u E coord J
  refine ⟨?_, ?_⟩
  · have hu := (measurable_pi_apply (.inl 1 : Fin 2 ⊕ Fin 0)).comp
      (referenceUV_wrapReanchor_measurable T (.inl 0))
    have hBranch (i : Fin 2) :
        ordinaryJetMass T κ ρ (r/2) (r/2) ![d,i::e] (J i) ≤
          ENNReal.ofReal (1 / (κ/2)^2) * ordinaryJetMass T κ ρ (r/2) r ![d,e] μ := by
      have hm : Measurable (fun x => coord (u x) i) := by
        fin_cases i
        · exact hu.fst
        · exact hu.snd
      have H := nativeQuadraticWrappedBranch_mass_le T κ ρ r hr hκ μ 0 1 _ hm
        ![d,e] ![d,i::e] (by simp [ordinaryJetOrder, Fin.sum_univ_two, Nat.add_assoc])
      have hconst : (1/2 : ℝ)^1 * (((2*1 : ℕ).factorial : ℝ) / (κ/2)^(2*1 : ℕ)) =
          1 / (κ/2)^2 := by
        norm_num [Nat.factorial_succ]
        ring
      dsimp only at H
      rw [hconst] at H
      apply H
      intro x
      change ‖coord (u x) i‖ ≤ ‖u x‖^1
      rw [pow_one]
      fin_cases i
      · exact norm_fst_le (u x)
      · exact norm_snd_le (u x)
    refine (Finset.sum_le_sum fun i _ => hBranch i).trans_eq ?_
    rw [Fin.sum_univ_two, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring
  · intro read hshift B F
    have H := nativeOrdinaryPinnedLabelledPair_firstOrderTrim c L T a read β
      (d.map E) (e.map E) hshift μ
    have hPair (i : Fin 2) :=
      nativeQuadraticJetPin_pair (referencePlanar_p115_taylorJetMeasure 0 η u
        (fun x => coord (u x) i)) c L T a read β ![d.map E,E i :: e.map E]
    refine H.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    exact (hPair i).symm

/-- After subtraction of the finite constant and linear terms, each bare
quadratic branch carries two derivatives on the moving field. -/
theorem nativeOrdinaryPinnedPair_secondOrderPretrim
    (c L T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ) (a : ℂ) (β : Fin 2 → Bool × Bool)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let η := referenceUV_wrappedCoefficientReanchor T (.inl 0) μ
    let u (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := referenceUV_wrapReanchor T (.inl 0) x (.inl 1)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let coord (v : ℝ × ℝ) : Fin 2 → ℝ := ![v.1,v.2]
    let J (i j : Fin 2) := (referencePlanar_p115_taylorJetMeasure 1 η u
      (fun x => coord (u x) i * coord (u x) j)).map nativeQuadraticJetPin
    (∑ i, ∑ j, ordinaryJetMass T κ ρ (r/2) (r/2) ![[],[i,j]] (J i j)) ≤
      ENNReal.ofReal (24 / (κ/2)^4) * ordinaryJetMass T κ ρ (r/2) r ![[],[]] μ ∧
    ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
      (∀ (y : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ),
        nativeCenteredRetainedRead c L T a read 2 β (fun i => y i+z) =
        nativeCenteredRetainedRead c L T a read 2 β y) →
      let B := ContinuousLinearMap.mul ℝ ℂ
      let F (R : List (ℝ × ℝ)) := nativeOrdinaryLabelledRetainedRead c L T a read β ![[],R]
      (∫ᵛ x, nativeCenteredRetainedRead c L T a read 2 β (x ∘ Sum.inl) ∂[B; μ]) =
        (∫ᵛ x, (F [] ![0,0] + F [u x] ![0,0]) ∂[B; η]) +
          ∑ i, ∑ j, ∫ᵛ x, F [E i,E j] (x ∘ Sum.inl) ∂[B; J i j] := by
  intro η u E coord J
  refine ⟨?_, ?_⟩
  · have hu := (measurable_pi_apply (.inl 1 : Fin 2 ⊕ Fin 0)).comp
      (referenceUV_wrapReanchor_measurable T (.inl 0))
    have hCoord (i : Fin 2) : Measurable (fun x => coord (u x) i) := by
      fin_cases i
      · exact hu.fst
      · exact hu.snd
    have hnorm (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) (i : Fin 2) : ‖coord (u x) i‖ ≤ ‖u x‖ := by
      fin_cases i
      · exact norm_fst_le _
      · exact norm_snd_le _
    have hBranch (i j : Fin 2) :
        ordinaryJetMass T κ ρ (r/2) (r/2) ![[],[i,j]] (J i j) ≤
          ENNReal.ofReal (6 / (κ/2)^4) * ordinaryJetMass T κ ρ (r/2) r ![[],[]] μ := by
      have H := nativeQuadraticWrappedBranch_mass_le T κ ρ r hr hκ μ 1 2 _
        ((hCoord i).mul (hCoord j)) ![[],[]] ![[],[i,j]]
        (by simp [ordinaryJetOrder, Fin.sum_univ_two])
      have hmom (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) : ‖coord (u x) i * coord (u x) j‖ ≤ ‖u x‖^2 := by
        rw [norm_mul, pow_two]
        exact mul_le_mul (hnorm x i) (hnorm x j) (norm_nonneg _) (norm_nonneg _)
      have hconst : (1/2 : ℝ)^2 * (((2*2 : ℕ).factorial : ℝ) / (κ/2)^(2*2 : ℕ)) =
          6 / (κ/2)^4 := by
        norm_num [Nat.factorial_succ]
        ring
      dsimp only at H
      rw [hconst] at H
      exact H hmom
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hBranch i j).trans_eq ?_
    simp only [Fin.sum_univ_two]
    rw [← add_mul, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring
  · intro read hshift B F
    have hPair (i j : Fin 2) :=
      nativeQuadraticJetPin_pair (referencePlanar_p115_taylorJetMeasure 1 η u
        (fun x => coord (u x) i * coord (u x) j)) c L T a read β ![[],[E i,E j]]
    refine (nativeOrdinaryPinnedPair_finiteTrim c L T a read β hshift μ).trans ?_
    apply congrArg₂ (· + ·) rfl
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact (hPair i j).symm

end TiltedIsing.Impl.Reference.Packet7R1
