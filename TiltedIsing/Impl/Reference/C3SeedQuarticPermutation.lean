-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSampledSeed
public import TiltedIsing.Impl.Reference.C3QuarticRetainedProbe
public import TiltedIsing.Impl.RG.O4ReferenceLocalInputs
import all TiltedIsing.Impl.Reference.C3QuarticRetainedProbe
import TiltedIsing.Impl.RG.O4ReferenceEndpointJets
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import Mathlib.Tactic

/-! # Quartic label signs in the native and sampled C.3 seed -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

private theorem quarticLabelSign_comp_perm
    (c L : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L)
    (β : Fin 4 → Bool × Bool) (π : Equiv.Perm (Fin 4)) :
    packet7C3QuarticLabelSign c L n hn (β ∘ π) =
      (π.sign : ℂ) * packet7C3QuarticLabelSign c L n hn β := by
  unfold packet7C3QuarticLabelSign
  rw [← Function.comp_assoc, (ExteriorAlgebra.ιMulti ℂ 4 (M := TwoBlock.Gen (irDim c L))).map_perm]
  simp only [Units.smul_def]
  rw [map_zsmul, zsmul_eq_mul]

private theorem quarticLabels_seedOrientation (G : AdaptedInfraredCutoffData) :
    packet7C3SeedLabelEquiv G 4 referenceTorus_jetToLabel =
      if 0 < (referenceLatticeAdaptedMatrix G).det then quarticOrderedLabels
      else quarticOrderedLabels ∘ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) := by
  unfold packet7C3SeedLabelEquiv
  split_ifs <;> funext i <;> fin_cases i <;> rfl

/-- The physical ordered quartet has the same positive native sign in
either orientation. Changing the orientation exchanges both pairs. -/
theorem packet7C3QuarticLabelSign_seedOrientation
    (G : AdaptedInfraredCutoffData) (c L : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) :
    packet7C3QuarticLabelSign c L n hn
      (packet7C3SeedLabelEquiv G 4 referenceTorus_jetToLabel) = 1 := by
  rw [quarticLabels_seedOrientation]
  split_ifs
  · exact quarticLabelSign_ordered c L n hn
  · rw [quarticLabelSign_comp_perm, quarticLabelSign_ordered, mul_one]
    norm_num [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)]

/-- The sum over all native quartet labellings, weighted by the exterior
sign, is precisely the sampled signed permutation sum in physical label
order. This uses the actual four-field sign of the restarted action
in §5.7.1 [`sec:sharp-source-flow`]. -/
theorem packet7C3QuarticLabelSign_sum_eq_seedPermutations
    (G : AdaptedInfraredCutoffData) (c L : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L)
    (F : (Fin 4 → Bool × Bool) → ℂ) :
    let b := packet7C3SeedLabelEquiv G 4 referenceTorus_jetToLabel
    ∑ β, packet7C3QuarticLabelSign c L n hn β * F β =
      ∑ π : Equiv.Perm (Fin 4), (π.sign : ℂ) * F (b ∘ π) := by
  classical
  intro b
  have hb₀ : Function.Bijective quarticOrderedLabels := by decide
  have hb : Function.Bijective b := by
    dsimp only [b]
    rw [quarticLabels_seedOrientation]
    split_ifs
    · exact hb₀
    · exact hb₀.comp (Equiv.bijective (_ : Equiv.Perm (Fin 4)))
  let E := Equiv.ofBijective b hb
  let g (β : Fin 4 → Bool × Bool) := packet7C3QuarticLabelSign c L n hn β * F β
  have hzero (β : Fin 4 → Bool × Bool) (hβ : ¬ Function.Injective β) : g β = 0 := by
    unfold g packet7C3QuarticLabelSign
    rw [(ExteriorAlgebra.ιMulti ℂ 4).map_eq_zero_of_not_injective _ (fun hi =>
      hβ (Function.Injective.of_comp hi)), map_zero, zero_mul]
  let e : Equiv.Perm (Fin 4) ≃ {β : Fin 4 → Bool × Bool // Function.Injective β} := {
    toFun π := ⟨b ∘ π, hb.injective.comp π.injective⟩
    invFun β := (Equiv.ofBijective β.val
      ((Fintype.bijective_iff_injective_and_card β.val).mpr ⟨β.property, by decide⟩)).trans E.symm
    left_inv π := by
      apply Equiv.ext
      intro i
      exact E.symm_apply_apply (π i)
    right_inv β := by
      apply Subtype.ext
      funext i
      exact E.apply_symm_apply (β.val i) }
  change ∑ β, g β = _
  calc
    ∑ β, g β = ∑ β ∈ Finset.univ.filter Function.Injective, g β := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun β _ hβ => ?_
      exact hzero β (by simpa using hβ)
    _ = ∑ β : {β : Fin 4 → Bool × Bool // Function.Injective β}, g β.val :=
      Finset.sum_subtype _ (by simp) _
    _ = _ := by
      symm
      refine Fintype.sum_equiv e _ _ fun π => ?_
      change _ = g (b ∘ π)
      simp only [g, quarticLabelSign_comp_perm, b,
        packet7C3QuarticLabelSign_seedOrientation, mul_one]

/-- The quartic removed by the first trim is the signed native
mass of the same evaluated plane coefficient in outgoing units. Here
`V` already includes the physical degree factor. -/
theorem packet7C3Pretrim_quartic_eq_labelMass_of_finitePinned
    (G : AdaptedInfraredCutoffData) (c L t : ℝ) (n : ℤ × ℤ) (hn : n ∈ irModes c L)
    (V : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ζ : ℂ) :
    let N := packet7C3OrdinaryPhysicalCoefficients G V
    (∀ b, IsFiniteMeasure (referencePlanar_endpointMarks N 3 b).variation) →
    (∀ b, ∀ᵐ u ∂(referencePlanar_endpointMarks N 3 b).variation, u 0 = 0) →
    (((o4PretrimEndpoint G N).normalize ζ).localReadout t).quartic =
      ζ⁻¹ ^ 2 * ∑ β, packet7C3QuarticLabelSign c L n hn β * V 4 β Set.univ := by
  intro N hfin hpin
  have hnorm := congrArg Prod.snd (congrArg Prod.snd
    (JetKernel.localReadout_normalize (o4PretrimEndpoint G N) ζ t))
  change (((o4PretrimEndpoint G N).normalize ζ).localReadout t).quartic =
    ζ⁻¹ ^ 2 * ((o4PretrimEndpoint G N).localReadout t).quartic at hnorm
  rw [hnorm, o4PretrimEndpoint_quartic_of_finitePinned G N t hfin hpin,
    packet7C3QuarticLabelSign_sum_eq_seedPermutations G c L n hn]
  congr 1
  unfold o4ContinuumEndpointSymbol
  apply Finset.sum_congr rfl
  intro π _
  congr 1
  let μ := V 4 (packet7C3SeedLabelEquiv G 4 (referenceTorus_jetToLabel ∘ π))
  have hmass : (referencePlanar_endpointMarks N 3 (id ∘ π)) Set.univ = μ Set.univ := by
    simp only [referencePlanar_endpointMarks, referenceTorus_uvLimitMarkMeasure, Function.id_comp,
      show Even (3 + 1 : ℕ) by decide, ite_true, N, packet7C3OrdinaryPhysicalCoefficients]
    let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
      (packet7C3PositionScale_pos G)).symm
    let φ (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) := e ∘ x
    have hφ : Measurable φ :=
      Measurable.of_eval fun k => e.continuous.measurable.comp (measurable_pi_apply k)
    change ((μ.map φ).map (referenceTorus_dropSources 4)) Set.univ = _
    rw [VectorMeasure.map_apply _ (referenceTorus_dropSources_measurable _) MeasurableSet.univ,
      Set.preimage_univ, VectorMeasure.map_apply _ hφ MeasurableSet.univ, Set.preimage_univ]
  let finitePairing := hfin (id ∘ π)
  simp only [Pi.zero_apply, smul_zero, o4WardSamplingPhase, momentumPairing, Prod.fst_zero,
    Prod.snd_zero, zero_mul, zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Finset.prod_const_one]
  rw [VectorMeasure.integral_const, ContinuousLinearMap.mul_apply', one_mul, hmass]
  have hlabel : packet7C3SeedLabelEquiv G 4 (referenceTorus_jetToLabel ∘ π) =
      packet7C3SeedLabelEquiv G 4 referenceTorus_jetToLabel ∘ π := by
    unfold packet7C3SeedLabelEquiv
    split_ifs <;> rfl
  rw [show μ = V 4 (packet7C3SeedLabelEquiv G 4 (referenceTorus_jetToLabel ∘ π)) from rfl, hlabel]

end TiltedIsing.Impl.Reference
