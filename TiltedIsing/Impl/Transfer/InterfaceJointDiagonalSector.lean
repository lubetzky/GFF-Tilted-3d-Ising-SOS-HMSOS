-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalAssembly
public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalBase

/-! # Transfer of physical sector cylinder convergence to the joint law -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped InterfaceDiscreteMeasurable

/-- Statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
The finite cylinder is read from the actual physical image law, and its
limiting cylinder from the orientation field of the planar sector limit.
The finitely many periods below three can be omitted. The sector-limit
provider supplies this premise, uniformly along all admissible windings. -/
def InterfaceSectorOrientationConvergence {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β θ₁ θ₂ : ℝ) (L : StationaryErgodicLozengeLaw) : Prop :=
  ∀ (Θ : ℕ+ → ℕ+ × ℕ+), TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ →
    ∀ (C : Finset (ℤ × ℤ)) (η : (ℤ × ℤ) → InterfaceKernelLawV),
    Tendsto (fun n : ℕ+ =>
      if hn : 3 ≤ (n : ℕ) then
        interfaceImageMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn
          {M | ∀ i ∈ C, interfaceJointBaseField M i = η i}
      else 0) atTop
      (𝓝 (interfaceLozengeBaseLaw L {φ | ∀ i ∈ C, φ i = η i}))

/-- The probability law used as the base limit in the joint-limit criterion. -/
noncomputable def interfaceSectorBaseProbability (L : StationaryErgodicLozengeLaw) :
    ProbabilityMeasure ((ℤ × ℤ) → InterfaceKernelLawV) :=
  ⟨interfaceLozengeBaseLaw L, by
    let : IsProbabilityMeasure L.measure := L.probability
    exact (Measure.isProbabilityMeasure_map_iff
      measurable_interfaceBlackOrientationField.aemeasurable).2 inferInstance⟩

/--
Statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
The cylinder convergence of the physical sector law gives the base
cylinder convergence of the encoded coupling. The mixing base limit
is the orientation pushforward of the same planar sector law.
-/
theorem interfaceJointDiagonal_base_of_sectorConvergence {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (θ₁ θ₂ : ℝ) (L : StationaryErgodicLozengeLaw),
      InterfaceSectorOrientationConvergence U β θ₁ θ₂ L →
      HmsosMixingLozengeLaw L →
      @JointLimitBaseMixing JointDiagonalShift (ℤ × ℤ) InterfaceKernelLawV _
          jointDiagonalSiteAction _ (interfaceSectorBaseProbability L :
            Measure ((ℤ × ℤ) → InterfaceKernelLawV)) ∧
        ∀ (Θ : ℕ+ → ℕ+ × ℕ+) (_ : TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ)
          (C : Finset (ℤ × ℤ)) (η : (ℤ × ℤ) → InterfaceKernelLawV),
          Tendsto (fun n : ℕ+ =>
            (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration)
              {p | ∀ i ∈ C, p.2 i = η i}) atTop
            (𝓝 (interfaceLozengeBaseLaw L {φ | ∀ i ∈ C, φ i = η i})) := by
  obtain ⟨β₀, hbase⟩ := interfaceJointLaw_baseMarginal_largeBeta U
  refine ⟨β₀, fun β hβ θ₁ θ₂ L hconv hmix =>
    ⟨interfaceJointDiagonal_baseMixing_of_lozengeMixing L hmix, ?_⟩⟩
  intro Θ hΘ C η
  let E : Set ((ℤ × ℤ) → InterfaceKernelLawV) := C.restrict ⁻¹' {C.restrict η}
  have hE : MeasurableSet E :=
    (measurableSet_singleton _).preimage (Finset.measurable_restrict _)
  apply (hconv Θ hΘ C η).congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ+)] with n hn
  have hn3 : 3 ≤ (n : ℕ) := by exact_mod_cast hn
  rw [dite_eq_left hn3]
  have heq := congrArg (fun μ : Measure ((ℤ × ℤ) → InterfaceKernelLawV) => μ E)
    (hbase β hβ θ₁ θ₂ Θ n hn3)
  rw [Measure.map_apply measurable_snd hE, Measure.map_apply measurable_from_top hE] at heq
  have hEeq : E = {φ | ∀ i ∈ C, φ i = η i} := by
    ext φ
    simp only [E, Set.mem_preimage, Set.mem_singleton_iff, Finset.restrict_def,
      funext_iff, Subtype.forall, Set.mem_ofPred_eq]
  rw [hEeq] at heq
  exact heq.symm

/--
Statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
Any locally convergent joint law with the given sector limit has precisely
the orientation pushforward of the sector limit as its base marginal.
Convergence of joint windows with empty surface window identifies each
finite base marginal, then projective uniqueness identifies the measure.
-/
theorem interfaceJointBaseLaw_eq_of_sectorConvergence {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (θ₁ θ₂ : ℝ) (L : StationaryErgodicLozengeLaw),
      InterfaceSectorOrientationConvergence U β θ₁ θ₂ L →
      HmsosMixingLozengeLaw L →
      ∀ (Θ : ℕ+ → ℕ+ × ℕ+) (_ : TiltedIsing.IsAdmissibleWinding θ₁ θ₂ Θ)
        (J : ProbabilityMeasure InterfaceJointLimitConfiguration),
        InterfaceJointConvergesLocally
          (fun n => (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration))
          (J : Measure InterfaceJointLimitConfiguration) →
        interfaceJointBaseLaw J = interfaceLozengeBaseLaw L := by
  classical
  obtain ⟨β₀, hbase⟩ := interfaceJointDiagonal_base_of_sectorConvergence U
  refine ⟨β₀, fun β hβ θ₁ θ₂ L hsector hmix Θ hΘ J hJ => ?_⟩
  let ν : Measure ((ℤ × ℤ) → InterfaceKernelLawV) := interfaceSectorBaseProbability L
  let : IsProbabilityMeasure ν := (interfaceSectorBaseProbability L).property
  let W (C : Finset (ℤ × ℤ)) := ν.map C.restrict
  let (C : Finset (ℤ × ℤ)) : IsFiniteMeasure (W C) :=
    inferInstanceAs (IsFiniteMeasure (ν.map C.restrict))
  change interfaceJointBaseLaw J = ν
  refine IsProjectiveLimit.unique (P := W) (fun C => ?_) (fun _ => rfl)
  apply Measure.ext_of_singleton
  intro s
  let η (i : ℤ × ℤ) : InterfaceKernelLawV := if hi : i ∈ C then s ⟨i, hi⟩ else 0
  let E : Set ((ℤ × ℤ) → InterfaceKernelLawV) := {φ | ∀ i ∈ C, φ i = η i}
  have hE : (C.restrict : ((ℤ × ℤ) → InterfaceKernelLawV) → C → InterfaceKernelLawV) ⁻¹'
      {s} = E := by
    ext φ
    change C.restrict φ = s ↔ ∀ i ∈ C, φ i = η i
    constructor
    · intro h i hi
      simpa [η, hi, Finset.restrict_def] using congrFun h ⟨i, hi⟩
    · intro h
      funext i
      simpa [η, i.property, Finset.restrict_def] using h i i.property
  have hatom (Q : Measure InterfaceJointLimitConfiguration) :
      jointLimitWindowLaw Q (∅ : Finset (ℤ × ℤ)) C
        {(fun _ => (none : InterfaceJointLimitSurface), s)} = Q (Prod.snd ⁻¹' E) := by
    rw [jointLimitWindowLaw, Measure.map_apply (jointLimitProjection_measurable _ _)
      (measurableSet_singleton _), ← hE]
    congr 1
    ext x
    simp [jointLimitProjection, Subsingleton.elim ((∅ : Finset (ℤ × ℤ)).restrict x.1)
      (fun _ => (none : InterfaceJointLimitSurface))]
  have ht := hJ (∅ : Finset (ℤ × ℤ)) C (fun _ => none, s)
  simp_rw [hatom] at ht
  have ht' := (hbase β hβ θ₁ θ₂ L hsector hmix).2 Θ hΘ C η
  have heq : (J : Measure InterfaceJointLimitConfiguration) (Prod.snd ⁻¹' E) = ν E :=
    tendsto_nhds_unique ht ht'
  rw [interfaceJointBaseLaw, show W C = ν.map C.restrict from rfl,
    Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton _),
    Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton _), hE,
    Measure.map_apply measurable_snd
      (hE ▸ (measurableSet_singleton _).preimage (Finset.measurable_restrict C))]
  exact heq

end TiltedIsing.Impl.Transfer
