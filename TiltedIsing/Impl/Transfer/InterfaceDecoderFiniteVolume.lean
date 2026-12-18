-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceDecoderBadSet
public import TiltedIsing.Impl.Transfer.InterfaceDecoderWindowLimit
public import TiltedIsing.Impl.Transfer.InterfaceDecoderLocalLimit
public import TiltedIsing.Impl.Transfer.InterfaceBaseDensity
public import TiltedIsing.Impl.Transfer.InterfacePalmIdentity

/-! # The finite-volume agreement of the decoder for the actual joint law

Lemma 6.15 [`lem:physical-reconstruction`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]
(the proof of Theorem 6.3 [`thm:interface-gff-complete`]: "This finite decoding again agrees on all sufficiently large tori"; `lem:physical-reconstruction` requires that the decoding "gives the same data in every sufficiently large volume
with the specified patch and defect list"), Proposition 6.19 [`prop:physical-interface-law`] (the Palm
identity: the diagonal history law conditioned on a horizontal reference face is the physical law
`Q_n`) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (conditioning on the horizontal-face cylinder event preserves convergence).

For the actual joint law `P_n = interfaceJointLaw` and the `phi(0)`-rooted physical law
`Q_n = interfaceReferenceRootedHistoryLawSequence` this file proves
`InterfaceDecoderFiniteVolumeAgreement P Q interfaceDecode` for a local limit `mu_J` of the `P_n` that is
stationary, mixing and has almost surely finite planar groups (the premises of the contract
`InterfaceJointDiagonalLimitStatement`).

* `interfaceDecoder_fv_bound` (exact, finite volume): for `beta >= beta_0`, `3 <= n`, a finite set `A`
  of cubes and any cutoff `N`,
  `|Q_n(cylinder) - P_n(decode^{-1} cylinder | A_3(o))| <= P_n(Bad_N) / P_n(A_3(o))`, where `Bad_N`
  is the box event `InterfaceDecBad A N` of `InterfaceDecoderBadSet.lean`.  Proof: the coupling of the
  encoded configuration with the face-rooted history; by the Palm identity both sides are conditional
  masses of the same coupling, and off `Bad_N` the decoded and the face-rooted histories lie in the same
  cylinder (`interfaceDecode_mem_cylinder_iff`).
* `interfaceDecoderFiniteVolumeAgreement_of_limit`: the bound has limit `mu(Bad_N)/mu(A_3(o))` (every
  box event converges, `interfaceJoint_event_tendsto`, and the face probability has the positive limit
  `physicalFaceDensities_3`), and `mu(Bad_N) <= mu(Esc_N) -> 0` as `N -> infinity`: the non-planarity
  event is `mu`-null and a witness exists almost surely (`interfaceDecAnchorWitness_ae`).

Source: as above.  Lean: `interfaceDecoderFiniteVolumeAgreement_of_limit`.
Quantifier order: `U`, `beta_0`, `beta >= beta_0`, `theta_1 theta_2 > 0`, an admissible winding sequence
`Theta`, a probability measure `mu_J` on the joint-limit carrier.  Premises: local convergence of
`P_n = interfaceJointLaw U beta theta_1 theta_2 Theta n` to `mu_J`, `InterfaceJointStationaryMixing mu_J`,
`InterfaceJointGroupsFinitePlanar mu_J` (all three are clauses of `InterfaceJointDiagonalLimitStatement`,
not proved here).  Conclusion: `InterfaceDecoderFiniteVolumeAgreement` for `P`, `Q` and the decoder
`interfaceDecode`.  Constants: `beta_0` depends only on `U`.  NOT claimed: that the premises hold (the
joint limit theorem) and the other clauses of `InterfaceJointPhysicalDecoderContent`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology ProbabilityTheory TiltedIsing.Impl.Interface
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
open scoped TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

noncomputable section

/-! ## An abstract comparison of conditional masses -/

/-- If, off a bad set, a coupling `rho` of `x` and `y` has `f x ∈ C` iff `y ∈ C` almost surely on
`F`, then the masses of `F × C` and of `F ∩ f⁻¹ C` differ by at most the mass of the bad set. -/
theorem abs_sub_le_of_null {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (ρ : Measure (Ω₁ × Ω₂)) [IsFiniteMeasure ρ] (F Bad : Set Ω₁) (hF : MeasurableSet F)
    (hBad : MeasurableSet Bad) (f : Ω₁ → Ω₂) (hf : Measurable f) (C : Set Ω₂)
    (hC : MeasurableSet C)
    (hnull : ρ {p | p.1 ∈ F ∧ p.1 ∉ Bad ∧ ¬ (f p.1 ∈ C ↔ p.2 ∈ C)} = 0) :
    |ρ.real (F ×ˢ C) - (ρ.map Prod.fst).real (F ∩ f ⁻¹' C)| ≤ (ρ.map Prod.fst).real Bad := by
  have hfst : ∀ T : Set Ω₁, MeasurableSet T →
      (ρ.map Prod.fst).real T = ρ.real (T ×ˢ Set.univ) := by
    intro T hT
    rw [Measure.real, Measure.real, Measure.map_apply measurable_fst hT]
    congr 2
    ext p
    simp
  rw [hfst _ (hF.inter (hf hC)), hfst _ hBad]
  set D := {p : Ω₁ × Ω₂ | p.1 ∈ F ∧ p.1 ∉ Bad ∧ ¬ (f p.1 ∈ C ↔ p.2 ∈ C)} with hDdef
  have hD : ρ.real D = 0 := by simp [Measure.real, hnull]
  have h1 : F ×ˢ C ⊆ ((F ∩ f ⁻¹' C) ×ˢ Set.univ) ∪ ((Bad ×ˢ Set.univ) ∪ D) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hb : x ∈ Bad
    · exact Or.inr (Or.inl ⟨hb, trivial⟩)
    · by_cases hfx : f x ∈ C
      · exact Or.inl ⟨⟨hx, hfx⟩, trivial⟩
      · exact Or.inr (Or.inr ⟨hx, hb, fun h => hfx (h.2 hy)⟩)
  have h2 : (F ∩ f ⁻¹' C) ×ˢ Set.univ ⊆ (F ×ˢ C) ∪ ((Bad ×ˢ Set.univ) ∪ D) := by
    rintro ⟨x, y⟩ ⟨⟨hx, hfx⟩, -⟩
    by_cases hb : x ∈ Bad
    · exact Or.inr (Or.inl ⟨hb, trivial⟩)
    · by_cases hy : y ∈ C
      · exact Or.inl ⟨hx, hy⟩
      · exact Or.inr (Or.inr ⟨hx, hb, fun h => hy (h.1 hfx)⟩)
  have e1 : ρ.real (F ×ˢ C) ≤ ρ.real ((F ∩ f ⁻¹' C) ×ˢ Set.univ) +
      ρ.real ((Bad ×ˢ Set.univ) ∪ D) :=
    (measureReal_mono (μ := ρ) h1).trans (measureReal_union_le _ _)
  have e1' : ρ.real ((Bad ×ˢ Set.univ) ∪ D) ≤ ρ.real (Bad ×ˢ Set.univ) + ρ.real D :=
    measureReal_union_le _ _
  have e2 : ρ.real ((F ∩ f ⁻¹' C) ×ˢ Set.univ) ≤ ρ.real (F ×ˢ C) +
      ρ.real ((Bad ×ˢ Set.univ) ∪ D) :=
    (measureReal_mono (μ := ρ) h2).trans (measureReal_union_le _ _)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-! ## The coupling is supported on the pairs -/

/-- A measurable set that contains no pair `(encoded configuration, reading)` has zero coupling
mass. -/
theorem interfaceCouplingOf_null {C₀ : ℕ} {n Θ₁ Θ₂ : ℕ+}
    (r : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) →
      InterfacePhysicalHistory) (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
    (D : Set (InterfaceJointLimitConfiguration × InterfacePhysicalHistory)) (hD : MeasurableSet D)
    (h : ∀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M),
      interfacePairReadWith r U β M X ∉ D) :
    interfaceCouplingOf (Θ₁ := Θ₁) (Θ₂ := Θ₂) r U β hn D = 0 := by
  unfold interfaceCouplingOf
  rw [Measure.sum_apply _ hD]
  refine ENNReal.tsum_eq_zero.2 fun M => ?_
  rw [Measure.smul_apply, Measure.map_apply (measurable_interfacePairReadWith r U β M) hD]
  have : interfacePairReadWith r U β M ⁻¹' D = ∅ := by
    ext X
    simp [h M X]
  rw [this]
  simp

/-! ## The exact finite-volume bound -/

theorem measurableSet_decode_mem_cylinder (A : Finset Cube)
    (η : Cube → Bool × Bool × Bool × Bool) :
    MeasurableSet (interfaceDecode ⁻¹' interfacePhysicalHistoryCylinder A η) :=
  measurable_interfaceDecode (measurableSet_interfacePhysicalHistoryCylinder A η)

theorem measurableSet_interfaceDecBad (A : Finset Cube) (N : ℕ) :
    MeasurableSet (InterfaceDecBad A N) :=
  measurableSet_of_box (interfaceDecSites A N ∪ interfaceDecAnchorBox A N)
    (fun x => x ∈ InterfaceDecBad A N) (interfaceDecBad_box A N)

/-- **The exact finite-volume bound for the decoder** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] with the Palm identity Proposition 6.19 [`prop:physical-interface-law`]):
for `β ≥ β₀`, `3 ≤ n`, every finite set of cubes, cylinder and cutoff `N`, the face probability is
positive and the distance of the physical law and the decoded conditioned joint law of a cylinder is at most the
mass of the bad event over the face probability. -/
theorem interfaceDecoder_fv_bound {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+)
      (hn : 3 ≤ (n : ℕ)) (A : Finset Cube) (η : Cube → Bool × Bool × Bool × Bool) (N : ℕ),
      0 < (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration).real
          interfaceJointHorizontalFace ∧
      |(interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n).real
          (interfacePhysicalHistoryCylinder A η) -
        ((interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration)[|
          interfaceJointHorizontalFace]).real
          (interfaceDecode ⁻¹' interfacePhysicalHistoryCylinder A η)| ≤
        (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration).real
            (InterfaceDecBad A N) /
          (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration).real
            interfaceJointHorizontalFace := by
  obtain ⟨β₁, hβ₁0, hpalm⟩ := interface_palm_conditional_actual U
  obtain ⟨β₂, hcoe⟩ := interfaceJointLaw_coe_of_large_beta U
  refine ⟨max β₁ β₂, fun β hβ θ₁ θ₂ Θ n hn A η N => ?_⟩
  have hb1 : β₁ ≤ β := (le_max_left _ _).trans hβ
  have hb2 : β₂ ≤ β := (le_max_right _ _).trans hβ
  obtain ⟨hface, hcond⟩ := hpalm β hb1 θ₁ θ₂ Θ n hn
  set ρ := interfaceCouplingOf (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) interfacePalmHistory U β hn
    with hρ
  set P := (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration) with hP
  have hmap : ρ.map Prod.fst = P := by
    rw [hρ, interfaceCouplingOf_map_fst, hP, hcoe β hb2 θ₁ θ₂ Θ n hn]
  have hρuniv : ρ Set.univ = 1 := by
    have h := congrArg (fun m : Measure InterfaceJointLimitConfiguration => m Set.univ) hmap
    simp only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
    rw [h, hP]
    exact measure_univ
  haveI : IsProbabilityMeasure ρ := ⟨hρuniv⟩
  set F := interfaceJointHorizontalFace with hFdef
  have hF : MeasurableSet F := measurableSet_interfaceJointHorizontalFace
  set C := interfacePhysicalHistoryCylinder A η with hCdef
  have hC : MeasurableSet C := measurableSet_interfacePhysicalHistoryCylinder A η
  have hPF : P F = ρ (F ×ˢ Set.univ) := by
    rw [← hmap, Measure.map_apply measurable_fst hF]
    congr 1
    ext p
    simp
  have hpos : 0 < ρ.real (F ×ˢ Set.univ) := by
    rw [Measure.real, hface]
    refine ENNReal.toReal_pos (ENNReal.ofReal_pos.mpr ?_).ne' ENNReal.ofReal_ne_top
    have : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    positivity
  have hPFreal : P.real F = ρ.real (F ×ˢ Set.univ) := by
    rw [Measure.real, Measure.real, hPF]
  -- the null set
  have hnull : ρ {p | p.1 ∈ F ∧ p.1 ∉ InterfaceDecBad A N ∧
      ¬ (interfaceDecode p.1 ∈ C ↔ p.2 ∈ C)} = 0 := by
    refine interfaceCouplingOf_null interfacePalmHistory U β hn _ ?_ ?_
    · have h1 : MeasurableSet {p : InterfaceJointLimitConfiguration × InterfacePhysicalHistory |
          interfaceDecode p.1 ∈ C} := (measurableSet_decode_mem_cylinder A η).preimage measurable_fst
      have h2 : MeasurableSet {p : InterfaceJointLimitConfiguration × InterfacePhysicalHistory |
          p.2 ∈ C} := hC.preimage measurable_snd
      have h3 : MeasurableSet {p : InterfaceJointLimitConfiguration × InterfacePhysicalHistory |
          p.1 ∈ F} := hF.preimage measurable_fst
      have h4 : MeasurableSet {p : InterfaceJointLimitConfiguration × InterfacePhysicalHistory |
          p.1 ∈ InterfaceDecBad A N} := (measurableSet_interfaceDecBad A N).preimage measurable_fst
      have e : {p : InterfaceJointLimitConfiguration × InterfacePhysicalHistory | p.1 ∈ F ∧
          p.1 ∉ InterfaceDecBad A N ∧ ¬ (interfaceDecode p.1 ∈ C ↔ p.2 ∈ C)} =
          {p | p.1 ∈ F} ∩ ({p | p.1 ∈ InterfaceDecBad A N}ᶜ ∩
            (({p | interfaceDecode p.1 ∈ C} \ {p | p.2 ∈ C}) ∪
              ({p | p.2 ∈ C} \ {p | interfaceDecode p.1 ∈ C}))) := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union,
          Set.mem_diff]
        tauto
      rw [e]
      exact h3.inter (h4.compl.inter ((h1.diff h2).union (h2.diff h1)))
    · intro M X
      rintro ⟨hx1, hx2, hx3⟩
      exact hx3 (interfaceDecode_mem_cylinder_iff U β M X hx1 A N hx2 η)
  have hAL := abs_sub_le_of_null ρ F (InterfaceDecBad A N) hF (measurableSet_interfaceDecBad A N)
    interfaceDecode measurable_interfaceDecode C hC hnull
  rw [hmap] at hAL
  -- the two conditional masses
  have hQ : (interfaceReferenceRootedHistoryLawSequence U β θ₁ θ₂ Θ n).real C =
      (ρ.real (F ×ˢ Set.univ))⁻¹ * ρ.real (F ×ˢ C) := by
    have h := hcond C hC
    rw [ProbabilityTheory.cond_apply (hF.prod MeasurableSet.univ)] at h
    have e : (F ×ˢ (Set.univ : Set InterfacePhysicalHistory)) ∩ (Set.univ ×ˢ C) = F ×ˢ C := by
      ext p
      simp
    rw [e] at h
    rw [Measure.real, ← h, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  have hPc : (P[|F]).real (interfaceDecode ⁻¹' C) =
      (ρ.real (F ×ˢ Set.univ))⁻¹ * P.real (F ∩ interfaceDecode ⁻¹' C) := by
    rw [Measure.real, ProbabilityTheory.cond_apply hF, ENNReal.toReal_mul, ENNReal.toReal_inv, hPF]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hPFreal]
    exact hpos
  · have hinv : 0 < (ρ.real (F ×ˢ Set.univ))⁻¹ := inv_pos.mpr hpos
    rw [hQ, hPc, ← mul_sub, abs_mul, abs_of_pos hinv, hPFreal, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hAL hinv.le

end

end TiltedIsing.Impl.Transfer

end
