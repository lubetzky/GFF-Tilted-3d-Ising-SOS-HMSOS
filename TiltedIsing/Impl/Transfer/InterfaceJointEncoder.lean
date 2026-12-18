-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointEncoderData
public import TiltedIsing.Impl.Transfer.InterfaceTheoremConditional
public import TiltedIsing.Impl.Interface.InterfaceWitnessEnlargement

/-! # The finite-volume encoder and the actual joint law `P_n`

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (`cor:history-joint-diagonal` at depth three: the reference tiling and its geometric history groups "have a
unique stationary mixing limit, independently of the approximating windings") and
Proposition 6.19 [`prop:physical-interface-law`] (the diagonal history law).

The finite-volume object is the *diagonal history law*: a physical tiling `M` is drawn from the image
law `ν^U_{β,Γ}` (`interfaceImageMeasure`, eq. (4.5) [`eq:interface-image-weight`]), then a complete
three-stage history `X` over the reference surface of `M` is drawn from the complete conditional
history law (`interfaceCompleteHistoryMeasure`, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).  The encoder `interfaceJointEncode`
sends `(M, X)` to the joint carrier: the base datum at each site is the orientation of the reference
lozenge anchored there, and the surface datum is the finite set of the complete geometric groups of
`X` meeting the site, recorded relatively to the site (`interfaceSurfaceDatum`, with the six-class
witness enlargement `interfaceWitnessEnlargement` of the groups).  The law `P_n` is the push-forward
of the diagonal history law.  It is not conditioned on a horizontal face: the horizontal-face
conditioning of the joint-limit statements (`InterfaceJointHorizontalConditioningStatement`) is
the source's passage from the diagonal to the physical law.

The law is a `ProbabilityMeasure` for every parameter by a junk branch (a Dirac mass) taken only when
the normalizers are not finite and positive, which does not occur for `β ≥ β₀` and `n ≥ 3`
(`InterfaceJointEncoderProbability.lean`).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
open scoped TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The base datum field of a physical tiling: the orientation of the reference lozenge anchored at
each site `x` (the black triangle over `x`).  It is periodic under the diagonal lattice, being read
off a torus tiling. -/
def interfaceJointBaseField (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    ℤ × ℤ → InterfaceJointLimitBase :=
  fun x => (physicalMatchingEquiv n Θ₁ Θ₂ M.1).val (blackVertex x)

/-- The encoder of the finite-volume diagonal history: a physical tiling `M` and a complete history
`X` over its reference surface are sent to the joint-limit configuration (surface datum, base
datum).  The visible groups are all complete geometric groups of `X`, enlarged by the six-class
witness enlargement of `U`. -/
def interfaceJointEncode {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (X : InterfaceHistoryOf M) :
    InterfaceJointLimitConfiguration :=
  (fun x => interfaceSurfaceDatum (interfaceWitnessEnlargement U β M)
      (interfacePerturbedCompleteObservation (interfaceWitnessEnlargement U β M)
        (fun _ => True) X) x,
    interfaceJointBaseField M)

/-- The encoder is measurable for the discrete sigma-algebra of the countable history carrier. -/
theorem measurable_interfaceJointEncode {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : Measurable (interfaceJointEncode U β M) :=
  measurable_from_top

/-- The finite-volume diagonal history law on the joint-limit carrier: the push-forward of the image
law of tilings and the complete conditional history laws under the encoder.  A measure (of total
mass one exactly when the normalizers are finite and positive). -/
def interfaceJointMeasure {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) : Measure InterfaceJointLimitConfiguration :=
  Measure.sum fun M : RootingVolumeTorusTiling n Θ₁ Θ₂ =>
    interfaceImageMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn {M} •
      (interfaceCompleteHistoryMeasure U β hn M).map (interfaceJointEncode U β M)

/-- The junk configuration used when the law is not a probability measure. -/
def interfaceJointDefaultConfiguration : InterfaceJointLimitConfiguration :=
  (fun _ => none, fun _ => 0)

/-- The actual finite-volume joint law `P_n` at the period `Θ n` of the winding sequence, as a
probability measure for every parameter: the diagonal history law `interfaceJointMeasure` when
`3 ≤ n` and it has total mass one, and a Dirac mass otherwise (the junk branch is not taken for
`β ≥ β₀`, `n ≥ 3`; see `InterfaceJointEncoderProbability.lean`). -/
def interfaceJointLaw {C₀ : ℕ} (U : InterfacePerturbation C₀) (β _θ₁ _θ₂ : ℝ)
    (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+) : ProbabilityMeasure InterfaceJointLimitConfiguration :=
  if h : ∃ hn : 3 ≤ (n : ℕ),
      IsProbabilityMeasure (interfaceJointMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn) then
    ⟨interfaceJointMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β h.choose, h.choose_spec⟩
  else ⟨Measure.dirac interfaceJointDefaultConfiguration, inferInstance⟩

/-- The joint law family of the K4 contracts (`InterfaceJointLawFamily`) is the actual one. -/
def interfaceJointLawFamily : InterfaceJointLawFamily :=
  fun {_} U β θ₁ θ₂ Θ n => interfaceJointLaw U β θ₁ θ₂ Θ n

/-- Off the junk branch the law is the diagonal history law. -/
theorem interfaceJointLaw_coe {C₀ : ℕ} (U : InterfacePerturbation C₀) (β θ₁ θ₂ : ℝ)
    (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+) (hn : 3 ≤ (n : ℕ))
    (hp : IsProbabilityMeasure
      (interfaceJointMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn)) :
    (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration) =
      interfaceJointMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn := by
  have h : ∃ hn : 3 ≤ (n : ℕ),
      IsProbabilityMeasure (interfaceJointMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn) :=
    ⟨hn, hp⟩
  have e : interfaceJointLaw U β θ₁ θ₂ Θ n =
      (⟨interfaceJointMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn, hp⟩ :
        ProbabilityMeasure InterfaceJointLimitConfiguration) := by
    unfold interfaceJointLaw
    exact dif_pos h
  rw [e]
  rfl

/-! ## Statement

Source: Corollary 6.14 [`cor:history-joint-diagonal`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (joint law of the perturbed
tiling and its geometric history groups, stationary under reindexing of sites), the diagonal history
law of Proposition 6.19 [`prop:physical-interface-law`], and the complete groups, §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].
Lean: `interfaceJointLaw U β θ₁ θ₂ Θ n` is the push-forward of the image law of tilings (`ν^U_{β,Γ_n}`
with `Γ_n = Θ n`) and the complete conditional history laws under `interfaceJointEncode`; `θ₁`, `θ₂`
are carried only for the signature of `InterfaceJointLawFamily` (the law depends on the winding
sequence through `Θ n`, as `interfacePhysicalHistoryLawSequence`).  Junk branch: a Dirac mass when
`n < 3` or the diagonal history law is not a probability measure (never for `β ≥ β₀`, `3 ≤ n`,
`InterfaceJointEncoderProbability.lean`).  NOT proved here: stationarity of `P_n` under the
reindexing shift for all `v ∈ ℤ²` (only periodicity under the period lattice, in
`InterfaceJointEncoderCovariance.lean`); the identification of the horizontal-face conditioning of
`P_n` with the physical rooted law `Q_n` (the Palm identity eq. (6.12) [`eq:physical-palm-probability`] of
Proposition 6.10 [`prop:history-rooting`], which Proposition 6.19 [`prop:physical-interface-law`] applies at depth three:
the horizontal-face event has probability `n²/N₀`); the covariance of the third-stage columns under periods. -/

end

end TiltedIsing.Impl.Transfer

end
