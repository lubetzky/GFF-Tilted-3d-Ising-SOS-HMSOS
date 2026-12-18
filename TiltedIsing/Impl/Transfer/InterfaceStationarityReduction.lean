-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceCouplingDiagonal
public import TiltedIsing.Impl.Transfer.InterfacePalmIdentity

/-! # Reduction of the stationarity of the joint law `P_n` to the covariance of the encoder

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] and the proof of Proposition 6.19 [`prop:physical-interface-law`] (the diagonal history law is invariant under the
translation action on interfaces, followed by the renormalization of the volume strip).

The cube translations `w` of `Z^3` act on the unbounded bubble-free interfaces
(`physicalInterfaceCubeTranslateAction`). They commute with the diagonal translations `(k,k,k)`,
hence descend to the diagonal orbit space and, through the orbit correspondence of the sampling
theory (`physicalInterfaceDiagonalHistoryOrbit`), act by bijections `interfaceDiagonalTranslate w` on
the carrier of diagonal histories `Sigma M, (matching history fiber over M)`, which is the carrier of
the pairs `(M, X)` of a tiling and a complete history (`interfacePairEquiv`). The weight
`exp(-beta(A(I)-N_0)+U(I))` of a diagonal history is invariant (`interfaceDiagonalTranslate_weight`:
`physicalInterfacePerturbedWeight_cubeTranslate` and independence of the matching).

PROVEN here: the weight invariance, and the reduction
`interfaceJointMeasure_shift_invariant_of_covariance`: if the encoder is covariant,
`enc(T_w D) = shift_{-diagProj w} (enc D)` (`InterfaceEncoderTranslationCovariant`), then the diagonal
history law `interfaceJointMeasure` is invariant under every shift `interfaceJointLimitShift v`.
NOT proved here: the covariance of the encoder itself (it needs the translation of complete histories,
their atoms and their enlargements; see the statement).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
open scoped TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- Cube translation descends to the diagonal orbit space of interfaces. -/
def interfaceOrbitTranslate (n Θ₁ Θ₂ : ℕ+) (w : Cube) :
    PhysicalInterfaceDiagonalOrbit n Θ₁ Θ₂ ≃ PhysicalInterfaceDiagonalOrbit n Θ₁ Θ₂ where
  toFun := Quotient.map (physicalInterfaceCubeTranslateAction (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) w) (by
    rintro I J ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    simp only [physicalInterfaceDiagonalAction]
    rw [physicalInterfaceCubeTranslateAction_add, physicalInterfaceCubeTranslateAction_add,
      add_comm])
  invFun := Quotient.map (physicalInterfaceCubeTranslateAction (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (-w)) (by
    rintro I J ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    simp only [physicalInterfaceDiagonalAction]
    rw [physicalInterfaceCubeTranslateAction_add, physicalInterfaceCubeTranslateAction_add,
      add_comm])
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h I =>
      apply Quotient.sound
      refine ⟨0, ?_⟩
      simp only [physicalInterfaceDiagonalAction]
      rw [physicalInterfaceCubeTranslateAction_add, physicalInterfaceCubeTranslateAction_add]
      have h2 : ((0 : ℤ), (0 : ℤ), (0 : ℤ)) + -w + w = (0, 0, 0) := by ext <;> simp
      rw [h2, physicalInterfaceCubeTranslateAction_zero]
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | h I =>
      apply Quotient.sound
      refine ⟨0, ?_⟩
      simp only [physicalInterfaceDiagonalAction]
      rw [physicalInterfaceCubeTranslateAction_add, physicalInterfaceCubeTranslateAction_add]
      have h2 : ((0 : ℤ), (0 : ℤ), (0 : ℤ)) + w + -w = (0, 0, 0) := by ext <;> simp
      rw [h2, physicalInterfaceCubeTranslateAction_zero]

/-- Cube translation acts on the carrier of diagonal histories, through the orbit correspondence of
the sampling theory (the diagonal strip is a set of representatives of the orbits, so translating a
representative and renormalizing the volume is the induced action on orbits). -/
def interfaceDiagonalTranslate (n Θ₁ Θ₂ : ℕ+) (w : Cube) :
    PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂ ≃ PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂ :=
  (physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂).trans
    ((interfaceOrbitTranslate n Θ₁ Θ₂ w).trans (physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂).symm)

/-- The orbit of a diagonal history is the orbit of its interface. -/
theorem physicalInterfaceDiagonalHistoryOrbit_eq_mk (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) :
    physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂ D = Quotient.mk _ D.2.2.1 := by
  let S := (physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂).symm D
  have hrep : S.1 = D.2.2.1 := by
    have h := congrArg (fun X : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂ => X.2.2.1)
      ((physicalInterfaceDiagonalMatchingHistoryEquiv n Θ₁ Θ₂).apply_symm_apply D)
    change S.1 = D.2.2.1 at h
    exact h
  change Quotient.mk _ S.1 = _
  rw [hrep]

/-- The weight of a diagonal history is invariant under every cube translation (`physicalInterfacePerturbedWeight_cubeTranslate`, independence of the matching
`physicalInterfacePerturbedWeight_matchingInvariant`, the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
theorem interfaceDiagonalTranslate_weight {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) (w : Cube) (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) :
    physicalInterfaceDiagonalHistoryWeight U β hn (interfaceDiagonalTranslate n Θ₁ Θ₂ w D) =
      physicalInterfaceDiagonalHistoryWeight U β hn D := by
  let D' := interfaceDiagonalTranslate n Θ₁ Θ₂ w D
  have h1 : physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂ D' =
      interfaceOrbitTranslate n Θ₁ Θ₂ w (physicalInterfaceDiagonalHistoryOrbit n Θ₁ Θ₂ D) := by
    simp [D', interfaceDiagonalTranslate]
  rw [physicalInterfaceDiagonalHistoryOrbit_eq_mk, physicalInterfaceDiagonalHistoryOrbit_eq_mk] at h1
  obtain ⟨k, hk⟩ := Quotient.exact h1
  have hk' : physicalInterfaceCubeTranslateAction w D.2.2.1 =
      physicalInterfaceCubeTranslateAction (k, k, k) D'.2.2.1 := hk
  unfold physicalInterfaceDiagonalHistoryWeight
  calc interfacePerturbedWeight U β hn D'.1.1 D'.1.2 D'.2.2.1
      = interfacePerturbedWeight U β hn D.1.1 D.1.2 D'.2.2.1 :=
        physicalInterfacePerturbedWeight_matchingInvariant U β hn D.1.1 D'.1.1 D.1.2 D'.1.2 _
    _ = interfacePerturbedWeight U β hn D.1.1 D.1.2
          (physicalInterfaceCubeTranslateAction (k, k, k) D'.2.2.1) :=
        (physicalInterfacePerturbedWeight_cubeTranslate U β hn D.1.1 D.1.2 _ _).symm
    _ = interfacePerturbedWeight U β hn D.1.1 D.1.2
          (physicalInterfaceCubeTranslateAction w D.2.2.1) := by rw [hk']
    _ = interfacePerturbedWeight U β hn D.1.1 D.1.2 D.2.2.1 :=
        physicalInterfacePerturbedWeight_cubeTranslate U β hn D.1.1 D.1.2 _ _

/-- The encoder on the carrier of diagonal histories. -/
def interfaceDiagonalEncode {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂) : InterfaceJointLimitConfiguration :=
  interfaceJointEncode U β ((interfacePairEquiv n Θ₁ Θ₂).symm D).1
    ((interfacePairEquiv n Θ₁ Θ₂).symm D).2

/-- The horizontal cubic translation of the carrier of diagonal histories by `(-v_1, -v_2, 0)`, whose
projection to the diagonal plane is the shift `x ↦ x + v` of the sites (`diagProj (-v_1,-v_2,0) = -v`). -/
def interfaceHorizontalTranslate (n Θ₁ Θ₂ : ℕ+) (v : ℤ × ℤ) :
    PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂ ≃ PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂ :=
  interfaceDiagonalTranslate n Θ₁ Θ₂ (-v.1, -v.2, 0)

/-- TRANSLATION COVARIANCE OF THE ENCODER (the hypothesis of the reduction; NOT proved here): the
configuration encoded from the horizontal translate of a diagonal history is the reindexed encoding,
`enc(tau D)(x) = enc(D)(x + v)`.  A translation moves every geometric feature of the history, a site
included, and all coordinates of the joint carrier are relative to the site
(`InterfaceJointCarrier.lean`).  The vertical (diagonal) part of a general cubic translation acts
trivially, since `(k,k,k)` fixes every diagonal orbit. -/
def InterfaceEncoderTranslationCovariant (n Θ₁ Θ₂ : ℕ+) {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) : Prop :=
  ∀ (v : ℤ × ℤ) (D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂),
    interfaceDiagonalEncode U β (interfaceHorizontalTranslate n Θ₁ Θ₂ v D) =
      interfaceJointLimitShift v (interfaceDiagonalEncode U β D)

/-- Every mass of the diagonal history law on the joint carrier is a normalized sum of diagonal
weights over the histories whose encoding lies in the event. -/
theorem interfaceJointMeasure_apply_diagonal {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ))
    (hZ : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      interfaceCompleteHistoryNormalizer U β hn M ≠ 0 ∧
        interfaceCompleteHistoryNormalizer U β hn M ≠ ∞)
    (B : Set InterfaceJointLimitConfiguration) (hB : MeasurableSet B) :
    interfaceJointMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn B =
      (physicalInterfaceDiagonalHistoryPartitionENN (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn)⁻¹ *
        ∑' D : PhysicalInterfaceDiagonalHistory n Θ₁ Θ₂,
          if interfaceDiagonalEncode U β D ∈ B then
            physicalInterfaceDiagonalHistoryWeight U β hn D else 0 := by
  let r : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, InterfaceHistoryOf M) →
      InterfacePhysicalHistory := fun _ => ⟨fun _ => false, fun _ => false, fun _ => false, fun _ => false⟩
  rw [← interfaceCouplingOf_map_fst r U β hn, Measure.map_apply measurable_fst hB,
    ← Set.prod_univ,
    interfaceCouplingOf_apply_diagonal r U β hn hZ _ (hB.prod MeasurableSet.univ)]
  congr 1
  refine tsum_congr fun D => ?_
  simp only [interfaceDiagonalEncode, interfacePairReadWith, Set.mem_prod, Set.mem_univ, and_true]
  exact if_congr Iff.rfl rfl rfl

/-- **Reduction of stationarity (PROVEN UNDER FURTHER ASSUMPTIONS).**  If the encoder is covariant
(`InterfaceEncoderTranslationCovariant`) then the diagonal history law on the joint carrier is
invariant under every reindexing of sites `interfaceJointLimitShift v`, `v ∈ Z^2`.  The weights are
invariant by `interfaceDiagonalTranslate_weight`, and the translation is a bijection of the carrier of
diagonal histories. -/
theorem interfaceJointMeasure_shift_invariant_of_covariance {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (hn : 3 ≤ (n : ℕ))
    (hZ : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      interfaceCompleteHistoryNormalizer U β hn M ≠ 0 ∧
        interfaceCompleteHistoryNormalizer U β hn M ≠ ∞)
    (hcov : InterfaceEncoderTranslationCovariant n Θ₁ Θ₂ U β) (v : ℤ × ℤ) :
    MeasurePreserving (interfaceJointLimitShift v)
      (interfaceJointMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn)
      (interfaceJointMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn) := by
  refine ⟨measurable_interfaceJointLimitShift v, ?_⟩
  ext B hB
  rw [Measure.map_apply (measurable_interfaceJointLimitShift v) hB,
    interfaceJointMeasure_apply_diagonal U β hn hZ _ (measurable_interfaceJointLimitShift v hB),
    interfaceJointMeasure_apply_diagonal U β hn hZ B hB]
  congr 1
  rw [← (interfaceHorizontalTranslate n Θ₁ Θ₂ v).tsum_eq
    (fun D => if interfaceDiagonalEncode U β D ∈ B then
      physicalInterfaceDiagonalHistoryWeight U β hn D else 0)]
  refine tsum_congr fun D => ?_
  have hw := interfaceDiagonalTranslate_weight U β hn (-v.1, -v.2, 0) D
  change physicalInterfaceDiagonalHistoryWeight U β hn (interfaceHorizontalTranslate n Θ₁ Θ₂ v D) = _
    at hw
  rw [hw, hcov v D]
  rfl

/-- **Stationarity of the actual joint law `P_n` under covariance of the encoder (PROVEN UNDER
FURTHER ASSUMPTIONS).**  For every perturbation there is `β₀` such that for `β ≥ β₀`, every winding
sequence and `3 ≤ n`, if the encoder of the torus `(n, (Θ n).1, (Θ n).2)` is translation covariant
(`InterfaceEncoderTranslationCovariant`), then `interfaceJointLaw U β θ₁ θ₂ Θ n` is invariant under
every reindexing of sites. -/
theorem interfaceJointLaw_shift_invariant_of_covariance {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+) (hn : 3 ≤ (n : ℕ)),
      InterfaceEncoderTranslationCovariant n (Θ n).1 (Θ n).2 U β → ∀ v : ℤ × ℤ,
      MeasurePreserving (interfaceJointLimitShift v)
        (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration)
        (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration) := by
  obtain ⟨β₁, hβ₁⟩ := interfaceJointLaw_coe_of_large_beta U
  obtain ⟨β₂, hβ₂⟩ := interfacePerturbedPrimitiveLaw_of_positive_budget U
  refine ⟨max β₁ β₂, fun β hβ θ₁ θ₂ Θ n hn hcov v => ?_⟩
  rw [hβ₁ β ((le_max_left _ _).trans hβ) θ₁ θ₂ Θ n hn]
  have hZ : ∀ M : RootingVolumeTorusTiling n (Θ n).1 (Θ n).2,
      interfaceCompleteHistoryNormalizer U β hn M ≠ 0 ∧
        interfaceCompleteHistoryNormalizer U β hn M ≠ ∞ := fun M =>
    let h := hβ₂ β ((le_max_right _ _).trans hβ) (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) hn M.1 M.2
    ⟨h.1, h.2.1⟩
  exact interfaceJointMeasure_shift_invariant_of_covariance U β hn hZ hcov v

/-! ## Statement

Source: Corollary 6.14 [`cor:history-joint-diagonal`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]
(the diagonal history law is invariant under translation of interfaces and renormalization of the
volume strip).
Lean: `interfaceDiagonalTranslate_weight`: PROVEN, every cube translation preserves the diagonal
history weight (no premises; parameters `U β hn`, `w`).  `interfaceJointMeasure_apply_diagonal`:
PROVEN, `P_n(B)` is the normalized weight sum over diagonal histories whose encoding lies in `B`
(premise `hZ`: the complete-history normalizers are finite and nonzero, discharged for `β ≥ β₀` by
`interfacePerturbedPrimitiveLaw_of_positive_budget`).  `interfaceJointMeasure_shift_invariant_of_covariance`
and `interfaceJointLaw_shift_invariant_of_covariance`: PROVEN UNDER FURTHER ASSUMPTIONS, the single
assumption being `InterfaceEncoderTranslationCovariant n Θ₁ Θ₂ U β`, i.e. `enc(tau_v D) = shift_v enc(D)`
for the horizontal translates of diagonal histories; quantifier order `U`, `β₀`, `β ≥ β₀`, winding
sequence, `n`, covariance, `v`.  NOT proved: the covariance of the encoder (translation of complete
histories, their atoms and groups, the six-class enlargement, the planar relative coordinates, the
reference cube, the base field).  The reduction is a conditional helper (distinct `_of_covariance`
names) and does not count as the source's stationarity. -/

end

end TiltedIsing.Impl.Transfer

end
