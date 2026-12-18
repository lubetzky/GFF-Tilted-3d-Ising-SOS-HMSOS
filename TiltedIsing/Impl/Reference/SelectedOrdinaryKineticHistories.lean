-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticSeries
public import TiltedIsing.Impl.Reference.SelectedCenteredPlacementSlots
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticMass
public import TiltedIsing.Impl.Reference.SelectedCenteredPlacementLimit
import Mathlib.Tactic

/-! # The signed ordinary kinetic stencil on a single set of BBF histories -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The signed contraction of a placement with two retained fields.
The output pair is left as an exterior word, so every mode in the
kinetic stencil acts on the same histories, including all Wick signs. -/
@[expose] noncomputable def nativeOrdinaryRetainedPair
    {b : ℕ} [Nonempty (Fin b)] {f : Fin b → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin 2)) (hk : referenceUV_hasUniquePlacementLabels k)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    Alg (irDim (packet7InitialRadius D) L) := by
  classical
  let c := packet7InitialRadius D
  let s := c/2
  let T := s*L
  let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc))⁻¹
  let role := referenceUV_torusPlacedRole β k
  let m := firstTreeRoleCount role .fastBlack
  let r := firstTreeRoleCount role .external
  exact if h : firstTreeRoleCount role .fastWhite = m then
    let σ := firstTreeBalancedRoleEnum role h
    let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
    let u (q : Fin m) := slot (Fin.castAdd r (Fin.castAdd m q))
    let v (q : Fin m) := slot (Fin.castAdd r (Fin.natAdd m q))
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let keep := referenceUV_placedSlotEquiv k hk
    let B (q : Fin 2) := β (keep q).1 (keep q).2.val
    let X (q : Fin 2) := packet7C3RetainedPositionProbe c L T a (B q)
      (y (keep q).1 (.inl (keep q).2.val))
    let ε := (nativeCenteredExteriorPair_uniformSign (nativeCenteredExternalLabels β k hk)).choose
    let K : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q => ∑ l,
      packet7C3RetainedPositionProbe c L T a ((β (u p).1 (u p).2).1,true)
        (y (u p).1 (.inl (u p).2)) (phiIdx l false) * nativeReceivingCovariance D g L j l *
      packet7C3RetainedPositionProbe c L T a ((β (v q).1 (v q).2).1,false)
        (y (v q).1 (.inl (v q).2)) (phiIdx l true)
    if B 0 = (true,true) ∧ B 1 = (true,false) then
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        A.blackVertex A.whiteVertex,
        (((ε : ℂ) * (A.wickSign * (contractionHistorySign H : ℂ))) *
          contractionCovarianceProduct K H *
          ∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix S A.blackVertex A.whiteVertex K p H).det) •
          ExteriorAlgebra.ιMulti ℂ 2 X
    else 0
  else 0

/-- The diagonal chirality-plus mode of the actual ordinary cumulant
equals the diagonal mode of the same signed exterior pair output for
every mesh mode. -/
theorem nativeOrdinaryPair_mode_eq_histories
    {b : ℕ} [Nonempty (Fin b)] {f : Fin b → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (n : ℤ × ℤ) (β : ∀ i, Fin (f i) → Bool × Bool)
    (hf : ∀ i, Even (f i)) (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc))⁻¹
    let V (i : Fin b) (l : Fin (f i)) :=
      packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))
    let X (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (V i)
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let read := nativeSourceProbe c L n 1 1
    letI : DecidablePred (fun k : ∀ i, Fin (f i) → Option (Fin 2) =>
      referenceUV_hasUniquePlacementLabels k) := Classical.decPred _
    read (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X i))))) =
      read (∑ k : {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k},
        nativeOrdinaryRetainedPair D g L j β k.val k.property y) := by
  classical
  intro c s T a V X C read
  by_cases hn : n ∈ irModes c L
  · let d := irDim c L
    let z : Fin d := irEquiv c L (⟨n,hn⟩,(1 : ℤˣ))
    let out : Finset (Fin (2*d)) := {⟨2*z.val, by omega⟩, ⟨2*z.val+1, by omega⟩}
    let ι := out.orderEmbOfFin (nativeCenteredPairLabels_card z)
    let e := fun l => Pi.basisFun ℂ (Fin (2*d)) (ι l)
    have heq := nativeCenteredPair_modeCumulant_eq_uniquePlacements D g 1 L j 0 0 n hn 1 β y
    simp only [zero_mul, add_zero, mul_one, one_smul] at heq
    rw [map_sum]
    change read (phiEmbed (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (X i))))) = _
    rw [heq]
    apply Finset.sum_congr rfl
    intro k _
    let wt := ∏ i, ∏ l, (k.val i l).elim 1 (fun q => phiGen (V i l) (ι q))
    change wt * read (phiEmbed (gaussianCovarianceJointCumulant C
      (fun i => nativeCenteredPlacedWord c L T a β k.val e i (y i)))) = _
    let role := referenceUV_torusPlacedRole β k.val
    let m := firstTreeRoleCount role .fastBlack
    by_cases h : firstTreeRoleCount role .fastWhite = m
    · let r := firstTreeRoleCount role .external
      let σ := firstTreeBalancedRoleEnum role h
      let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
      let E (q : Fin r) := let z := slot (Fin.natAdd (m+m) q); (k.val z.1 z.2).elim 0 e
      let p := referenceUV_placedSlotEquiv k.val k.property
      let B (q : Fin 2) := β (p q).1 (p q).2.val
      let Y (q : Fin 2) := y (p q).1 (.inl (p q).2.val)
      let U (q : Fin 2) := V (p q).1 (p q).2.val
      let labels := nativeCenteredExternalLabels β k.val k.property
      let ε := (nativeCenteredExteriorPair_uniformSign labels).choose
      have hE : E = e ∘ labels := by
        funext q
        have hq := nativeCenteredExternalLabels_apply β k.val k.property h q
        change k.val (slot (Fin.natAdd (m+m) q)).1 (slot (Fin.natAdd (m+m) q)).2 = some (labels q) at hq
        simp only [E, hq, Option.elim_some, Function.comp_apply]
      have hExt : ExteriorAlgebra.ιMulti ℂ r E = (ε : ℂ) • ExteriorAlgebra.ιMulti ℂ 2 e := by
        rw [hE]
        exact (nativeCenteredExteriorPair_uniformSign labels).choose_spec e
      have hwt : wt = ∏ q, phiGen (U q) (ι q) := by
        have hh (i : Fin b) :=
          referenceUV_placedSlots_weight_eq_product k.val p
            (referenceUV_placedSlotEquiv_apply k.val k.property)
            (fun i l q => phiGen (V i l) (ι q)) i
        unfold wt
        simp_rw [hh]
        rw [← Fintype.prod_sigma']
        exact (Fintype.prod_equiv p _ _ (fun q => by rw [p.symm_apply_apply])).symm
      have htest : wt * read (phiEmbed (ExteriorAlgebra.ιMulti ℂ 2 e)) =
          if B 0 = (true,true) ∧ B 1 = (true,false) then read (ExteriorAlgebra.ιMulti ℂ 2 U) else 0 := by
        rw [hwt]
        simpa only [one_smul, decide_true] using nativeCenteredPair_labelWeight_modeRead D 1 L n hn 1 B Y
      have hShuffle (a b : ℂ) : wt * (a * ((ε : ℂ) * b)) =
          (wt * b) * ((ε : ℂ) * a) := by ring
      have hseries := nativeCenteredPlacedCumulant_eq_histories D g 1 L j 0 0 β k.val e hf h y
      simp only [zero_mul, add_zero, mul_one] at hseries
      rw [hseries]
      unfold nativeOrdinaryRetainedPair
      dsimp only
      rw [dite_eq_left h]
      by_cases hB : B 0 = (true,true) ∧ B 1 = (true,false)
      · rw [ite_eq_left hB]
        simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun H _ => ?_
        rw [show ExteriorAlgebra.ιMulti ℂ r _ = _ from hExt, map_smul, map_smul, smul_eq_mul]
        rw [hShuffle, htest, ite_eq_left hB]
        ring
      · rw [ite_eq_right hB, map_zero]
        simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun H _ => ?_
        rw [show ExteriorAlgebra.ιMulti ℂ r _ = _ from hExt, map_smul, map_smul, smul_eq_mul]
        rw [hShuffle, htest, ite_eq_right hB, zero_mul]
    · have hz := nativeCenteredPlacedCumulant_eq_zero_of_unbalanced c L T a C β k.val e y h
      rw [hz, map_zero, map_zero, mul_zero]
      unfold nativeOrdinaryRetainedPair
      dsimp only
      rw [dite_eq_right h, map_zero]
  · have hz (A : Alg (irDim c L)) : read A = 0 := by
      simp only [read, nativeSourceProbe, dite_eq_right hn, LinearMap.zero_apply]
    rw [hz, hz]

/-- The four-mode kinetic difference is taken on the signed sum of
ordinary BBF histories. All four tests have the same retained slots,
tree choices, determinant and incoming ordinary words. -/
theorem nativeOrdinaryKineticCumulant_eq_histories
    {b : ℕ} [Nonempty (Fin b)] {f : Fin b → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (β : ∀ i, Fin (f i) → Bool × Bool) (hf : ∀ i, Even (f i))
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc))⁻¹
    let X (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
      packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l)))
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    letI : DecidablePred (fun k : ∀ i, Fin (f i) → Option (Fin 2) =>
      referenceUV_hasUniquePlacementLabels k) := Classical.decPred _
    nativeKineticTestTwo c L (phiEmbed (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (X i))))) =
      ∑ k : {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k},
        nativeKineticTestTwo c L (nativeOrdinaryRetainedPair D g L j β k.val k.property y) := by
  classical
  intro c s T a X C
  rw [← map_sum]
  have h (n : ℤ × ℤ) := nativeOrdinaryPair_mode_eq_histories D g L j n β hf y
  simp only [nativeKineticTestTwo, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply]
  rw [h (0,0), h (0,-1), h (-1,0), h (-1,-1)]

end TiltedIsing.Impl.Reference.Packet7R1
