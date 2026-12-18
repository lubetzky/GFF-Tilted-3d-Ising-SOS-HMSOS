-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardComplexRootedRead
public import TiltedIsing.Impl.RG.WardRootedRepresentation
public import TiltedIsing.Impl.RG.WardMixedFromRows
public import TiltedIsing.Impl.RG.WardTwoRootMaskedTuple
public import TiltedIsing.Impl.RG.WardTwoRootConnectedPrice
public import TiltedIsing.Impl.RG.WardTwoRootScalarTupleBound
import TiltedIsing.Impl.RG.WardRootedCoordinateMass
import all TiltedIsing.Impl.RG.WardRootedSelfContractionMass
import all TiltedIsing.Impl.RG.WardRootedDecomposition
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import Mathlib.Tactic
import TiltedIsing.Impl.Reference.ReceivingParity
import Mathlib.Analysis.Normed.Group.InfiniteSum
import TiltedIsing.Impl.RG.WardRootedCarryReadout
import all TiltedIsing.Impl.RG.WardNativeSelfContraction
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.RG.WardTwoRootSeriesBudget
import TiltedIsing.Impl.RG.WardRootedMask
import all TiltedIsing.Impl.RG.WardRootedUnaryMass
import TiltedIsing.Impl.Reference.NativeColumnCarry
import all TiltedIsing.Impl.Reference.C3WardShellComposition
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.PositionSourceLogReadout

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters TwoBlock

/-- Sum the positive mixed rows on the next receiving mask and bound
the scalar of the very same readout by its absolutely summed rows. -/
theorem complexRootedWardMixed_of_signed_rows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (hT : 0 < (packet7InitialRadius D / 2)*L) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (x y : Field D L) (p s : ℝ≥0∞) (hp : p < ⊤)
    {I : ℕ → Type} [∀ n, Countable (I n)] (U : (Σ n, I n) → RootedWardWord)
    (a : ℕ → Finset (Fin (4*irDim (packet7InitialRadius D) L)) → ℂ) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^(j+1))⁻¹
    let Q := nativeReceivingLowModeProjection c L j
    let b := basis (irDim c L)
    let Z (l : Σ n, I n) := rootedJetWord D L (U l).colors (U l).directions (U l).coefficient
    letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT⟩
    (∑' l, rootedJetMass T κ ρ R (U l).directions (U l).coefficient) ≤ p →
    (∀ n u, u.Nonempty → (∑' l : I n, b.coord u (Q (Z ⟨n,l⟩))) = a n u) →
    (∀ u, HasSum (fun n => a n u) (b.coord u (Q (complexWardRead D g L false j x y 0)))) →
    (∑' n, ‖a n ∅‖ₑ) ≤ s →
    RootedWardRepresented D L hT κ ρ (j+1) (complexWardAdvance D g L j x y 0) p ∧
      ‖scalarPart (complexWardRead D g L false j x y 0)‖ₑ ≤ s := by
  intro c T R Q b Z hMass hRow hRead hScalar
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let Y := complexWardRead D g L false j x y 0
  let Y' := complexWardAdvance D g L j x y 0
  have hOut : scalarPart Y' = 0 := by
    change scalarPart (Y - algebraMap ℂ (Field D L) (scalarPart Y)) = 0
    rw [map_sub, scalarPart_algebraMap, sub_self]
  have hS (z : Field D L) : scalarPart (Q z) = scalarPart z := by
    simpa only [Q, nativeReceivingLowModeProjection_eq] using
      (scalarPart_torus (m := irDim c L) (fun k => if blockMode k ∈ lowShellModes c L j then 1 else 0) z)
  have hOld (u : Finset (Fin (4*irDim c L))) :
      HasSum (fun l => b.coord u (Q (Z l))) (b.coord u (Q Y')) := by
    by_cases hu : u = ∅
    · subst u
      have hZ (l : Σ n, I n) : scalarPart (Z l) = 0 :=
        coord_rootedJetWord_eq_zero_of_degree_ne D L _ _ _ ∅
          (by simpa only [Finset.card_empty] using (U l).positive.ne)
      change HasSum (fun l => scalarPart (Q (Z l))) (scalarPart (Q Y'))
      simp only [hS, hZ, hOut, hasSum_zero]
    · have hTarget : b.coord u (Q Y') = b.coord u (Q Y) := by
        change b.coord u (Q (Y - algebraMap ℂ (Field D L) (scalarPart Y))) = _
        obtain ⟨v, _, hv⟩ := coord_receivingProjection c L j u
        change ∀ z : Field D L, b.coord u (Q z) = v * b.coord u z at hv
        rw [hv, hv, map_sub,
          coord_algebraMap_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hu), sub_zero]
      rw [hTarget]
      have hs := wardRootedProjected_summable D L j κ ρ R hκ hρ hR u U (hMass.trans_lt hp)
      exact wardHasSum_sigma_of_rows _ _ _ hs (fun n => hRow n u (Finset.nonempty_iff_ne_empty.mpr hu)) (hRead u)
  refine ⟨⟨hOut, (Σ n, I n), U, inferInstance, ?_, hMass⟩, ?_⟩
  · intro u
    let Q' := nativeReceivingLowModeProjection c L (j+1)
    obtain ⟨v, _, hv⟩ := coord_receivingProjection c L (j+1) u
    have hQ (z : Field D L) : b.coord u (Q' z) = v * b.coord u (Q z) := by
      rw [← nativeReceivingLowModeProjection_succ_apply c L (packet7Radius_pos D) j z]
      exact hv (Q z)
    change HasSum (fun l => b.coord u (Q' (Z l))) (b.coord u (Q' Y'))
    simpa only [hQ] using (hOld u).mul_left v
  · have h := hRead ∅
    change HasSum (fun n => a n ∅) (scalarPart (Q Y)) at h
    rw [hS] at h
    exact (h.enorm_le_of_bounded ENNReal.summable.hasSum (fun _ => le_rfl)).trans hScalar

/-- The mixed shell uses the actual native divisor and vacuum log.
Each signed tuple yields its positive outgoing rows and its scalar
cumulant. Their summed budgets control the two parts of the shell. -/
theorem complexRootedWardMixed_of_nativeSlotRows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (hT : 0 < (packet7InitialRadius D / 2)*L) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (x y : Field D L) (hx : parityMap _ x = x) (hy : parityMap _ y = y)
    (p s : ℝ≥0∞) (hp : p < ⊤) (hW : nativeReceivingVacuum D g L j ≠ 0)
    {I : (n : ℕ) → Fin (n+2) → Type}
    {K : (n : ℕ) → ((i : Fin (n+2)) → I n i) → Type}
    [∀ n, Countable (Σ k, K n k)]
    (rows : ∀ n i, I n i → Field D L)
    (U : (Σ n, Σ k, K n k) → RootedWardWord) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^(j+1))⁻¹
    let Q := nativeReceivingLowModeProjection c L j
    let b := basis (irDim c L)
    let P := packet7C3Parameters D
    let O := gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L)
    let C := nativeReceivingCovariance D g L j
    let ζ := (nativeDivisor D g j)⁻¹
    let X (n : ℕ) := Fin.cons (α := fun _ => Field D L) (rescaleEven ζ x)
      (Fin.cons (α := fun _ => Field D L) (rescaleEven ζ y) (fun _ : Fin n => O))
    let v (n : ℕ) (k : ∀ i, I n i) u := (n.factorial : ℂ)⁻¹ *
      b.coord u (Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (rows n i (k i)))))))
    let Z (l : Σ n, Σ k, K n k) := rootedJetWord D L (U l).colors (U l).directions (U l).coefficient
    letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT⟩
    scalarPart (substitute O) = 0 →
    Summable (fun k => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute O)) k‖) →
    (∀ n i u, Summable (fun k => ‖b.coord u (Q (rows n i k))‖)) →
    (∀ n i u, HasSum (fun k => b.coord u (Q (rows n i k))) (b.coord u (Q (X n i)))) →
    (∑' l, rootedJetMass T κ ρ R (U l).directions (U l).coefficient) ≤ p →
    (∀ n k u, u.Nonempty → (∑' l : K n k, b.coord u (Q (Z ⟨n,k,l⟩))) = v n k u) →
    (∑' n, ∑' k, ‖v n k ∅‖ₑ) ≤ s →
    RootedWardRepresented D L hT κ ρ (j+1) (complexWardAdvance D g L j x y 0) p ∧
      ‖scalarPart (complexWardRead D g L false j x y 0)‖ₑ ≤ s := by
  intro c T R Q b P O C ζ X v Z hO hLog hSumm hRows hMass hPos hScalar
  apply complexRootedWardMixed_of_signed_rows D g L j hT κ ρ hκ hρ x y p s hp
    (I := fun n => Σ k, K n k) U (fun n u => ∑' k, v n k u) hMass
  · intro n u hu
    as_aux_lemma =>
      have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
      let f (l : Σ k, K n k) := b.coord u (Q (Z ⟨n,l⟩))
      have h : Summable f :=
        (wardRootedProjected_summable D L j κ ρ R hκ hρ hR u U (hMass.trans_lt hp)).sigma_factor n
      change (∑' l, f l) = ∑' k, v n k u
      rw [h.tsum_sigma' (fun k => h.sigma_factor k)]
      exact tsum_congr (fun k => hPos n k u hu)
  · intro u
    as_aux_lemma =>
      have h := wardFreshCore_masked_hasSum_of_slotRows D g L j O (rescaleEven ζ x)
        (rescaleEven ζ y) I rows u hO (parityMap_split_nativeReceivingExponent D g L j)
        (parityMap_split_substitute_rescaleEven ζ hx) (parityMap_split_substitute_rescaleEven ζ hy)
        hW hLog hSumm hRows
      have hRead : freshCore C O (rescaleEven ζ x) (rescaleEven ζ y) = complexWardRead D g L false j x y 0 := by
        rw [freshCore_apply]
        simp only [complexWardRead, Bool.false_eq_true, ite_false, packet7C3WardAbsorbedWeight, map_zero]
        rfl
      change HasSum _ (b.coord u (Q (freshCore C O (rescaleEven ζ x) (rescaleEven ζ y)))) at h
      rw [hRead] at h
      refine h.congr_fun fun n => ?_
      exact tsum_mul_left
  · exact (ENNReal.tsum_le_tsum fun _ => enorm_tsum_le_tsum_enorm).trans hScalar

/-- Realize the native mixed shell by signed position rows with two
prescribed source addresses and Haar restoration on the ordinary slots. -/
theorem complexRootedWardMixed_of_positionRows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) (hL : 0 < L)
    (hT : 0 < (packet7InitialRadius D / 2)*L) [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (x y : Field D L) (hx : parityMap _ x = x) (hy : parityMap _ y = y)
    (p s : ℝ≥0∞) (hp : p < ⊤) (hW : nativeReceivingVacuum D g L j ≠ 0)
    {I : (n : ℕ) → Fin (n+2) → Type} [∀ n i, Countable (I n i)]
    (f src : ∀ n i, I n i → ℕ)
    (hf : ∀ n i l, Even (f n i l))
    (β : ∀ n i l, Fin (f n i l) → Bool × Bool)
    (dirs : ∀ n i l, Fin (f n i l) → List (Fin 2))
    (hDirs : ∀ n i l k, (dirs n i l k).length ≤ 2)
    (U : ∀ n i l, VectorMeasure (Slots (f n i l) (src n i l)) ℂ)
    [∀ n i l, IsFiniteMeasure (U n i l).variation]
    (keep : ∀ n (k : (i : Fin (n+2)) → I n i), Fin 2 → Σ i, Fin (src n i (k i))) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^(j+1))⁻¹
    let Q := nativeReceivingLowModeProjection c L j
    let b := basis (irDim c L)
    let P := packet7C3Parameters D
    let O := gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L)
    let C := nativeReceivingCovariance D g L j
    let ζ := (nativeDivisor D g j)⁻¹
    let scale (n : ℕ) (i : Fin (n+2)) : ℂ := if i.val < 2 then ζ else 1
    let X (n : ℕ) := Fin.cons (α := fun _ => Field D L) (rescaleEven ζ x)
      (Fin.cons (α := fun _ => Field D L) (rescaleEven ζ y) (fun _ : Fin n => O))
    let W (n : ℕ) (i : Fin (n+2)) (l : I n i) := rootedJetWord D L (β n i l) (dirs n i l)
      (if i.val < 2 then U n i l else referenceUV_restoreCoefficient T (U n i l))
    let rows n i l := rescaleEven (scale n i) (W n i l)
    let J (n : ℕ) (k : ∀ i, I n i) := NativePositionRetainedSubset
      (fun i => f n i (k i)) (fun i => β n i (k i))
    let ν (n : ℕ) (k : ∀ i, I n i) (l : J n k) :=
      wardTwoRootSubsetCoefficient D g j L l (fun i => dirs n i (k i))
        (keep n k) (fun i => U n i (k i)) (scale n)
    letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT⟩
    scalarPart (substitute O) = 0 →
    Summable (fun k => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute O)) k‖) →
    (∀ n i u, Summable (fun k => ‖b.coord u (Q (rows n i k))‖)) →
    (∀ n i u, HasSum (fun k => b.coord u (Q (rows n i k))) (b.coord u (Q (X n i)))) →
    (∀ n k l, IsFiniteMeasure (ν n k l).variation) →
    (∑' n, ∑' k, ∑' l : J n k,
      rootedJetMass T κ ρ R (l.directions (fun i => dirs n i (k i))) (ν n k l)) ≤ p →
    (∑' n, ∑' k : (i : Fin (n+2)) → I n i,
      ‖((n.factorial : ℂ)⁻¹ * ∏ i, (scale n i)^(f n i (k i)/2)) *
        scalarPart (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun i => splitAlg (substitute (W n i (k i))))))‖ₑ) ≤ s →
    RootedWardRepresented D L hT κ ρ (j+1) (complexWardAdvance D g L j x y 0) p ∧
      ‖scalarPart (complexWardRead D g L false j x y 0)‖ₑ ≤ s := by
  classical
  intro c T R Q b P O C ζ scale X W rows J ν hO hLog hs hRows hFin hMass hScalar
  let V (l : Σ n, Σ k, J n k) : RootedWardWord :=
    ⟨l.2.2.degree, 2, l.2.2.degree_pos, l.2.2.degree_even, by norm_num, l.2.2.colors,
      l.2.2.directions (fun i => dirs l.1 i (l.2.1 i)), (fun i => by
        let a := l.2.2.pick (.inr (.inr i))
        exact hDirs l.1 a.1 (l.2.1 a.1) a.2), ν l.1 l.2.1 l.2.2, hFin l.1 l.2.1 l.2.2⟩
  haveI (n : ℕ) : Countable (Σ k, J n k) := by dsimp only [J]; infer_instance
  refine complexRootedWardMixed_of_nativeSlotRows D g L j hT κ ρ hκ hρ x y hx hy p s hp hW
    (K := J) rows V hO hLog hs hRows ?_ ?_ ?_
  · rw [ENNReal.tsum_sigma']
    exact (ENNReal.tsum_le_tsum fun n => by rw [ENNReal.tsum_sigma']).trans hMass
  · intro n k u hu
    let coord := b.coord u
    let z (l : J n k) := rootedJetWord D L l.colors (l.directions (fun i => dirs n i (k i))) (ν n k l)
    let val := (n.factorial : ℂ)⁻¹ * coord (Q (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal C) (fun i => splitAlg (substitute (rows n i (k i)))))))
    change (∑' l : J n k, coord (Q (z l))) = val
    have h : (∑ l : J n k, coord (Q (z l))) = val :=
      wardTwoRootTuple_coord_masked_rescale D g j hL
        (n := n) (m := 2) (f := fun i => f n i (k i)) (src := fun i => src n i (k i))
        (fun i => hf n i (k i)) (fun i => β n i (k i)) (fun i => dirs n i (k i))
        (keep n k) (fun i => U n i (k i)) (scale n) u hu.ne_empty
    rw [tsum_fintype]
    exact h
  · refine (ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun k => ?_).trans hScalar
    as_aux_lemma =>
      have hQ (z : Field D L) : scalarPart (Q z) = scalarPart z := by
        simpa only [Q, nativeReceivingLowModeProjection_eq] using
          (scalarPart_torus (m := irDim c L) (fun i => if blockMode i ∈ lowShellModes c L j then 1 else 0) z)
      let F := centeredCumulantTest (Matrix.diagonal C) (n := n+2) scalarPart
      let price (i : Fin (n+2)) := scale n i ^ (f n i (k i)/2)
      have hScale (i : Fin (n+2)) : rows n i (k i) = price i • W n i (k i) := by
        let V := if i.val < 2 then U n i (k i) else referenceUV_restoreCoefficient T (U n i (k i))
        haveI : IsFiniteMeasure V.variation := by
          by_cases hi : i.val < 2
          · simpa only [V, hi, ite_true] using (inferInstance : IsFiniteMeasure (U n i (k i)).variation)
          · simpa only [V, hi, ite_false] using
              isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U n i (k i)))
        change rescaleEven (scale n i) (rootedJetWord D L (β n i (k i)) (dirs n i (k i)) V) =
          price i • rootedJetWord D L (β n i (k i)) (dirs n i (k i)) V
        rw [rootedJetWord_rescaleEven, rootedJetWord_complex_smul]
      change ‖(n.factorial : ℂ)⁻¹ * scalarPart (Q (phiEmbed (gaussianCovarianceJointCumulant
        (Matrix.diagonal C) (fun i => splitAlg (substitute (rows n i (k i)))))))‖ₑ ≤ _
      rw [hQ]
      simp_rw [hScale]
      have hF := F.map_smul_univ price (fun i => W n i (k i))
      simp only [F, centeredCumulantTest_apply, smul_eq_mul] at hF
      rw [hF, ← mul_assoc]

/-- At an active native shell, the fresh merger's positive field and
scalar emission both cost the product of the two rooted input masses,
with constants uniform in the chart member, depth, and period. -/
theorem selectedWardComplexMixed_bounded_of_ordinaryRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        let ζ := (nativeDivisor D g j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/201 →
        ∀ L : ℝ, 1 ≤ R*L →
        let T := c/2*L
        ∀ (hT : 0 < T) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
          (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 < ρ →
        let A := (99/100)*ρ
        ρ*Real.sqrt (1/2) + 4*Real.sqrt Γ ≤ A →
        ∀ {I : Type} [Countable I] (f : I → ℕ) (hf : ∀ l, Even (f l))
          (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2)),
          (∀ l k, (dirs l k).length ≤ 2) →
        ∀ (U : ∀ l, VectorMeasure (Slots (f l) 0) ℂ) [∀ l, IsFiniteMeasure (U l).variation],
        let C := nativeReceivingCovariance D g L j
        let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian (g : ℂ)
        let O := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
        let Q := nativeReceivingLowModeProjection c L j
        let Y l := rootedJetWord D L (β l) (dirs l) (referenceUV_restoreCoefficient T (U l))
        let e l := ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) * R^(ordinaryJetOrder (dirs l)) / R^2) *
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(U l).variation
        ENNReal.ofReal θ * (∑' l, e l) ≤ 1/2 →
        scalarPart (substitute O) = 0 → nativeReceivingVacuum D g L j ≠ 0 →
        Summable (fun k => ‖firstSourceOrdinaryLogCoefficient
          (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute O)) k‖) →
        (∀ u, Summable (fun l => ‖(basis _).coord u (Q (Y l))‖)) →
        (∀ u, HasSum (fun l => (basis _).coord u (Q (Y l))) ((basis _).coord u (Q O))) →
        ∀ x y a b, a < ⊤ → b < ⊤ →
          RootedWardRepresented D L hT κ ρ j x a → RootedWardRepresented D L hT κ ρ j y b →
          let B := 4 * ENNReal.ofReal θ * a * b
          RootedWardRepresented D L hT κ ρ (j+1) (complexWardAdvance D g L j x y 0) B ∧
            ‖scalarPart (complexWardRead D g L false j x y 0)‖ₑ ≤ B := by
  classical
  obtain ⟨θp, Γp, κp, hθp, hΓp, hκp, hPos⟩ := selectedWardTwoRootConnectedTuple_geometricMass P
  obtain ⟨θs, Γs, κs, hθs, _, hκs, hScalar⟩ := selectedWardTwoRootScalarCumulantTuple_geometricMass P
  let θ := max θp θs
  let Γ := max Γp Γs
  refine ⟨θ, Γ, min κp κs, hθp.trans_le (le_max_left _ _), hΓp.trans (le_max_left _ _),
    lt_min hκp hκs, ?_⟩
  intro i g j D c R ζ hz L hrL T hT _ _ _ κ ρ hκ hcap hρ A hReserve
    I _ f hf β dirs hDirs U _ C V O Q Y e hE hO hW hLog hYs hY x y a b ha hb hx hy B
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hL := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  have hζ := nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz
  have hz' : ‖nativeStepRatio D g j‖ ≤ 1/2 := hz.trans (by norm_num)
  have hReserveP : ρ*Real.sqrt (1/2) + 4*Real.sqrt Γp ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γp Γs)) (by norm_num))).trans hReserve
  have hReserveS : 4*Real.sqrt Γs ≤ A :=
    ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γp Γs)) (by norm_num)).trans
      (le_add_of_nonneg_left (by positivity))).trans hReserve
  have hq (z : Field D L) : Q (Q z) = Q z := receivingMask_idempotent c L j z
  obtain ⟨hxQ, hxEven⟩ := rootedWardRepresented_mask_even D L hT κ ρ j x a hx
  obtain ⟨hyQ, hyEven⟩ := rootedWardRepresented_mask_even D L hT κ ρ j y b hy
  obtain ⟨_, H, S, hH, hX, hS⟩ := hx
  obtain ⟨_, K, Z, hK, hY', hZ⟩ := hy
  letI : Countable H := hH
  letI : Countable K := hK
  have hScale (u : Finset (Fin (4*irDim c L))) (z : Field D L) :
      (basis _).coord u (Q (rescaleEven ζ z)) = ζ^(u.card/2) * (basis _).coord u (Q z) := by
    rw [show Q (rescaleEven ζ z) = rescaleEven ζ (Q z) from torus_rescale _ _ _, coord_rescaleEven']
  let J := H ⊕ K ⊕ I
  let F : J → ℕ := Sum.elim (fun l => (S l).fields) (Sum.elim (fun l => (Z l).fields) f)
  let m : J → ℕ := Sum.elim (fun l => (S l).sources) (Sum.elim (fun l => (Z l).sources) (fun _ => 0))
  let χ : ∀ l, Fin (F l) → Bool × Bool := fun l =>
    Sum.casesOn (motive := fun l => Fin (F l) → Bool × Bool) l (fun l => (S l).colors)
      (fun l => Sum.casesOn (motive := fun l => Fin (F (.inr l)) → Bool × Bool)
        l (fun l => (Z l).colors) β)
  let ds : ∀ l, Fin (F l) → List (Fin 2) := fun l =>
    Sum.casesOn (motive := fun l => Fin (F l) → List (Fin 2)) l (fun l => (S l).directions)
      (fun l => Sum.casesOn (motive := fun l => Fin (F (.inr l)) → List (Fin 2))
        l (fun l => (Z l).directions) dirs)
  let μ : ∀ l, VectorMeasure (Slots (F l) (m l)) ℂ := fun l =>
    Sum.casesOn (motive := fun l => VectorMeasure (Slots (F l) (m l)) ℂ) l (fun l => (S l).coefficient)
      (fun l => Sum.casesOn (motive := fun l => VectorMeasure (Slots (F (.inr l)) (m (.inr l))) ℂ)
        l (fun l => (Z l).coefficient) U)
  have hF (l : J) : Even (F l) := by
    rcases l with l | (l | l)
    · exact (S l).even
    · exact (Z l).even
    · exact hf l
  have hDs (l : J) (k : Fin (F l)) : (ds l k).length ≤ 2 := by
    rcases l with l | (l | l)
    · exact (S l).directions_le k
    · exact (Z l).directions_le k
    · exact hDirs l k
  haveI (l : J) : IsFiniteMeasure (μ l).variation := by
    rcases l with l | (l | l)
    · exact (S l).finite_variation
    · exact (Z l).finite_variation
    · exact inferInstanceAs (IsFiniteMeasure (U l).variation)
  let I' (n : ℕ) : Fin (n+2) → Type :=
    Fin.cons (α := fun _ => Type) H (Fin.cons (α := fun _ => Type) K (fun _ : Fin n => I))
  let v (n : ℕ) (l : Fin (n+2)) : I' n l → J :=
    Fin.cases (motive := fun l => I' n l → J) Sum.inl
      (Fin.cases (motive := fun l => I' n l.succ → J) (fun k => .inr (.inl k)) (fun _ k => .inr (.inr k))) l
  haveI (n : ℕ) (l : Fin (n+2)) : Countable (I' n l) :=
    Fin.cases (motive := fun l => Countable (I' n l)) hH
      (Fin.cases (motive := fun l => Countable (I' n l.succ)) hK (fun _ => inferInstanceAs (Countable I))) l
  let keep (n : ℕ) (p : ∀ l, I' n l) : Fin 2 → Σ l, Fin (m (v n l (p l))) :=
    ![⟨0, ⟨0,(S (p 0)).hasSource⟩⟩, ⟨1, ⟨0,(Z (p 1)).hasSource⟩⟩]
  let price (l : J) :=
    ENNReal.ofReal (A^(F l) * (Real.sqrt R)^(F l) * R^(ordinaryJetOrder (ds l))) *
      (‖ζ^(F l / 2)‖ₑ * ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(μ l).variation)
  have hPrice (l : J) : price l ≤ rootedJetMass T κ ρ R (ds l) (μ l) := by
    unfold price rootedJetMass
    rw [← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    calc
      _ = (‖ζ^(F l/2)‖ * A^(F l)) * ((Real.sqrt R)^(F l) * R^(ordinaryJetOrder (ds l))) := by ring
      _ ≤ _ := by
        rw [mul_pow ρ, mul_assoc (ρ^(F l))]
        exact mul_le_mul_of_nonneg_right (rootedUnary_degreeReserve ζ hζ ρ hρ (hF l)) (by positivity)
  let B₁ := fun h : H => price (.inl h)
  let B₂ := fun k : K => price (.inr (.inl k))
  have hB₁ : (∑' h, B₁ h) ≤ a := (ENNReal.tsum_le_tsum fun h => hPrice (.inl h)).trans hS
  have hB₂ : (∑' k, B₂ k) ≤ b := (ENNReal.tsum_le_tsum fun k => hPrice (.inr (.inl k))).trans hZ
  let pack (n : ℕ) : H × K × (Fin n → I) ≃ (∀ l, I' n l) :=
    ((Equiv.refl H).prodCongr (Fin.consEquiv (fun l => I' n l.succ))).trans (Fin.consEquiv (I' n))
  have hBudget (mass : ∀ n, (∀ l, I' n l) → ℝ≥0∞)
      (hm : ∀ n (p : ∀ l, I' n l), mass n p ≤
        (n+1 : ℝ≥0∞) * ENNReal.ofReal θ^(n+1) *
          (B₁ (p 0) * B₂ (p 1) * ∏ l : Fin n, e (p l.succ.succ))) :
      (∑' n, ∑' p, mass n p) ≤ B := by
    have h := wardTwoRoot_seriesMass_le_of_tupleRows e B₁ B₂ (ENNReal.ofReal θ) hE
      (fun n h k p => mass n (pack n (h,k,p)))
      (fun n h k p => by
        have hBound := hm n (pack n (h,k,p))
        change mass n (pack n (h,k,p)) ≤ (n+1 : ℝ≥0∞) * ENNReal.ofReal θ^(n+1) *
          (B₁ h * B₂ k * ∏ l : Fin n, e (p l)) at hBound
        simpa only [mul_assoc] using hBound)
    refine le_trans ?_ (h.trans (mul_le_mul' (mul_le_mul' le_rfl hB₁) hB₂))
    apply ENNReal.tsum_le_tsum
    intro n
    rw [← (pack n).tsum_eq (mass n), ENNReal.tsum_prod']
    exact le_of_eq (tsum_congr fun _ => ENNReal.tsum_prod')
  have hB : B < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) ha) hb
  have hAssembled : RootedWardRepresented D L hT κ ρ (j+1) (complexWardAdvance D g L j (Q x) (Q y) 0) B ∧
      ‖scalarPart (complexWardRead D g L false j (Q x) (Q y) 0)‖ₑ ≤ B := by
    refine complexRootedWardMixed_of_positionRows D g L j hL hT κ ρ hκ hρ
      (Q x) (Q y) hxEven hyEven B B hB hW (I := I') (fun n l k => F (v n l k))
      (fun n l k => m (v n l k)) (fun n l k => hF (v n l k)) (fun n l k => χ (v n l k))
      (fun n l k => ds (v n l k)) (fun n l k => hDs (v n l k)) (fun n l k => μ (v n l k))
      keep hO hLog
      (fun n l u => ?_) (fun n l u => ?_) (fun n p l => ?_) ?_ ?_
    · revert l
      refine Fin.cases ?_ (Fin.cases ?_ (fun l => ?_))
      · simp only [Fin.val_zero, show (0 : ℕ) < 2 by norm_num, ite_true]
        change Summable (fun k : H => ‖(basis _).coord u (Q (rescaleEven ζ
          (rootedJetWord D L (S k).colors (S k).directions (S k).coefficient)))‖)
        refine ((wardRootedProjected_summable D L j κ ρ R hκ hρ hR u S
          (hS.trans_lt ha)).norm.mul_left ‖ζ^(u.card/2)‖).congr fun k => ?_
        exact ((congrArg norm (hScale u (rootedJetWord D L (S k).colors (S k).directions
          (S k).coefficient))).trans (norm_mul _ _)).symm
      · simp only [Fin.val_succ, Fin.val_zero, show (0 : ℕ)+1 < 2 by norm_num, ite_true]
        change Summable (fun k : K => ‖(basis _).coord u (Q (rescaleEven ζ
          (rootedJetWord D L (Z k).colors (Z k).directions (Z k).coefficient)))‖)
        refine ((wardRootedProjected_summable D L j κ ρ R hκ hρ hR u Z
          (hZ.trans_lt hb)).norm.mul_left ‖ζ^(u.card/2)‖).congr fun k => ?_
        exact ((congrArg norm (hScale u (rootedJetWord D L (Z k).colors (Z k).directions
          (Z k).coefficient))).trans (norm_mul _ _)).symm
      · have hl : ¬ l.succ.succ.val < 2 := by simp only [Fin.val_succ]; omega
        change Summable (fun k : I => ‖(basis _).coord u (Q (rescaleEven
          (if l.succ.succ.val < 2 then ζ else 1)
          (rootedJetWord D L (β k) (dirs k)
            (if l.succ.succ.val < 2 then U k else referenceUV_restoreCoefficient T (U k)))))‖)
        simpa only [hl, ite_false, ward_rescaleEven_one, LinearMap.id_apply] using hYs u
    · revert l
      refine Fin.cases ?_ (Fin.cases ?_ (fun l => ?_))
      · simp only [Fin.val_zero, show (0 : ℕ) < 2 by norm_num, ite_true]
        change HasSum (fun k : H => (basis _).coord u (Q (rescaleEven ζ
          (rootedJetWord D L (S k).colors (S k).directions (S k).coefficient))))
          ((basis _).coord u (Q (rescaleEven ζ (Q x))))
        rw [hScale u (Q x), hq x]
        exact ((hX u).mul_left (ζ^(u.card/2))).congr_fun fun k =>
          hScale u (rootedJetWord D L (S k).colors (S k).directions (S k).coefficient)
      · simp only [Fin.val_succ, Fin.val_zero, show (0 : ℕ)+1 < 2 by norm_num, ite_true]
        change HasSum (fun k : K => (basis _).coord u (Q (rescaleEven ζ
          (rootedJetWord D L (Z k).colors (Z k).directions (Z k).coefficient))))
          ((basis _).coord u (Q (rescaleEven ζ (Q y))))
        rw [hScale u (Q y), hq y]
        exact ((hY' u).mul_left (ζ^(u.card/2))).congr_fun fun k =>
          hScale u (rootedJetWord D L (Z k).colors (Z k).directions (Z k).coefficient)
      · have hl : ¬ l.succ.succ.val < 2 := by simp only [Fin.val_succ]; omega
        change HasSum (fun k : I => (basis _).coord u (Q (rescaleEven
          (if l.succ.succ.val < 2 then ζ else 1)
          (rootedJetWord D L (β k) (dirs k)
            (if l.succ.succ.val < 2 then U k else referenceUV_restoreCoefficient T (U k))))))
          ((basis _).coord u (Q O))
        simpa only [hl, ite_false, ward_rescaleEven_one, LinearMap.id_apply] using hY u
    · exact (hPos i g j hz' L hrL κ hκ (hcap.trans (min_le_left _ _))
        (fun l => χ (v n l (p l))) (fun l => ds (v n l (p l))) (fun l => hDs (v n l (p l)))
        (keep n p) (fun l => if l.val < 2 then ζ else 1) ρ A hρ.le hReserveP (fun l => μ (v n l (p l)))).1 l
    · apply hBudget
      intro n p
      have h := (hPos i g j hz' L hrL κ hκ (hcap.trans (min_le_left _ _))
        (fun l => χ (v n l (p l))) (fun l => ds (v n l (p l))) (fun l => hDs (v n l (p l)))
        (keep n p) (fun l => if l.val < 2 then ζ else 1) ρ A hρ.le hReserveP (fun l => μ (v n l (p l)))).2
      have hR' : ((2 : ℝ)^(j+1))⁻¹ = R/2 := by dsimp only [R]; rw [pow_succ, mul_inv]; ring
      simp only [hR']
      refine h.trans (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)) ?_)
      apply mul_le_mul' le_rfl
      exact Finset.prod_le_prod (fun l _ => by
        have h : ¬ l.succ.succ.val < 2 := by simp only [Fin.val_succ]; omega
        simp only [h, ite_false, one_pow, enorm_one, one_mul] <;> exact le_rfl)
    · apply hBudget
      intro n p
      have h := hScalar i g j hz' L hrL κ hκ (hcap.trans (min_le_right _ _)) (keep n p)
        (fun l => hF (v n l (p l))) (fun l => χ (v n l (p l))) (fun l => ds (v n l (p l)))
        (fun l => hDs (v n l (p l))) (fun l => μ (v n l (p l))) (fun l => if l.val < 2 then ζ else 1) A hReserveS
      refine h.trans (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)) ?_)
      apply mul_le_mul' le_rfl
      exact Finset.prod_le_prod (fun l _ => by
        have h : ¬ l.succ.succ.val < 2 := by simp only [Fin.val_succ]; omega
        simp only [h, ite_false, one_pow, enorm_one, one_mul] <;> exact le_rfl)
  obtain ⟨hRep, hRead⟩ := hAssembled
  have hX' := (complexWardAdvance_eq_of_receivingMask D g L j x y 0 (Q x) (Q y) 0
    (hq x).symm (hq y).symm rfl)
  refine ⟨rootedWardRepresented_congr_mask D L hT κ ρ (j+1) _ _ B hRep ?_ hX'.2.symm, ?_⟩
  · simp only [complexWardAdvance, map_sub, scalarPart_algebraMap, sub_self]
  · rw [hX'.1]
    exact hRead

end TiltedIsing.Impl.RG.Weak51.WardMerger
