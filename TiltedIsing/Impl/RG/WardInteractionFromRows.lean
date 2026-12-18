-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedInteractionAssembly
public import TiltedIsing.Impl.RG.WardAbsoluteConnectedSeries
public import TiltedIsing.Impl.RG.WardMaskedTupleReadout
import TiltedIsing.Impl.Reference.NativeTransferRepresentation
import all TiltedIsing.Impl.Reference.PositionSourceLogReadout
import TiltedIsing.Impl.Reference.PositionSubsetReadout
import TiltedIsing.Impl.Reference.PositionSubsetHistoryReadout
import all TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.RG.WardRootedSelfContractionMass
import all TiltedIsing.Impl.RG.WardNativeSelfContraction
import all TiltedIsing.Impl.RG.WardRootedUnaryMass
import all TiltedIsing.Impl.RG.WardRootedDecomposition
import Mathlib.Tactic

public section

open MeasureTheory PowerSeries
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open GMT20Parameters Packet7R1 TwoBlock

private theorem wardInteractionBudget_sigma {H I : Type}
    {K : (n : ℕ) → (H × (Fin (n+1) → I)) → Type}
    (w : ∀ n p, K n p → ℝ≥0∞) :
    (∑' l : Σ n, Σ p, K n p, w l.1 l.2.1 l.2.2) =
      ∑' n, ∑' h, ∑' p, ∑' k : K n (h,p), w n (h,p) k := by
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  rw [ENNReal.tsum_sigma']
  exact ENNReal.tsum_prod'

private theorem wardInteraction_finiteVariation {f m : ℕ} (hf : 0 < f)
    (T κ ρ R : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R) [Fact (0 < R*T)]
    (ds : Fin f → List (Fin 2)) (U : VectorMeasure (Slots f m) ℂ)
    (hMass : rootedJetMass T κ ρ R ds U < ⊤) :
    IsFiniteMeasure U.variation := by
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨Sum.inl ⟨0, hf⟩⟩
  have hWeight : U.variation Set.univ ≤
      ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂U.variation := by
    simpa only [lintegral_one] using lintegral_mono (μ := U.variation)
      (fun y => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ (fun k => R • y k))
  constructor
  apply hWeight.trans_lt
  change ENNReal.ofReal ((ρ * Real.sqrt R)^f * R^(ordinaryJetOrder ds)) * _ < ⊤ at hMass
  have hFactor : ENNReal.ofReal ((ρ * Real.sqrt R)^f * R^(ordinaryJetOrder ds)) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  by_contra! h
  rw [top_le_iff.mp h] at hMass
  exact (not_lt_of_ge (by rw [ENNReal.mul_top hFactor] : ⊤ ≤
    ENNReal.ofReal ((ρ * Real.sqrt R)^f * R^(ordinaryJetOrder ds)) * ⊤)) hMass

private theorem wardInteraction_tupleRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ l, Even (f l))
    (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (keep : Fin m → Σ l, Fin (src l)) (U : ∀ l, VectorMeasure (Slots (f l) (src l)) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] (ζ : ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) (hu : u.Nonempty)
    (Z : Field D L) (Y : Fin r → Field D L)
    (hZ : rootedJetWord D L (β 0) (dirs 0) (U 0) = Z)
    (hY : (fun l : Fin r => rootedJetWord D L (β l.succ) (dirs l.succ)
      (referenceUV_restoreCoefficient ((packet7InitialRadius D/2)*L) (U l.succ))) = Y) :
    let Q := nativeReceivingLowModeProjection (packet7InitialRadius D) L j
    let read := ((basis _).coord u).comp Q.toLinearMap
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let scale : Fin (r+1) → ℂ := Fin.cases ζ (fun _ => 1)
    let row (K : NativePositionRetainedSubset f β) :=
      K.coefficient (wardAbsoluteShellGeometry D g j L) 0 dirs keep U scale 1
    (∑' k : NativePositionRetainedSubset f β,
      read (rootedJetWord D L k.colors (k.directions dirs) (row k))) =
        (r.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant C
          (fun l => splitAlg (substitute (Fin.cons (α := fun _ => Field D L) (rescaleEven ζ Z) Y l))))) := by
  intro Q read C scale row
  rw [tsum_fintype]
  have h := wardAbsoluteTuple_coord_masked D g j hL hf β dirs keep U ζ u hu.ne_empty
  dsimp only at h
  rw [hZ, hY] at h
  exact h

private theorem wardInteraction_of_labelledRows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (hT : 0 < (packet7InitialRadius D/2)*L) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (x : Field D L) (hEven : parityMap _ x = x) (a : ℝ≥0∞) (ha : a < ⊤)
    (hW : nativeReceivingVacuum D g L j ≠ 0)
    {H I : Type} {K : (n : ℕ) → H × (Fin (n+1) → I) → Type}
    [∀ n, Countable (Σ p, K n p)]
    (out : (Σ n, Σ p, K n p) → RootedWardWord)
    (Y : I → Field D L) (Z : H → Field D L) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^(j+1))⁻¹
    let ζ := (nativeDivisor D g j)⁻¹
    let Q := nativeReceivingLowModeProjection c L j
    let P := packet7C3Parameters D
    let O := gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L)
    let S := markedStepLogSeries (partialWick (nativeReceivingCovariance D g L j))
      (substitute O) (substitute (rescaleEven ζ x))
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let b := basis (irDim c L)
    let word n p k := rootedJetWord D L
      (out ⟨n,p,k⟩).colors (out ⟨n,p,k⟩).directions (out ⟨n,p,k⟩).coefficient
    letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT⟩
    scalarPart (substitute O) = 0 →
    (∑' l, rootedJetMass T κ ρ R (out l).directions (out l).coefficient) ≤ a →
    Summable (fun n : ℕ => ‖scalarPart (coeff (n+1) S)‖) →
    (∀ u, Summable (fun l => ‖b.coord u (Q (Y l))‖)) →
    (∀ u, HasSum (fun l => b.coord u (Q (Y l))) (b.coord u (Q O))) →
    (∀ u, Summable (fun h => ‖b.coord u (Q (Z h))‖)) →
    (∀ u, HasSum (fun h => b.coord u (Q (Z h))) (b.coord u (Q x))) →
    (∀ n u, u.Nonempty → ∀ p : H × (Fin (n+1) → I),
      (∑' k : K n p, b.coord u (Q (word n p k))) =
        ((n+1).factorial : ℂ)⁻¹ * b.coord u (Q (phiEmbed (gaussianCovarianceJointCumulant C
          (fun l => splitAlg (substitute (Fin.cons (α := fun _ => Field D L)
            (rescaleEven ζ (Z p.1)) (Y ∘ p.2) l))))))) →
    RootedWardRepresented D L hT κ ρ (j+1) (nativeInteractionInsertion D g L j x) a := by
  intro c T R ζ Q P O S C b word hO hMass hScalar hYs hY hZs hZ hFiber
  have hR : 0 < R := by dsimp only [R]; positivity
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  apply rootedWardRepresented_interaction_of_coefficients D g L j hT κ ρ hκ hρ x a ha hW
    out hO hMass hScalar
  intro n u hu
  let read := (b.coord u).comp Q.toLinearMap
  have hRead (z : Field D L) : read (Q z) = read z := by
    change b.coord u (Q (Q z)) = b.coord u (Q z)
    exact congrArg (fun y => b.coord u y) (receivingMask_idempotent c L j z)
  let value (p : H × (Fin (n+1) → I)) := ((n+1).factorial : ℂ)⁻¹ *
    read (phiEmbed (gaussianCovarianceJointCumulant C (fun l => splitAlg (substitute
      (Fin.cons (α := fun _ => Field D L) (rescaleEven ζ (Z p.1)) (Y ∘ p.2) l)))))
  let z := read (coeff (n+1) S)
  have hTarget := nativeMarkedOrder_hasSum_of_maskedRows_of_even D g L j (n+1) x hEven
    Y Z hYs hY hZs hZ read hRead
  change HasSum value z at hTarget
  have hSumm := wardRootedProjected_summable D L j κ ρ R hκ hρ hR u out
    (hMass.trans_lt ha)
  have hSumRow := hSumm.sigma_factor n
  dsimp only [read, word, LinearMap.comp_apply]
  have hFiber' := hFiber n u hu
  dsimp only [word] at hFiber'
  exact wardHasSum_sigma_of_rows _ value z hSumRow hFiber' hTarget

private theorem wardInteraction_packRows
    (D : AdaptedInfraredCutoffData) (L : ℝ) (T κ ρ R : ℝ)
    [Fact (0 < R*T)] (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (a : ℝ≥0∞) (ha : a < ⊤) {I : Type} (f m : I → ℕ)
    (hf : ∀ l, 0 < f l) (he : ∀ l, Even (f l)) (hm : ∀ l, 0 < m l)
    (β : ∀ l, Fin (f l) → Bool × Bool) (ds : ∀ l, Fin (f l) → List (Fin 2))
    (hds : ∀ l k, (ds l k).length ≤ 2) (U : ∀ l, VectorMeasure (Slots (f l) (m l)) ℂ)
    (hMass : (∑' l, rootedJetMass T κ ρ R (ds l) (U l)) ≤ a) :
    ∃ out : I → RootedWardWord,
      (∑' l, rootedJetMass T κ ρ R (out l).directions (out l).coefficient) ≤ a ∧
      ∀ l, rootedJetWord D L (out l).colors (out l).directions (out l).coefficient =
        rootedJetWord D L (β l) (ds l) (U l) := by
  let out (l : I) : RootedWardWord :=
    ⟨f l, m l, hf l, he l, hm l, β l, ds l, hds l, U l,
      wardInteraction_finiteVariation (hf l) T κ ρ R hκ hρ hR (ds l) (U l)
        ((ENNReal.le_tsum l).trans_lt (hMass.trans_lt ha))⟩
  exact ⟨out, hMass, fun _ => rfl⟩

section
attribute [local irreducible] irDim

private theorem wardInteraction_of_tupleMass
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    (hT : 0 < (packet7InitialRadius D/2)*L) [Fact (0 < (packet7InitialRadius D/2)*L)]
    (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (x : Field D L) (hEven : parityMap _ x = x) (a : ℝ≥0∞) (ha : a < ⊤)
    (hW : nativeReceivingVacuum D g L j ≠ 0)
    {J H I : Type} [Countable H] [Countable I] (head : H → J) (child : I → J)
    (f src : J → ℕ) (β : ∀ l, Fin (f l) → Bool × Bool)
    (ds : ∀ l, Fin (f l) → List (Fin 2)) (hDs : ∀ l k, (ds l k).length ≤ 2)
    (U : ∀ l, VectorMeasure (Slots (f l) (src l)) ℂ) [∀ l, IsFiniteMeasure (U l).variation]
    (hf : ∀ l, Even (f l)) (hSource : ∀ h, 0 < src (head h)) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let ζ := (nativeDivisor D g j)⁻¹
    let Q := nativeReceivingLowModeProjection c L j
    let P := packet7C3Parameters D
    let O := gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L)
    let S := markedStepLogSeries (partialWick (nativeReceivingCovariance D g L j))
      (substitute O) (substitute (rescaleEven ζ x))
    let Y l := rootedJetWord D L (β (child l)) (ds (child l)) (referenceUV_restoreCoefficient T (U (child l)))
    let Z h := rootedJetWord D L (β (head h)) (ds (head h)) (U (head h))
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos (inv_pos.mpr (pow_pos zero_lt_two _))) hT⟩
    scalarPart (substitute O) = 0 →
    Summable (fun n : ℕ => ‖scalarPart (coeff (n+1) S)‖) →
    (∀ u, Summable (fun l => ‖(basis _).coord u (Q (Y l))‖)) →
    (∀ u, HasSum (fun l => (basis _).coord u (Q (Y l))) ((basis _).coord u (Q O))) →
    (∀ u, Summable (fun h => ‖(basis _).coord u (Q (Z h))‖)) →
    (∀ u, HasSum (fun h => (basis _).coord u (Q (Z h))) ((basis _).coord u (Q x))) →
    (∑' n : ℕ, ∑' h : H, ∑' p : Fin (n+1) → I,
      let v : Fin (n+2) → J := Fin.cases (head h) (child ∘ p)
      let scale : Fin (n+2) → ℂ := Fin.cases ζ (fun _ => 1)
      ∑' K : NativePositionRetainedSubset (f ∘ v) (fun l => β (v l)),
        rootedJetMass T κ ρ (R/2) (K.directions (fun l => ds (v l)))
          (K.coefficient (wardAbsoluteShellGeometry D g j L) 0 (fun l => ds (v l))
            (fun k : Fin (src (head h)) => ⟨0,k⟩) (fun l => U (v l)) scale 1)) ≤ a →
    RootedWardRepresented D L hT κ ρ (j+1) (nativeInteractionInsertion D g L j x) a := by
  intro c T R ζ Q P O S Y Z hO hScalar hYs hY hZs hZ hRows
  let R' := ((2 : ℝ)^(j+1))⁻¹
  have hR' : R' = R/2 := by dsimp only [R', R]; rw [pow_succ, mul_inv]; ring
  have hr : 0 < R' := by dsimp only [R']; positivity
  let : Fact (0 < R'*T) := ⟨mul_pos hr hT⟩
  let Tuples := fun n : ℕ => H × (Fin (n+1) → I)
  let v (n : ℕ) (p : Tuples n) : Fin (n+2) → J := Fin.cases (head p.1) (child ∘ p.2)
  let K (n : ℕ) (p : Tuples n) := NativePositionRetainedSubset (f ∘ v n p) (fun l => β (v n p l))
  let row (n : ℕ) (p : Tuples n) (k : K n p) :=
    k.coefficient (wardAbsoluteShellGeometry D g j L) 0 (fun l => ds (v n p l))
      (fun l : Fin (src (head p.1)) => ⟨0,l⟩) (fun l => U (v n p l))
      (Fin.cases ζ (fun _ => 1)) 1
  let w (n : ℕ) (p : Tuples n) (k : K n p) :=
    rootedJetMass T κ ρ R' (k.directions (fun l => ds (v n p l))) (row n p k)
  have hBudget : (∑' l : Σ n, Σ p, K n p, w l.1 l.2.1 l.2.2) ≤ a := by
    rw [wardInteractionBudget_sigma w]
    simpa only [w, hR'] using hRows
  obtain ⟨out, hOutBudget, hOutRead⟩ :=
    wardInteraction_packRows D L T κ ρ R' hκ hρ hr a ha
      (fun l : Σ n, Σ p, K n p => l.2.2.degree) (fun l => src (head l.2.1.1))
      (fun l => l.2.2.degree_pos) (fun l => l.2.2.degree_even) (fun l => hSource l.2.1.1)
      (fun l => l.2.2.colors) (fun l => l.2.2.directions (fun k => ds (v l.1 l.2.1 k)))
      (fun l k =>
        let p := l.2.2.pick (.inr (.inr k))
        hDs (v l.1 l.2.1 p.1) p.2)
      (fun l => row l.1 l.2.1 l.2.2) hBudget
  haveI (n : ℕ) : Countable (Σ p, K n p) := by dsimp only [K, Tuples]; infer_instance
  refine wardInteraction_of_labelledRows D g L j hT κ ρ hκ hρ x hEven a ha hW
    (K := K) out Y Z hO hOutBudget hScalar hYs hY hZs hZ ?_
  intro n u hu p
  simp only [hOutRead]
  have ht := wardInteraction_tupleRead D g j hL (r := n+1) (m := src (head p.1))
    (f := f ∘ v n p) (src := src ∘ v n p)
    (fun l => hf (v n p l)) (fun l => β (v n p l)) (fun l => ds (v n p l))
    (fun l => ⟨0,l⟩) (fun l => U (v n p l)) ζ u hu (Z p.1) (Y ∘ p.2) rfl rfl
  exact ht

end

/-- The ordinary interaction on the native shell is represented by the
absolute positive-degree rows. Their budget has one incoming source
mass and gains one ordinary activity. -/
theorem selectedWardInteraction_represented_of_ordinaryRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        let ζ := (nativeDivisor D g j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖ζ‖ ≤ 201/200 →
        ∀ (L : ℝ), 0 < L →
        let T := c/2*L
        ∀ (hT : 0 < T) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
          (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 < ρ →
        let A := (99/100)*ρ
        ρ * Real.sqrt (1/2) + 4*Real.sqrt Γ ≤ A →
        ∀ {I : Type} [Countable I] (f : I → ℕ) (hf : ∀ l, Even (f l))
          (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2)),
          (∀ l k, (dirs l k).length ≤ 2) →
        ∀ (U : ∀ l, VectorMeasure (Slots (f l) 0) ℂ) [∀ l, IsFiniteMeasure (U l).variation],
        let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
        let O := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
        let Q := nativeReceivingLowModeProjection c L j
        let Y l := rootedJetWord D L (β l) (dirs l) (referenceUV_restoreCoefficient T (U l))
        let E := ∑' l, ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) *
          R^(ordinaryJetOrder (dirs l)) / R^2) *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(U l).variation
        ENNReal.ofReal θ * E ≤ 1/2 →
        scalarPart (substitute O) = 0 → nativeReceivingVacuum D g L j ≠ 0 →
        (∀ u, Summable (fun l => ‖(basis _).coord u (Q (Y l))‖)) →
        (∀ u, HasSum (fun l => (basis _).coord u (Q (Y l))) ((basis _).coord u (Q O))) →
        ∀ (x : Field D L) (a : ℝ≥0∞), a < ⊤ → parityMap _ x = x →
          RootedWardRepresented D L hT κ ρ j x a →
          let SLog := markedStepLogSeries (partialWick (nativeReceivingCovariance D g L j))
            (substitute O) (substitute (rescaleEven ζ x))
          Summable (fun r : ℕ => ‖scalarPart (coeff (r+1) SLog)‖) →
          RootedWardRepresented D L hT κ ρ (j+1) (nativeInteractionInsertion D g L j x)
            (8 * ENNReal.ofReal θ * a * E) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hSeries⟩ := selectedWardAbsoluteConnectedSeries_mass_of_activity P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D c R ζ hz hζ L hL T hT _ _ _ κ ρ hκ hcap hρ A hA
    I _ f hf β dirs hDirs U _ V O Q Y E hsmall hX hW hYs hY x a ha hEven hx SLog hScalar
  have hR : 0 < R := by dsimp only [R]; positivity
  have hE : E < ⊤ := by
    refine lt_top_iff_ne_top.mpr ?_
    intro h
    rw [h, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hθ))] at hsmall
    exact (not_le_of_gt (by norm_num : (1/2 : ℝ≥0∞) < ⊤)) hsmall
  let price := 8 * ENNReal.ofReal θ * a * E
  have hp : price < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) ha) hE
  obtain ⟨_, H, S, hCount, hS, hMass⟩ := hx
  letI : Countable H := hCount
  let Z (h : H) := rootedJetWord D L (S h).colors (S h).directions (S h).coefficient
  have hZs (u) : Summable (fun h => ‖(basis _).coord u (Q (Z h))‖) :=
    (wardRootedProjected_summable D L j κ ρ R hκ hρ hR u S (hMass.trans_lt ha)).norm
  let J := H ⊕ I
  let f' : J → ℕ := Sum.elim (fun h => (S h).fields) f
  let src : J → ℕ := Sum.elim (fun h => (S h).sources) (fun _ => 0)
  let β' : ∀ l : J, Fin (f' l) → Bool × Bool :=
    fun l => Sum.casesOn (motive := fun l => Fin (f' l) → Bool × Bool) l (fun h => (S h).colors) β
  let ds : ∀ l : J, Fin (f' l) → List (Fin 2) :=
    fun l => Sum.casesOn (motive := fun l => Fin (f' l) → List (Fin 2)) l (fun h => (S h).directions) dirs
  let μ : ∀ l : J, VectorMeasure (Slots (f' l) (src l)) ℂ :=
    fun l => Sum.casesOn (motive := fun l => VectorMeasure (Slots (f' l) (src l)) ℂ)
      l (fun h => (S h).coefficient) U
  haveI (l : J) : IsFiniteMeasure (μ l).variation := by
    cases l with
    | inl h => exact (S h).finite_variation
    | inr l => exact inferInstanceAs (IsFiniteMeasure (U l).variation)
  have hF (l : J) : Even (f' l) := by
    cases l with
    | inl h => exact (S h).even
    | inr l => exact hf l
  have hDs : ∀ (l : J) (k : Fin (f' l)), (ds l k).length ≤ 2 := by
    rintro (h | l) k
    · exact (S h).directions_le k
    · exact hDirs l k
  let B (h : H) := ENNReal.ofReal (A^((S h).fields) *
    (Real.sqrt R)^((S h).fields) * R^(ordinaryJetOrder (S h).directions)) *
    (‖ζ^((S h).fields/2)‖ₑ *
      ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(S h).coefficient.variation)
  have hB (h : H) : B h ≤ rootedJetMass T κ ρ R (S h).directions (S h).coefficient := by
    as_aux_lemma =>
      unfold B rootedJetMass
      rw [← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      calc
        _ = (‖ζ^((S h).fields/2)‖ * A^((S h).fields)) *
            ((Real.sqrt R)^((S h).fields) * R^(ordinaryJetOrder (S h).directions)) := by ring
        _ ≤ _ := by
          rw [mul_pow ρ, mul_assoc (ρ^((S h).fields))]
          exact mul_le_mul_of_nonneg_right (rootedUnary_degreeReserve ζ hζ ρ hρ (S h).even)
            (show 0 ≤ (Real.sqrt R)^((S h).fields) * R^(ordinaryJetOrder (S h).directions) by positivity)
  have hBsum : (∑' h, B h) ≤ a := (ENNReal.tsum_le_tsum hB).trans hMass
  have hSeries' := hSeries i g j hz L hL κ hκ hcap
    (Sum.inl : H → J) (Sum.inr : I → J) f' src β' ds hDs μ ρ A hρ.le hA hsmall
  have hBudget := hSeries'.trans (mul_le_mul' (mul_le_mul' le_rfl hBsum) (show E ≤ E from le_rfl))
  exact wardInteraction_of_tupleMass D g j L hL hT κ ρ hκ hρ x hEven price hp hW
    (Sum.inl : H → J) (Sum.inr : I → J) f' src β' ds hDs μ hF
    (fun h => (S h).hasSource) hX hScalar hYs hY hZs hS hBudget

end TiltedIsing.Impl.RG.Weak51.WardMerger
