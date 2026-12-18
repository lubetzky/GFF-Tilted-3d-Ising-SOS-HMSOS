-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import all TiltedIsing.Impl.Reference.NativeSuccessorMixedPair
import all TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.Reference.SquareChartUnarySplit
import TiltedIsing.Impl.Reference.NativeSuccessorMixedOrder
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import TiltedIsing.Impl.Reference.PositionSubsetHistoryReadout
import TiltedIsing.Impl.Reference.PositionTorusSubsetMass
import Mathlib.Tactic

/-! # Receiving readout of the one-vertex rows: carry and unary Wick rows

For a one-vertex tuple (`r = 0`) the only retained subset without a
contracted pair keeps every slot. Its unit-scaled torus row reads out on a
translation-neutral receiving coordinate to the incoming word itself; the
relabelling sign of its exterior enumeration is absorbed in the
pointwise Wick identity of the restored cumulant. The carry rows of the
shell supply exactly this term, so carry and unary Wick rows together read
out to the field-divided one-vertex native cumulant, minus the finite
contacts. -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The ordered black, white and exterior enumeration counts every
incoming slot once. -/
theorem NativePositionRetainedSubset.pairs_add_degree {r : ℕ} {f : Fin (r+1) → ℕ}
    {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β) :
    K.pairs + (K.pairs + K.degree) = ∑ i, f i := by
  have h := Fintype.card_congr K.pick
  simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma] using h

/-- Two retained subsets with the same slots coincide. -/
theorem NativePositionRetainedSubset.eq_of_slots_eq {r : ℕ} {f : Fin (r+1) → ℕ}
    {β : ∀ i, Fin (f i) → Bool × Bool} {K K' : NativePositionRetainedSubset f β}
    (h : K.slots = K'.slots) : K = K' := by
  rcases K with ⟨K, _, _, _⟩
  rcases K' with ⟨K', _, _, _⟩
  change K = K' at h
  subst K'
  rfl

/-- A one-vertex retained subset without contracted pairs keeps every slot. -/
theorem NativePositionRetainedSubset.slots_eq_univ_of_pairs_eq_zero {f : Fin (0+1) → ℕ}
    {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
    (h : K.pairs = 0) (i : Fin (0+1)) : K.slots i = Finset.univ := by
  have h1 := K.pairs_add_degree
  have h2 := K.degree_eq
  rw [Fin.eq_zero i]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1 h2
  apply Finset.eq_univ_of_card
  rw [Fintype.card_fin]
  omega

/-- The full slot family is balanced: every occurrence is exterior. -/
theorem nativePositionSlotsBalanced_univ {r : ℕ} {f : Fin (r+1) → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool) :
    NativePositionSlotsBalanced β (fun i => (Finset.univ : Finset (Fin (f i)))) := by
  classical
  let p := Classical.choice (centeredProjected_placement_exists
    (fun i => (Finset.univ : Finset (Fin (f i)))))
  have hSome (i : Fin (r+1)) (l : Fin (f i)) : (p.val i l).isSome := by
    have h := congrFun p.property.2 i
    have hl : l ∈ referenceUV_placedSlots p.val i := by
      rw [h]
      exact Finset.mem_univ _
    simpa only [referenceUV_placedSlots, Finset.mem_filter, Finset.mem_univ, true_and] using hl
  have hExt (q : FirstTreeFieldRole) (hq : q ≠ .external) :
      firstTreeRoleCount (referenceUV_torusPlacedRole β p.val) q = 0 := by
    unfold firstTreeRoleCount
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨x, hx⟩ => hq ?_⟩
    rw [← hx]
    unfold referenceUV_torusPlacedRole
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
      (hSome ((jetKernelOneStepInputEnum f).symm x).1 ((jetKernelOneStepInputEnum f).symm x).2)
    simp only [ha]
  change firstTreeRoleCount (referenceUV_torusPlacedRole β p.val) .fastWhite =
    firstTreeRoleCount (referenceUV_torusPlacedRole β p.val) .fastBlack
  rw [hExt _ (fun h => by cases h), hExt _ (fun h => by cases h)]

/-- The retained subset keeping every slot of positive even words. -/
@[expose] noncomputable def nativePositionFullRetainedSubset {r : ℕ} {f : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (hpos : ∀ i, 0 < f i) (β : ∀ i, Fin (f i) → Bool × Bool) :
    NativePositionRetainedSubset f β :=
  nativePositionRetainedSubsetOfSlots hf β
    ⟨fun i => Finset.univ, by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact lt_of_lt_of_le (hpos 0) (Finset.single_le_sum (fun i _ => Nat.zero_le (f i))
        (Finset.mem_univ 0)),
      nativePositionSlotsBalanced_univ β⟩

/-- The full retained subset has no contracted pair. -/
theorem nativePositionFullRetainedSubset_pairs {r : ℕ} {f : Fin (r+1) → ℕ}
    (hf : ∀ i, Even (f i)) (hpos : ∀ i, 0 < f i) (β : ∀ i, Fin (f i) → Bool × Bool) :
    (nativePositionFullRetainedSubset hf hpos β).pairs = 0 := by
  have h1 := (nativePositionFullRetainedSubset hf hpos β).pairs_add_degree
  have h2 := (nativePositionFullRetainedSubset hf hpos β).degree_eq
  have h3 : (∑ i, ((nativePositionFullRetainedSubset hf hpos β).slots i).card) = ∑ i, f i := by
    change (∑ i, (Finset.univ : Finset (Fin (f i))).card) = _
    simp only [Finset.card_univ, Fintype.card_fin]
  omega

/-- The cumulant of one purely slow word is the word itself. -/
theorem gaussianCovarianceJointCumulant_slowWord {d n : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (w : Fin n → GeneratorSpace d) :
    gaussianCovarianceJointCumulant C
      (fun _ : Fin 1 => ExteriorAlgebra.ιMulti ℂ n (fun i => ((0 : GeneratorSpace d), w i))) =
      ExteriorAlgebra.ιMulti ℂ n w := by
  rw [gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
    externalCovarianceFunctional_doubled]
  have hX : ExteriorAlgebra.ιMulti ℂ n (fun i => ((0 : GeneratorSpace d), w i)) =
      ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace d) _)
        (ExteriorAlgebra.ιMulti ℂ n w) := by
    rw [ExteriorAlgebra.map_apply_ιMulti]
    rfl
  rw [hX, ← one_mul (ExteriorAlgebra.map _ _), ← map_one
    (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace d) (GeneratorSpace d))),
    externalCovarianceFunctional_separated]
  rw [gaussianCovarianceFunctional_one', one_smul]

/-- On the selected torus, the unit-scaled row of a one-vertex retained
subset without contracted pairs reads out on a translation-neutral
receiving coordinate to the incoming word. The relabelling sign of the
exterior enumeration cancels against the reordering of the word. -/
theorem selectedPositionTorusFullSubset_coord_eq_input
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {m : ℕ} {f src : Fin (0+1) → ℕ} (hf : ∀ l, Even (f l))
    (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (hDirs : ∀ l a, (dirs l a).length ≤ 2)
    (keep : Fin m → Σ l, Fin (src l))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L)))
    (K : NativePositionRetainedSubset f β) (hK : K.pairs = 0) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let read := (basis _).coord u
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
    read (nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs)
        (K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs keep U (fun _ => 1) 1)) =
      read (nativeSuccessorPairedJetWord c L T a (β 0) (dirs 0) (U 0)) := by
  classical
  intro D c T a read hNeutral
  let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let test (q : ℕ) (α : Fin q → Bool × Bool) (ds : Fin q → List (Fin 2)) :=
    nativeOrdinaryLabelledRetainedRead c L T a read α (fun l => (ds l).map E)
  have hShift (q : ℕ) (α : Fin q → Bool × Bool) (ds : Fin q → List (Fin 2))
      (y : Fin q → ℝ × ℝ) (z : ℝ × ℝ) : test q α ds (fun l => y l + z) = test q α ds y :=
    nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral
      c L T a u hNeutral q α (fun l => (ds l).map E) y z
  obtain ⟨B, κ₀, _, hκ₀, hMass⟩ := selectedPositionTorusRetainedSubset_weightedMass_of_inputMass P
  let row := K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs keep U (fun _ => 1) 1
  have hFin : IsFiniteMeasure row.variation :=
    (((hMass i g j hz hL 0 le_rfl hκ₀.le K 0 dirs hDirs hf keep (fun _ => 1) 1).1 U).1)
  obtain ⟨hm, Bd, hBd⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a read
    K.colors (fun l => (K.directions dirs l).map E)
  have hPair := selectedPositionTorusRetainedSubset_pair_eq_nativeSubsetPair P i g j hz hL K 0
    dirs hDirs hf keep (fun _ => 1) 1 U (fun q α ds y => test q α ds (y ∘ Sum.inl))
    (hm.comp (Measurable.of_eval fun _ => measurable_pi_apply _)) Bd (fun y => hBd (y ∘ Sum.inl))
  have hCoord := (coord_nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs) row u).trans
    (nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u K.colors (K.directions dirs) row
      (hShift K.degree K.colors (K.directions dirs)))
  have hPriv := mixedTorusSubsetPair_eq_retainedRead_of_translate D g j hL hf 0 β dirs keep U
    K.slots K.positive read hShift
  -- the left-hand side is the area times the pair of the full slot family
  have hLHS : read (nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs) row) =
      (T : ℂ)^2 * nativeMixedLabelledTorusSubsetPair D g j L 0 β dirs keep U K.slots
        (fun q α ds y => test q α ds (y ∘ Sum.inl)) := by
    refine hCoord.trans ?_
    congr 1
    refine hPair.trans ?_
    simp only [Finset.prod_const_one, one_pow, one_mul, mul_one, Nat.factorial_zero,
      Nat.cast_one, inv_one]
    rfl
  rw [hLHS, ← hPriv]
  -- the integrand is the slow word itself
  have hSlots := K.slots_eq_univ_of_pairs_eq_zero hK
  let V (y : ∀ l, (Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) (l : Fin (f 0)) :=
    nativeOrdinaryOccurrenceJet c L T a (β 0 l) ((dirs 0 l).map E) (y 0 (.inl l))
  have hPoint (y : ∀ l, (Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) :
      gaussianCovarianceJointCumulant (Matrix.diagonal (nativeReceivingCovariance D g L j))
        (fun l => ExteriorAlgebra.ιMulti ℂ (f l) (fun k => if k ∈ K.slots l then
          (0, phiGen (nativeOrdinaryOccurrenceJet c L T a (β l k) ((dirs l k).map E) (y l (.inl k))))
          else (nativeOrdinaryFastJet c L T a (β l k) ((dirs l k).map E) (y l (.inl k)), 0))) =
        ExteriorAlgebra.ιMulti ℂ (f 0) (fun k => phiGen (V y k)) := by
    have hConst : (fun l : Fin (0+1) => ExteriorAlgebra.ιMulti ℂ (f l) (fun k => if k ∈ K.slots l then
          (0, phiGen (nativeOrdinaryOccurrenceJet c L T a (β l k) ((dirs l k).map E) (y l (.inl k))))
          else (nativeOrdinaryFastJet c L T a (β l k) ((dirs l k).map E) (y l (.inl k)), 0))) =
        fun _ => ExteriorAlgebra.ιMulti ℂ (f 0) (fun k => (0, phiGen (V y k))) := by
      funext l
      rw [Fin.eq_zero l]
      congr 1
      funext k
      simp only [hSlots 0, Finset.mem_univ, ite_true]
      rfl
    rw [hConst, gaussianCovarianceJointCumulant_slowWord]
  have hEmbed (y : ∀ l, (Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) :
      phiEmbed (ExteriorAlgebra.ιMulti ℂ (f 0) (fun k => phiGen (V y k))) =
        ExteriorAlgebra.ιMulti ℂ (f 0) (V y) := by
    simp only [phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
    congr 1
    funext k
    exact labelled_phiEmbedGen_occurrenceJet c L T a (β 0 k) ((dirs 0 k).map E) (y 0 (.inl k))
  -- pair the single restored coefficient
  let ν (l : Fin (0+1)) := referenceUV_restoreCoefficient T (U l)
  have (l : Fin (0+1)) : IsFiniteMeasure (ν l).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U l))
  let v (l : Fin (0+1)) (y : (Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) :=
    ExteriorAlgebra.ιMulti ℂ (f l)
      (fun k => nativeOrdinaryOccurrenceJet c L T a (β l k) ((dirs l k).map E) (y (.inl k)))
  have hI (l : Fin (0+1)) (w : Finset (Fin (4*irDim c L))) :
      (ν l).Integrable (fun y => (basis (irDim c L)).coord w (v l y)) := by
    obtain ⟨hm', B', hB'⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
      ((basis (irDim c L)).coord w) (β l) (fun k => (dirs l k).map E)
    exact Integrable.of_bound (hm'.comp
      (Measurable.of_eval fun k => measurable_pi_apply (Sum.inl k : Fin (f l) ⊕ Fin (src l)))).aestronglyMeasurable
      B' (Filter.Eventually.of_forall fun y => hB' (y ∘ Sum.inl))
  have : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
  let F : MultilinearMap ℂ (fun _ : Fin (0+1) => Alg (irDim c L)) ℂ :=
    MultilinearMap.ofSubsingleton ℂ (Alg (irDim c L)) ℂ 0 read
  have h := referenceUV_coefficientProduct_pair_multilinear ν (basis (irDim c L)) F v hI
  change (∫ᵛ y, read (v 0 (y 0)) ∂[ContinuousLinearMap.mul ℝ ℂ;
    referenceUV_coefficientProduct ν]) =
    read (nativeSuccessorPairedJetWord c L T a (β 0) (dirs 0) (U 0)) at h
  refine Eq.trans ?_ h
  congr 1
  funext y
  exact (congrArg read ((congrArg phiEmbed (hPoint y)).trans (hEmbed y)))

/-- On the selected torus, the unit-scaled rows of the contracted retained
subsets of a one-vertex tuple read out on a translation-neutral receiving
coordinate to the native field-divided one-vertex cumulant minus the
incoming word. -/
theorem selectedPositionTorusUnaryTuple_coord_eq_cumulant_sub
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {m : ℕ} {f src : Fin (0+1) → ℕ} (hf : ∀ l, Even (f l)) (hpos : ∀ l, 0 < f l)
    (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (hDirs : ∀ l a, (dirs l a).length ≤ 2)
    (keep : Fin m → Σ l, Fin (src l))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L))) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let read := (basis _).coord u
    let cov := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let input l := nativeSuccessorPairedJetWord c L T a (β l) (dirs l) (U l)
    read 1 = 0 →
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
    (∑ K : {K : NativePositionRetainedSubset f β // 0 < K.pairs},
        read (nativeSuccessorPairedJetWord c L T a K.val.colors (K.val.directions dirs)
          (K.val.coefficient (nativePositionShellGeometryT D g j L) 0 dirs keep U
            (fun _ => 1) 1))) =
      read (phiEmbed (gaussianCovarianceJointCumulant cov
        (fun l => splitAlg (substitute (input l))))) - read (input 0) := by
  classical
  intro D c T a read cov input h0 hNeutral
  have H := selectedPositionTorusConnectedTuple_coord_eq_cumulant P i g j hz hL hf β dirs hDirs
    keep U u h0 hNeutral
  let F (K : NativePositionRetainedSubset f β) : ℂ :=
    read (nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs)
      (K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs keep U (fun _ => 1) 1))
  have hAll : (∑ K, F K) = read (phiEmbed (gaussianCovarianceJointCumulant
      cov (fun l => splitAlg (substitute (input l))))) := by
    rw [← (nativePositionRetainedSubsetSlotsEquiv hf β).sum_comp F]
    refine H.trans ?_
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
    rfl
  let K₀ : {K : NativePositionRetainedSubset f β // ¬ 0 < K.pairs} :=
    ⟨nativePositionFullRetainedSubset hf hpos β, by
      rw [nativePositionFullRetainedSubset_pairs]
      exact lt_irrefl 0⟩
  have hOne : (∑ K : {K : NativePositionRetainedSubset f β // ¬ 0 < K.pairs}, F K.val) =
      read (input 0) := by
    rw [Fintype.sum_eq_single K₀]
    · exact selectedPositionTorusFullSubset_coord_eq_input P i g j hz hL hf β dirs hDirs keep U u
        K₀.val (nativePositionFullRetainedSubset_pairs hf hpos β) hNeutral
    · intro K hK
      refine absurd (Subtype.ext (NativePositionRetainedSubset.eq_of_slots_eq (funext fun l => ?_)))
        hK
      exact K.val.slots_eq_univ_of_pairs_eq_zero (Nat.eq_zero_of_not_pos K.property) l
  rw [← hAll, ← Fintype.sum_subtype_add_sum_subtype (fun K => 0 < K.pairs) F, hOne]
  ring

/-- On the selected torus, the carry branches of an incoming row and the
trimmed unary Wick branches of the same row together read out on a
translation-neutral receiving coordinate to the outgoing field division,
the incoming conversion and the native field-divided one-vertex
cumulant, minus the finite contacts of the carried row and of the
contracted subset rows. -/
theorem selectedPositionTorusUnaryCarry_maskedCoord_eq_cumulant
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))] (κ : ℝ),
        0 < κ → κ ≤ κ₀ →
      ∀ {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C)
        (markedInputDivisor ordinaryOutputDivisor : ℂ)
        (U : NativePositionWords labels) (localRows : NativePositionWords contacts)
        (m : Fin 2) (p : NativePositionShellTuple I m 0)
        (u : Finset (Fin (4*irDim c L))),
      (∀ k l, (labels.directions _ (p k) l).length ≤ 2) →
      ∀ [∀ k, IsFiniteMeasure (U _ (p k)).variation],
      (∀ k, (∫⁻ y, referenceUV_torusSteinerWeight (R*(c/2*L)) κ (fun l => R • y l)
        ∂(U _ (p k)).variation) < ⊤) →
      let T := c/2*L
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let Q := nativeReceivingLowModeProjection c L j
      let read := (basis _).coord u
      let ζm : ℂ := if m = 0 then ordinaryOutputDivisor else 1
      let dm : ℂ := if m = 0 then 1 else markedInputDivisor⁻¹
      let factor : ℂ := if m = 0 then ((0+1 : ℕ) : ℂ)⁻¹ else 1
      let scale (k : Fin (0+1)) : ℂ :=
        if nativePositionTupleSector m k = 0 then 1 else markedInputDivisor⁻¹
      let dirsP := fun k => labels.directions _ (p k)
      let geometry := nativePositionShellGeometryT D g j L
      let trimGeometry := nativePositionTrimGeometryT T R hR
      let Wt (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
          (fun k => labels.colors _ (p k))) :=
        K.coefficient geometry 0 dirsP nativePositionTupleSource (fun k => U _ (p k)) scale factor
      let trim (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
          (fun k => labels.colors _ (p k))) := K.trim dirsP (nativePositionSourceDegree_le m)
      let i₀ : I m := p 0
      let cov := Matrix.diagonal (nativeReceivingCovariance D g L j)
      let input k := nativeSuccessorPairedJetWord c L T a (labels.colors _ (p k)) (dirsP k)
        (U _ (p k))
      read 1 = 0 →
      (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
      (∀ Z, read (Q Z) = read Z) →
      (∑ b, read (Q (nativeSuccessorPairedJetWord c L T a (labels.colors m i₀)
          ((nativePositionCarryTrim labels i₀).directions b)
          (nativePositionShellCoefficients labels contacts geometry trimGeometry
            markedInputDivisor ordinaryOutputDivisor U localRows m (.carry i₀ b))))) +
        (∑ l : NativePositionWickBranch labels m p,
          read (Q (nativeSuccessorPairedJetWord c L T a l.1.val.colors
            ((trim l.1.val).directions l.2)
            (nativePositionShellCoefficients labels contacts geometry trimGeometry
              markedInputDivisor ordinaryOutputDivisor U localRows m
              (.wick 0 p l.1.val l.1.property l.2))))) =
        ζm⁻¹ ^ (u.card / 2) * dm ^ (labels.degree m i₀ / 2) *
            read (phiEmbed (gaussianCovarianceJointCumulant cov
              (fun k => splitAlg (substitute (input k))))) -
          ζm⁻¹ ^ (labels.degree m i₀ / 2) *
            (nativePositionCarryTrim labels i₀).contactReadT c L T R hR a (labels.colors m i₀)
              read (dm ^ (labels.degree m i₀ / 2) • U m i₀) -
          ∑ K : {K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
              (fun k => labels.colors _ (p k)) // 0 < K.pairs},
            ζm⁻¹ ^ (K.val.degree / 2) *
              (trim K.val).contactReadT c L T R hR a K.val.colors read (Wt K.val) := by
  classical
  obtain ⟨κ₀, hκ₀, hFW⟩ := selectedPositionTorusSubsetCoefficient_finite_weighted P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j D c R a hz L hL _ _ _ κ hκ hk I C labels contacts markedInputDivisor
    ordinaryOutputDivisor U localRows m p u hDirs hUfin hM T hR Q read ζm dm factor scale dirsP
    geometry trimGeometry Wt trim i₀ cov input h0 hNeutral hMask
  have hEven : ∀ k, Even (labels.degree _ (p k)) := fun k => labels.even _ _
  have hPos : ∀ k, 0 < labels.degree _ (p k) := fun k => labels.positive _ _
  have hFin (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
      (fun k => labels.colors _ (p k))) :=
    hFW i g j hz hL κ hκ.le hk K 0 dirsP hDirs hEven nativePositionTupleSource (fun _ => 1) 1
      (fun k => U _ (p k)) hM
  have hScaled (K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
      (fun k => labels.colors _ (p k))) :=
    hFW i g j hz hL κ hκ.le hk K 0 dirsP hDirs hEven nativePositionTupleSource scale factor
      (fun k => U _ (p k)) hM
  have hA := nativePositionShellCoefficients_wickTuple_maskedCoord_T labels contacts geometry
    c L T R κ hR hκ j a u hNeutral markedInputDivisor ordinaryOutputDivisor U localRows m 0 p
    (fun K => (hFin K).1) (fun K _ => (hScaled K).2)
    (fun K _ b => by
      have := (hScaled K).1
      exact NativePositionTrim.measure_isFiniteMeasure_T (trim K) b K.degree_pos T κ R hR hκ
        (Wt K) (hScaled K).2) hMask
  have hB := selectedPositionTorusUnaryTuple_coord_eq_cumulant_sub P i g j hz hL hEven hPos
    (fun k => labels.colors _ (p k)) dirsP hDirs nativePositionTupleSource (fun k => U _ (p k)) u
    h0 hNeutral
  -- the carried row
  have hU₀ : IsFiniteMeasure (U m i₀).variation := hUfin 0
  have hW₀ : (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U m i₀).variation) < ⊤ :=
    hM 0
  have hSm : IsFiniteMeasure (dm ^ (labels.degree m i₀ / 2) • U m i₀).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hWSm : (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x)
      ∂(dm ^ (labels.degree m i₀ / 2) • U m i₀).variation) < ⊤ := by
    rw [VectorMeasure.variation_smul, lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hW₀
  have hCarry := nativePositionShellCoefficients_carry_maskedCoord_T labels contacts geometry
    c L T R κ hR hκ j a u hNeutral markedInputDivisor ordinaryOutputDivisor U localRows m i₀ hW₀
    (fun b => NativePositionTrim.measure_isFiniteMeasure_T _ b (labels.positive m i₀) T κ R hR hκ
      _ hWSm) hMask
  have hFactor : factor * ∏ k, scale k ^ (labels.degree _ (p k) / 2) =
      dm ^ (labels.degree m i₀ / 2) := by
    simp only [factor, scale, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    change (if m = 0 then ((0+1 : ℕ) : ℂ)⁻¹ else 1) *
      (if m = 0 then (1 : ℂ) else markedInputDivisor⁻¹) ^ (labels.degree m i₀ / 2) = _
    split_ifs <;> simp [dm, *]
  have hcard : ζm⁻¹ ^ (labels.degree m i₀ / 2) * (dm ^ (labels.degree m i₀ / 2) *
      read (input 0)) = ζm⁻¹ ^ (u.card / 2) * dm ^ (labels.degree m i₀ / 2) * read (input 0) := by
    by_cases hd : u.card = labels.degree m i₀
    · rw [hd]
      ring
    · have hz : read (input 0) = 0 :=
        nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a (labels.colors m i₀)
          (labels.directions m i₀) (U m i₀) hd
      rw [hz]
      ring
  rw [hCarry, hA, hB, hFactor, hMask]
  change ζm⁻¹ ^ (labels.degree m i₀ / 2) * (dm ^ (labels.degree m i₀ / 2) * read (input 0) - _) +
    (ζm⁻¹ ^ (u.card / 2) * dm ^ (labels.degree m i₀ / 2) * (_ - read (input 0)) - _) = _
  linear_combination hcard

end TiltedIsing.Impl.Reference.Packet7R1
