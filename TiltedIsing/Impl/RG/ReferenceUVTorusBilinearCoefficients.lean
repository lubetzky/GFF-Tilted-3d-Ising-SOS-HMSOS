-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
import Mathlib.Tactic

/-! # Marked reference coefficients for general bilinears

§5.7.1 [`sec:sharp-source-flow`]. Each mark carries the two chiralities of the ordered
bilinear. Both legs remain at the same site. The interaction slots, retained
selection, exterior signs, and the pinned position measure are unchanged.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Classical Grassmann

/-- Independent chiralities for the even and odd slots of a source word. -/
abbrev ReferenceUVBilinearChiralities (q : ℕ) := Fin q → Bool × Bool

/-- The chirality of an original slot, with the even source slot first. -/
@[expose] def referenceUV_bilinearChirality {r q : ℕ} (χ : ReferenceUVBilinearChiralities q)
    (z : JetKernelOneStepInputSlots (referenceUV_bareDegree r q)) : Bool :=
  if hi : z.1.val < r then decide (2 ≤ z.2.val)
  else
    let c := χ ⟨z.1.val-r, by have := z.1.isLt; omega⟩
    if z.2.val = 0 then c.1 else c.2

/-- Doubling each supplied chirality recovers the original density words. -/
theorem referenceUV_bilinearChirality_density {r q : ℕ} (χ : Fin q → Bool)
    (z : JetKernelOneStepInputSlots (referenceUV_bareDegree r q)) :
    referenceUV_bilinearChirality (fun i => (χ i, χ i)) z = referenceUV_bareChirality χ z := by
  simp [referenceUV_bilinearChirality, referenceUV_bareChirality]

/-- A retained word records the chirality and colour of each slot. -/
@[expose] noncomputable def referenceUV_bilinearRetainedWord {r q f : ℕ} (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (i : Fin f) : Bool × Bool :=
  let j := referenceUV_bareRetainedSlot s i
  (referenceUV_bilinearChirality χ j, decide (j.2.val % 2 = 0))

/-- Build the actual selected input from the ordered interaction and bilinear words. The
probe wedge assigns one independent basis vector to each retained
occurrence. The output frame is chosen by a surviving source or field. -/
@[expose] noncomputable def referenceUV_bilinearSelectedCoefficient
    {r q f : ℕ} (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    ReferenceUVSelectedCoefficient (ReferenceUVBarePositions r q)
      (ℝ × ℝ) (Fin f ⊕ Fin q) (Fin (r+q)) := by
  have hs := (Finset.mem_filter.mp s.property).2
  let role := referenceUV_bareRole s.val
  let k := firstTreeRoleCount role .fastBlack
  let e := firstTreeBalancedRoleEnum role hs.1
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let b := fun i : Fin k => slot (e (Fin.castAdd _ (Fin.castAdd k i)))
  let w := fun i : Fin k => slot (e (Fin.castAdd _ (Fin.natAdd k i)))
  let sites : Fin f ⊕ Fin q → Fin (2*r+q) :=
    Sum.elim (referenceUV_bareSite ∘ referenceUV_bareRetainedSlot s) referenceUV_bareSource
  exact {
    contractedPairs := k
    retainedSlots := firstTreeRoleCount role .external
    probeSize := f
    occurrences := firstTreeOccurrenceRelabel
      (jetKernelOneStepInputFamily (referenceUV_bareDegree r q)) e
    evenWords := firstTreeOccurrenceRelabel_even _ e (fun i => by
      simp only [jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.length_ofFn]
      unfold referenceUV_bareDegree
      split_ifs <;> decide)
    blackChirality := referenceUV_bilinearChirality χ ∘ b
    whiteChirality := referenceUV_bilinearChirality χ ∘ w
    blackPosition := fun x i => x (referenceUV_bareSite (b i))
    whitePosition := fun x i => x (referenceUV_bareSite (w i))
    retainedProbes := fun _ i => blackVector (Fin.cast hs.2 i)
    monomial := Finset.univ.image (fun i : Fin f => i.castLE (by omega))
    measure := referenceUV_barePinnedMeasure L v (sites j)
    positions := fun x i => x (sites i) }

/-- The sum of all polarized retained-leg contributions at the given
coupling, fermion and source degrees, using a chosen surviving anchor.
The two factorials convert polarization to ordinary power coefficients. -/
@[expose] noncomputable def referenceUV_torusOrderedBilinearCoefficient
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  referenceUV_anchoredCoefficient
    (Finset.univ.filter (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
      referenceUV_bilinearRetainedWord χ s = α))
    (fun s => referenceUV_bilinearSelectedCoefficient L v χ s j)
    (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) L hL M h n j

/-- Apply the fermion alternating projection and the source symmetric
projection to an ordered family of anchored coefficient measures. -/
@[expose] noncomputable def referenceUV_symmetrizeBilinearCoefficient {f q : ℕ}
    (W : (ReferenceUVBilinearChiralities q) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  ((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹ •
    ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
      let e := p.sumCongr t
      (p.sign : ℂ) • (W (χ ∘ t.symm) (α ∘ p.symm) (e j)).map (fun x => x ∘ e)

/-- At every coupling order and every field/source degree with an
output anchor, the lifted cutoff action has a coefficient measure.
The ambient Fourier carrier is shared by the cutoffs being compared. -/
@[expose] noncomputable def referenceUV_torusBilinearCoefficient
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeBilinearCoefficient
    (fun χ' α' j' => referenceUV_torusOrderedBilinearCoefficient (r := r) L hL v χ' α' M h n j') χ α j

private theorem referenceUV_continuous_spatialBand
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (ω : Bool) :
    Continuous (referenceUV_spatialBand L hL M h n ω) := by
  unfold referenceUV_spatialBand
  apply continuous_finsetSum
  intro j _
  unfold referenceDensityFiniteTorusShellKernel
  refine continuous_const.mul (continuous_finsetSum _ fun k _ => ?_)
  apply Continuous.mul _ continuous_const
  apply Complex.continuous_exp.comp
  unfold referenceDensityTorusRawFourierPhase
  fun_prop

private theorem referenceUV_continuous_positionProjection
    {r q f : ℕ} (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    Continuous (referenceUV_bilinearSelectedCoefficient L v χ s j).positions := by
  apply continuous_pi
  intro i
  exact continuous_apply _

private theorem referenceUV_barePinnedMeasure_integrable
    {r q : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (anchor : Fin (2*r+q)) (D : ReferenceUVBarePositions r q → ℂ) (hD : Continuous D) :
    (referenceUV_barePinnedMeasure L v anchor).Integrable D := by
  let K : Set (ReferenceUVBarePositions r q) :=
    Set.univ.pi (fun _ => Metric.closedBall 0 (L/2))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  let m (i : Fin (2*r+q)) : Measure (ℝ × ℝ) :=
    if i = anchor then Measure.dirac 0 else volume.restrict (Metric.closedBall 0 (L/2))
  have hm (i) : IsFiniteMeasure (m i) := by
    dsimp [m]
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hk : ∀ᵐ x ∂Measure.pi m, x ∈ K := by
    have hi (i : Fin (2*r+q)) :
        ∀ᵐ u ∂m i, u ∈ Metric.closedBall (0 : ℝ × ℝ) (L/2) := by
      dsimp [m]
      split_ifs
      · rw [ae_dirac_eq]
        change (0 : ℝ × ℝ) ∈ Metric.closedBall 0 (L/2)
        exact Metric.mem_closedBall_self (by positivity)
      · exact ae_restrict_mem Metric.isClosed_closedBall.measurableSet
    filter_upwards [Filter.eventually_all.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually (hi i))]
      with x hx
    exact fun i _ => hx i
  let P := fun x : ReferenceUVBarePositions r q => ∏ i : Fin r,
    v (referenceUV_toSquareTorus L (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1)))
  have hquot : Continuous (referenceUV_toSquareTorus L) :=
    ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' L).comp continuous_snd)
  have hP : Continuous P := by
    apply continuous_finsetProd
    intro i _
    exact (hv.comp hquot).comp ((continuous_apply _).sub (continuous_apply _))
  have hPi : Integrable P (Measure.pi m) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hk]
    exact hP.continuousOn.integrableOn_compact hK
  change Integrable D ((Measure.pi m).withDensityᵥ P).variation
  rw [Measure.variation_withDensityᵥ hPi]
  have : IsFiniteMeasure ((Measure.pi m).withDensity fun x => ‖P x‖ₑ) :=
    ⟨by simpa [MeasureTheory.withDensity_apply] using (show (∫⁻ x, ‖P x‖ₑ ∂Measure.pi m) < ⊤ from hPi.2)⟩
  have hk' : ∀ᵐ x ∂((Measure.pi m).withDensity fun x => ‖P x‖ₑ), x ∈ K :=
    (withDensity_absolutelyContinuous _ _).ae_le hk
  rw [← Measure.restrict_eq_self_of_ae_mem hk']
  exact hD.continuousOn.integrableOn_compact hK

/-- The actual marked density is continuous on the bare position lift. -/
theorem referenceUV_bilinearSelectedCoefficient_markedContinuous
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities q) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    Continuous
      ((referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H) := by
  let a := referenceUV_bilinearSelectedCoefficient L v χ s j
  let C := fun x => referenceUV_torusOccurrenceCovariance L hL M h n
    a.blackChirality a.whiteChirality (a.blackPosition x) (a.whitePosition x)
  have hc (i k : Fin a.contractedPairs) : Continuous (fun x => C x i k) := by
    have hb : Continuous (fun x => a.blackPosition x i) := by
      dsimp only [a, referenceUV_bilinearSelectedCoefficient]
      apply continuous_apply
    have hw : Continuous (fun x => a.whitePosition x k) := by
      dsimp only [a, referenceUV_bilinearSelectedCoefficient]
      apply continuous_apply
    simp only [C, referenceUV_torusOccurrenceCovariance, Matrix.of_apply]
    split_ifs
    · exact ((referenceUV_continuous_spatialBand L hL M h n _).comp (hb.sub hw)).neg
    · exact continuous_const
  exact referenceUV_markedDensity_continuous a.occurrences (a.retainedProbes 0)
    a.monomial C hc S hS H

/-- The finite selected BBF integrands for the bare torus action are
integrable against the pinned bare coefficient measure. -/
theorem referenceUV_bilinearSelectedCoefficient_marked_integrable
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bilinearSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    (referenceUV_bilinearSelectedCoefficient L v χ s j).measure.Integrable
      ((referenceUV_bilinearSelectedCoefficient L v χ s j).markedDensity L hL M h n S H) := by
  apply referenceUV_barePinnedMeasure_integrable L hL v hv
  exact referenceUV_bilinearSelectedCoefficient_markedContinuous L hL v χ s j M h n S hS H

/-- The torus ordered coefficient is the sum of all selected
signed BBF measures. Fixed source and external labels are kept. -/
theorem referenceUV_torusOrderedBilinearCoefficient_eq_markedTrees
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    let a := fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
      referenceUV_bilinearSelectedCoefficient L v χ s j
    referenceUV_torusOrderedBilinearCoefficient (r := r) L hL v χ α M h n j =
      ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ •
      ∑ i ∈ Finset.univ.filter (fun s => referenceUV_bilinearRetainedWord χ s = α),
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
          (a i).occurrences.blackVertex (a i).occurrences.whiteVertex,
          (((a i).measure.withDensity ((a i).markedDensity L hL M h n S H)
            (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ (a i).positions)) := by
  dsimp only
  apply referenceUV_anchoredCoefficient_eq_markedTrees
  · intro i _
    exact (referenceUV_continuous_positionProjection L v χ i j).measurable
  · intro i _ S hS H _
    exact referenceUV_bilinearSelectedCoefficient_marked_integrable L hL v hv χ i j M h n S hS H

/-- The signed tree sum after projecting each ordered summand and
applying the alternating and symmetric output projections. -/
theorem referenceUV_torusBilinearCoefficient_eq_markedTrees
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) :
    referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_symmetrizeBilinearCoefficient (fun χ' α' j' =>
        let a := fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
          referenceUV_bilinearSelectedCoefficient L v χ' s j'
        ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ •
          ∑ i ∈ Finset.univ.filter (fun s => referenceUV_bilinearRetainedWord χ' s = α'),
            ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
              (a i).occurrences.blackVertex (a i).occurrences.whiteVertex,
              ((a i).measure.withDensity ((a i).markedDensity L hL M h n S H)
                (ContinuousLinearMap.mul ℝ ℂ)).map
                  (referenceUV_reanchor j' ∘ (a i).positions)) χ α j := by
  unfold referenceUV_torusBilinearCoefficient
  congr 1
  funext χ' α' j'
  exact referenceUV_torusOrderedBilinearCoefficient_eq_markedTrees L hL v hv χ' α' M h n j'

/-- A density mark has the same two occurrence chiralities in both
carriers. Every other field of the selected coefficient agrees by construction. -/
theorem referenceUV_bilinearSelectedCoefficient_density {r q f : ℕ}
    (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    referenceUV_bilinearSelectedCoefficient L v (fun i => (χ i, χ i)) s j =
      referenceUV_bareSelectedCoefficient L v χ s j := by
  simp only [referenceUV_bilinearSelectedCoefficient, referenceUV_bareSelectedCoefficient,
    Function.comp_def, referenceUV_bilinearChirality_density]

/-- The projection on retained words is unchanged when each mark is a density. -/
theorem referenceUV_bilinearRetainedWord_density {r q f : ℕ} (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) :
    referenceUV_bilinearRetainedWord (fun i => (χ i, χ i)) s =
      referenceUV_bareRetainedWord χ s := by
  funext i
  simp only [referenceUV_bilinearRetainedWord, referenceUV_bareRetainedWord,
    referenceUV_bilinearChirality_density]

/-- The symmetrized bilinear measure restricts exactly to the density measure. -/
theorem referenceUV_torusBilinearCoefficient_density {r q f : ℕ}
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin f ⊕ Fin q) :
    referenceUV_torusBilinearCoefficient (r := r) L hL v (fun i => (χ i, χ i)) α M h n j =
      referenceUV_torusCoefficient (r := r) L hL v χ α M h n j := by
  simp only [referenceUV_torusBilinearCoefficient, referenceUV_torusCoefficient,
    referenceUV_symmetrizeBilinearCoefficient, referenceUV_symmetrizeCoefficient,
    referenceUV_torusOrderedBilinearCoefficient, referenceUV_torusOrderedCoefficient,
    Function.comp_def, referenceUV_bilinearSelectedCoefficient_density,
    referenceUV_bilinearRetainedWord_density]

end TiltedIsing.Impl.RG
