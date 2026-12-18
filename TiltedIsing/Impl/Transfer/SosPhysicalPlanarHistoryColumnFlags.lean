-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryCommonReference
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryDecode
public import TiltedIsing.Impl.Transfer.SosPhysicalCompleteHistoryProjection

/-! # Physical column flags of normalized SOS history codes -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

/-- The two change flags of the complete code list at a specified
reference tile. The same reference lift restores each component mask. -/
def sosNormalizedHistoryColumnFlags (φ : PlanarFootprintReference)
    (F : Finset SosPlanarHistoryCode) (e : HexVertex × HexVertex) (c : Cube) : Bool × Bool :=
  (decide (∃ d ∈ F, e ∈ d.pattern ∧ (d.stageFlags φ c).1 = true),
    decide (∃ d ∈ F, e ∈ d.pattern ∧ (d.stageFlags φ c).2 = true))

/-- Moving the common diagonal origin does not change the two flags of an
anchored code. It only moves the cube at which the flags are read. -/
theorem SosPlanarHistoryCode.stageFlags_diagonalShift
    (d : SosPlanarHistoryCode) (φ : PlanarFootprintReference)
    (hne : d.pattern.Nonempty) (hφ : (d.pattern : Set _) ⊆ φ.tiling)
    (k : ℤ) (c : Cube) :
    d.stageFlags (planarHistory_referenceShift (k,k,k) φ) (c - (k,k,k)) =
      d.stageFlags φ c := by
  let ψ := planarHistory_referenceShift (k,k,k) φ
  have ht : ∃ t ∈ d.pattern, True := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨t,ht,trivial⟩
  have htφ : ht.choose ∈ φ.tiling := hφ ht.choose_spec.1
  have htψ : ht.choose ∈ ψ.tiling := by
    change ht.choose ∈ (planarHistory_referenceShift (k,k,k) φ).tiling
    rwa [planarHistory_referenceShift_tiling_diagonal]
  have ha : sosPlanarHistoryAnchorHeight ψ d.pattern =
      sosPlanarHistoryAnchorHeight φ d.pattern - k := by
    unfold sosPlanarHistoryAnchorHeight
    simp only [dite_eq_left ht, dite_eq_left htψ, dite_eq_left htφ]
    exact congrArg (fun q : Cube => q.2.2)
      (sosPlanarHistoryFace_diagonalShift_base φ k ⟨ht.choose,htφ⟩ ⟨ht.choose,htψ⟩ rfl)
  have hdenorm : d.denormalize ψ = (d.denormalize φ).diagonalShift k := by
    unfold SosPlanarHistoryCode.denormalize
    rw [ha, SosPlanarHistoryCode.diagonalShift_add, neg_sub]
    rw [sub_eq_add_neg, add_comm]
  have hmem (F : Finset Cube) :
      c - (k,k,k) ∈ F.image (fun x => x - (k,k,k)) ↔ c ∈ F := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨x,hx,he⟩ => sub_left_injective he ▸ hx, fun hc => ⟨c,hc,rfl⟩⟩
  change d.stageFlags ψ (c - (k,k,k)) = d.stageFlags φ c
  unfold SosPlanarHistoryCode.stageFlags
  dsimp only
  rw [hdenorm]
  simp only [SosPlanarHistoryCode.diagonalShift, hmem]

/-- The selected column flags computed from a complete list are
independent of the chart's common representative. Only codes
containing the queried face contribute. -/
theorem sosNormalizedHistoryColumnFlags_diagonalShift
    (φ : PlanarFootprintReference) (F : Finset SosPlanarHistoryCode)
    (hF : ∀ d ∈ F, (d.pattern : Set _) ⊆ φ.tiling)
    (e : HexVertex × HexVertex) (k : ℤ) (c : Cube) :
    sosNormalizedHistoryColumnFlags (planarHistory_referenceShift (k,k,k) φ) F e (c - (k,k,k)) =
      sosNormalizedHistoryColumnFlags φ F e c := by
  unfold sosNormalizedHistoryColumnFlags
  have he (p : Bool × Bool → Bool) :
      (∃ d ∈ F, e ∈ d.pattern ∧ p (d.stageFlags
        (planarHistory_referenceShift (k,k,k) φ) (c - (k,k,k))) = true) ↔
      ∃ d ∈ F, e ∈ d.pattern ∧ p (d.stageFlags φ c) = true := by
    constructor
    · rintro ⟨d, hd, he, hf⟩
      exact ⟨d, hd, he, (d.stageFlags_diagonalShift φ ⟨e,he⟩ (hF d hd) k c) ▸ hf⟩
    · rintro ⟨d, hd, he, hf⟩
      exact ⟨d, hd, he, (d.stageFlags_diagonalShift φ ⟨e,he⟩ (hF d hd) k c).symm ▸ hf⟩
  exact Prod.ext (Bool.decide_congr (he Prod.fst)) (Bool.decide_congr (he Prod.snd))

/-- On a common planar lift, reading the normalized codes produces
the same flags as selecting the entire component at the column face.
This includes the case where the face lies in no component. -/
theorem sosNormalizedHistoryColumnFlags_eq_completeLists
    {β : ℝ} (φ : PlanarFootprintReference)
    (lists : Square → Finset (SosCommonLiftComponent φ β)) (c : Cube)
    (hdis : ∀ d ∈ lists (squareOfCube c), ∀ e ∈ lists (squareOfCube c),
      d ≠ e → Disjoint d.1 e.1) :
    sosNormalizedHistoryColumnFlags φ
        ((lists (squareOfCube c)).image
          (fun d => (sosPlanarHistoryCode d.1 d.2.1).normalize φ))
        (SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin (squareOfCube c))) c =
      (sosMarkedReadoutOfCompleteLists φ lists).2 c := by
  let z := squareOfCube c
  let L := lists z
  let q := SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z)
  let code (d : SosCommonLiftComponent φ β) :=
    (sosPlanarHistoryCode d.1 d.2.1).normalize φ
  have hflags (d : SosCommonLiftComponent φ β) :
      (code d).stageFlags φ c =
        (decide (d.2.1.intermediate.1 c ≠ φ.spin c),
          decide (d.2.1.finalState.1 c ≠ d.2.1.intermediate.1 c)) :=
    sosPlanarHistoryCode_stageFlags d.1 d.2.1 c
  have hp (d : SosCommonLiftComponent φ β) : (code d).pattern = d.1 :=
    SosPlanarHistoryCode.normalize_pattern _ _
  change sosNormalizedHistoryColumnFlags φ (L.image code) q c =
    (sosMarkedReadoutOfPlanarColumns φ (fun y => sosCompleteHistoryAtColumn y (lists y))).2 c
  by_cases ht : ∃ d ∈ L, q ∈ d.1
  · obtain ⟨d, hd, hq⟩ := ht
    have hu (e : SosCommonLiftComponent φ β) (he : e ∈ L) (heq : q ∈ e.1) : e = d := by
      by_contra hn
      exact Finset.disjoint_left.mp (hdis e he d hd hn) heq hq
    change _ = (match sosCompleteHistoryAtColumn z L with
      | none => (false, false)
      | some h => (decide (h.intermediate.1 c ≠ φ.spin c),
        decide (h.finalState.1 c ≠ h.intermediate.1 c)))
    rw [sosCompleteHistoryAtColumn_eq_some z L hdis hd hq]
    change _ = (decide (d.2.1.intermediate.1 c ≠ φ.spin c),
      decide (d.2.1.finalState.1 c ≠ d.2.1.intermediate.1 c))
    rw [← hflags d]
    apply Prod.ext
    · change decide (∃ e ∈ L.image code, q ∈ e.pattern ∧ (e.stageFlags φ c).1 = true) =
        ((code d).stageFlags φ c).1
      rw [← (show decide (((code d).stageFlags φ c).1 = true) =
          ((code d).stageFlags φ c).1 from Bool.decide_eq_true)]
      apply Bool.decide_congr
      constructor
      · rintro ⟨e, he, heq, hf⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
        rw [hp] at heq
        rwa [hu a ha heq] at hf
      · intro hf
        exact ⟨code d, Finset.mem_image.mpr ⟨d, hd, rfl⟩, (hp d).symm ▸ hq, hf⟩
    · change decide (∃ e ∈ L.image code, q ∈ e.pattern ∧ (e.stageFlags φ c).2 = true) =
        ((code d).stageFlags φ c).2
      rw [← (show decide (((code d).stageFlags φ c).2 = true) =
          ((code d).stageFlags φ c).2 from Bool.decide_eq_true)]
      apply Bool.decide_congr
      constructor
      · rintro ⟨e, he, heq, hf⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
        rw [hp] at heq
        rwa [hu a ha heq] at hf
      · intro hf
        exact ⟨code d, Finset.mem_image.mpr ⟨d, hd, rfl⟩, (hp d).symm ▸ hq, hf⟩
  · have hnone : sosCompleteHistoryAtColumn z L = none := dite_eq_right ht
    have hmiss : ¬ ∃ e ∈ L.image code, q ∈ e.pattern := by
      rintro ⟨e, he, heq⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      rw [hp] at heq
      exact ht ⟨d, hd, heq⟩
    change _ = (match sosCompleteHistoryAtColumn z L with
      | none => (false, false)
      | some h => (decide (h.intermediate.1 c ≠ φ.spin c),
        decide (h.finalState.1 c ≠ h.intermediate.1 c)))
    rw [hnone]
    apply Prod.ext <;> apply decide_eq_false <;>
      exact fun ⟨e, he, heq, _⟩ => hmiss ⟨e, he, heq⟩

/-- The horizontal-face conditioning preserves the vanishing chart
failure probability on every fixed finite triangle window. -/
theorem sosHistoryPalm_chartFailure_tendsto
    {β θ₁ θ₂ : ℝ} {hβ : 0 < β} (hR : 2 ≤ historyRadius β)
    {L : StationaryErgodicLozengeLaw} (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    {o : DiagonalPoint} {Q : ProbabilityMeasure SosHistoryJointRecord}
    (hQ : SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q)
    (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂)
    (A : Finset HexVertex) :
    Tendsto (fun k =>
      (conditionProbabilityMeasure
        (sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o)
        sosHistoryRecordPalmEvent : Measure SosHistoryJointRecord).real
        {x | x (Sum.inr A) = SosPlanarHistoryObservation.failed}) atTop (𝓝 0) := by
  let F : Set SosHistoryJointRecord := {x | x (Sum.inr A) = SosPlanarHistoryObservation.failed}
  let ν := conditionProbabilityMeasure Q sosHistoryRecordPalmEvent
  have hF : IsClopen F := by
    change IsClopen ((fun x : SosHistoryJointRecord => x (Sum.inr A)) ⁻¹'
      ({SosPlanarHistoryObservation.failed} : Set (SosHistoryJointValue (Sum.inr A))))
    exact (isClopen_discrete _).preimage (continuous_apply (Sum.inr A))
  have hz : (ν : Measure SosHistoryJointRecord) F = 0 := by
    have hcoh := sosHistoryJointPalmLimit_commonReference_of_source hR hL hQ n a b hw
    have hn : ∀ᵐ x ∂(ν : Measure SosHistoryJointRecord), x ∉ F := by
      filter_upwards [hcoh] with x hx
      exact (hx.1.1 A).1
    exact measure_eq_zero_iff_ae_notMem.mpr hn
  have hlim := ENNReal.tendsto_coe.mpr
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto (hQ.palmConverges n a b hw) hF)
  simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at hlim
  change Tendsto _ atTop (𝓝 ((ν : Measure SosHistoryJointRecord) F)) at hlim
  rw [hz] at hlim
  let P (k : ℕ) : Measure SosHistoryJointRecord := conditionProbabilityMeasure
    (sosHistoryVolumeJointLaw (n := n k) (a := a k) (b := b k) β hβ o) sosHistoryRecordPalmEvent
  change Tendsto (fun k => P k F) atTop (𝓝 0) at hlim
  change Tendsto (fun k => ENNReal.toReal (P k F)) atTop (𝓝 0)
  have ht : Tendsto (fun k => ENNReal.toReal (P k F)) atTop (𝓝 (ENNReal.toReal 0)) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
  simpa only [ENNReal.toReal_zero] using ht

end
end TiltedIsing.Impl.Transfer
end
