-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOwnerCollar
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockFirstExit
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerColumns
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerSorting
import TiltedIsing.Impl.Sos.PositiveBudgetLayerSums

/-! # Period alignment of arbitrary representatives of copied sorting collars -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

private theorem collarPeriods_of_copy {L : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching L) (P : TorusPartialMatching L)
    (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N) (root : P.liftSupport)
    (i : Fin 3) {τ τ' : Cube → Bool} {h : Square → ℤ} {t : Cube}
    (hg : AxisHeightGraph i τ h) (horder : AntitoneIn i τ')
    (hp₀ : CylPeriodic (matchingPeriodHom M) τ)
    (hp : CylPeriodic (matchingPeriodHom N) τ')
    (hcopy : ∀ x, MeetsW (P.liftComponent root) x → τ' (x + t) = τ x)
    {z w : Square}
    (hz : ∀ v ∈ projectedPlaquetteTriangles (axisColumnDot i z (h z)).1, v ∈ P.liftComponent root)
    (hw : ∀ v ∈ projectedPlaquetteTriangles (axisColumnDot i w (h w)).1, v ∈ P.liftComponent root)
    (l : L) (hl : w + axisProjection i (matchingPeriodHom M l) = z ∨
      w + axisProjection i (matchingPeriodHom N l) = z) :
    l ∈ P.componentStabilizer root ∧ matchingPeriodHom M l = matchingPeriodHom N l := by
  rcases hl with hl | hl
  · have h := lowerCollar_period M M P hP hM hM root i (t := 0) hg hp₀ hz hw
      (fun _ => by rw [add_zero]) (fun _ => by rw [add_zero]) l hl
    exact ⟨h.1, periodMapStabilizer P hP M N hM hN root ⟨l, h.1⟩⟩
  · exact lowerCollar_period M N P hP hM hN root i hg hp hz hw
      (anchoredColumn_eq i z hg horder hcopy hz) (anchoredColumn_eq i w hg horder hcopy hw) l hl

/-- A square near any anchored change of a stage belongs to an owner's
collar exactly when its translated square belongs to the paired collar. -/
def ownerCollarMembershipAgrees {L : Type} [AddCommGroup L] {G G' : L →+ Cube}
    (i : Fin 3) {τ τ' : Cube → Bool} {F : Finset (CylAxisDefect G i τ)}
    {F' : Finset (CylAxisDefect G' i τ')} (e : ↥F ≃ ↥F')
    (σ : Cube → Bool) (W : Set HexVertex) (A D : Cube) : Prop :=
  ∀ (d : ↥F) (x : Cube), IsWCube W x → σ (x - A) ≠ τ (x - A) →
    ∀ z ∈ nbhd2 {axisPlanePoint i x},
      z - axisProjection i A ∈ nbhd2 (cylAxisSupportLift G i d.val.support) ↔
        z - axisProjection i D ∈ nbhd2 (cylAxisSupportLift G' i (e d).val.support)

private theorem ownerCollarMembership_of_periods {L : Type} [AddCommGroup L] {G G' : L →+ Cube}
    {i : Fin 3} {τ τ' : Cube → Bool} {F : Finset (CylAxisDefect G i τ)}
    {F' : Finset (CylAxisDefect G' i τ')} {e : ↥F ≃ ↥F'}
    {σ : Cube → Bool} {W : Set HexVertex} {A D : Cube}
    (hm : AuxiliaryOwnerCollarMatch i e σ W A D)
    (hp : ∀ (x y : Cube), IsWCube W x → IsWCube W y →
      σ (x - A) ≠ τ (x - A) → σ (y - A) ≠ τ (y - A) →
      ∀ z ∈ nbhd2 {axisPlanePoint i x}, ∀ w ∈ nbhd2 {axisPlanePoint i y}, ∀ l : L,
        (w + axisProjection i (G l) = z ∨ w + axisProjection i (G' l) = z) → G l = G' l) :
    ownerCollarMembershipAgrees i e σ W A D := by
  intro d x hx hx' z hz
  rw [(hm d).1, (hm d).2.1]
  apply exists_congr
  intro y
  apply exists_congr
  intro w
  apply and_congr_right
  intro hy
  apply and_congr_right
  intro hw
  rw [QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.eq_iff_sub_mem]
  change (∃ l : L, axisProjection i (G l) = (z - axisProjection i A) - (w - axisProjection i A)) ↔
    (∃ l : L, axisProjection i (G' l) = (z - axisProjection i D) - (w - axisProjection i D))
  have cancel (v : Square) : z - v - (w - v) = z - w := by abel
  rw [cancel, cancel]
  apply exists_congr
  intro l
  constructor
  · intro hl
    rw [← hp x y hx hy.1 hx' hy.2.1 z hz w hw l (Or.inl (by rw [hl]; abel))]
    exact hl
  · intro hl
    rw [hp x y hx hy.1 hx' hy.2.1 z hz w hw l (Or.inr (by rw [hl]; abel))]
    exact hl

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- If two collar representatives of the copied history belong to the same
column on either side, their aligning period is in the common stabilizer.
The representatives may be taken near different changed cubes, including
in different owners of the same stage (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_historyCopy_with_collarPeriods
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support)
    (N : HoneycombTorusMatching Λ)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S₀)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let N' := N₀.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let φ := auxiliaryReference S₀
    let periods (i : Fin 3) (σ τ : Cube → Bool) :=
      ∀ (x y : Cube), IsWCube W x → IsWCube W y → σ x ≠ τ x → σ y ≠ τ y →
        ∀ z ∈ nbhd2 {axisPlanePoint i x}, ∀ w ∈ nbhd2 {axisPlanePoint i y}, ∀ l : Λ,
          (w + axisProjection i (auxiliaryPeriodMap S₀ l) = z ∨
            w + axisProjection i (matchingPeriodHom N' l) = z) →
          l ∈ P.componentStabilizer root ∧ auxiliaryPeriodMap S₀ l = matchingPeriodHom N' l
    ∃ X : AuxiliaryInterfaceHistory N₀,
      (∀ c, MeetsW W c →
        X.history.lower.intermediate (c - D) = T (c - A) ∧
        X.history.lower.finalSurface (c - D) = S (c - A) ∧
        X.history.interface (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ S X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I X.history.interface ∧
      (∃ e : ↥B.val.history.lower.outerDefects ≃ ↥X.history.lower.outerDefects,
        AuxiliaryOwnerCollarMatch 0 e T W A D) ∧
      (∃ e : ↥B.val.history.lower.innerDefects ≃ ↥X.history.lower.innerDefects,
        AuxiliaryOwnerCollarMatch 1 e S W A D) ∧
      (∃ e : ↥B.val.history.verticalDefects ≃ ↥X.history.verticalDefects,
        AuxiliaryOwnerCollarMatch 2 e I W A D) ∧
      periods 0 T φ ∧ periods 1 S T ∧ periods 2 I S := by
  intro N₀ N' a b A D W T S I φ periods
  obtain ⟨X, hcopy, hT, hS, hI, h₀, h₁, h₂⟩ :=
    auxiliaryNormalizedBlock_historyCopy_with_matchedCollars U s B P hP root hM hW
      N hN h₃M h₃N height
  let t := A - D
  have hA : diagProj A = 0 := by simp [A, diagProj]
  have meets (c : Cube) (hc : MeetsW W c) : MeetsW W (c + A) := by
    obtain ⟨j, hj⟩ := hc
    refine ⟨j, ?_⟩
    rw [hexTri_vertical _ _ hA]
    exact hj
  have hφ (c : Cube) (hc : MeetsW W c) : matchingSurface N' (c + t) = φ c := by
    have h := auxiliaryRootedReference_spin_eq_of_meets (S₀).planeMatching N' P hM hN
      root height (c + A) (meets c hc)
    change φ (c + A - A) = matchingSurface N' (c + A - D) at h
    rw [add_sub_cancel_right] at h
    simpa only [t, sub_eq_add_neg, add_assoc] using h.symm
  have shift (c : Cube) : c + A - D = c + t := by simp [t, sub_eq_add_neg, add_assoc]
  refine ⟨X, hcopy, hT, hS, hI, h₀, h₁, h₂, ?_, ?_, ?_⟩
  · intro x y hx hy hx' hy' z hz w hw l hl
    have hactive : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 0 ≠ 0 :=
      fun he => hx' (congrFun (B.val.outerStep.1 he) x)
    have hg := axisHeightGraph_of_antitone 0 φ
      (antitoneIn_of_isMonotoneSurface (auxiliaryReference_isMonotone S₀) 0)
      (auxiliaryReference_hasFiberEnds S₀ 0 hactive)
    exact collarPeriods_of_copy (S₀).planeMatching N' P hP hM hN root 0 hg
      (antitoneIn_of_isMonotoneSurface
        (isMonotoneSurface_of_monotone3 (matchingSurface_monotone N')) 0)
      (auxiliaryReference_periodic S₀) (matchingSurface_periodic N') hφ
      (auxiliaryNormalizedBlock_outerCollar_in_lift U s B P root hW h₃M hx hx' _
        (axisColumnDot_mem 0 φ _ hg _ z hz))
      (auxiliaryNormalizedBlock_outerCollar_in_lift U s B P root hW h₃M hy hy' _
        (axisColumnDot_mem 0 φ _ hg _ w hw)) l hl
  · intro x y hx hy hx' hy' z hz w hw l hl
    have hactive : lozengeCount (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).matching 1 ≠ 0 :=
      fun he => hx' (congrFun (B.val.innerStep.1 he) x)
    have hg := axisHeightGraph_of_antitone 1 T
      (sosBudget_hmsos_antitone T B.val.history.lower.intermediateHmsos)
      (B.val.innerStep.2 hactive).2.1
    have hc (c : Cube) (hw : MeetsW W c) :
        X.history.lower.intermediate (c + t) = T c := by
      have h := (hcopy (c + A) (meets c hw)).1
      rwa [shift, add_sub_cancel_right] at h
    exact collarPeriods_of_copy (S₀).planeMatching N' P hP hM hN root 1 hg
      (sosBudget_hmsos_antitone _ X.history.lower.intermediateHmsos)
      B.val.history.lower.intermediatePeriodic.1 X.history.lower.intermediatePeriodic.1 hc
      (auxiliaryNormalizedBlock_innerCollar_in_lift U s B P root hW hx hx' _
        (axisColumnDot_mem 1 T _ hg _ z hz))
      (auxiliaryNormalizedBlock_innerCollar_in_lift U s B P root hW hy hy' _
        (axisColumnDot_mem 1 T _ hg _ w hw)) l hl
  · intro x y hx hy hx' hy' z hz w hw l hl
    have hg := axisHeightGraph_of_antitone 2 S B.val.history.lower.finalSos
      (hasFiberEndsTwo_iff.mpr B.val.history.lower.finalPeriodic.2)
    have hc (c : Cube) (hw : MeetsW W c) :
        X.history.lower.finalSurface (c + t) = S c := by
      have h := (hcopy (c + A) (meets c hw)).2.1
      rwa [shift, add_sub_cancel_right] at h
    exact collarPeriods_of_copy (S₀).planeMatching N' P hP hM hN root 2 hg
      X.history.lower.finalSos B.val.history.lower.finalPeriodic.1 X.history.lower.finalPeriodic.1 hc
      (auxiliaryNormalizedBlock_thirdStageCollar_in_lift U s B P root hW hx hx' _
        (axisColumnDot_mem 2 S _ hg _ z hz))
      (auxiliaryNormalizedBlock_thirdStageCollar_in_lift U s B P root hW hy hy' _
        (axisColumnDot_mem 2 S _ hg _ w hw)) l hl

/-- In the actual copied history, every paired owner has the same collar
membership at any square represented near an anchored change of that stage
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_historyCopy_with_collarMembership
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support)
    (N : HoneycombTorusMatching Λ)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S₀)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let N' := N₀.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let φ := auxiliaryReference S₀
    ∃ X : AuxiliaryInterfaceHistory N₀,
      (∀ c, MeetsW W c →
        X.history.lower.intermediate (c - D) = T (c - A) ∧
        X.history.lower.finalSurface (c - D) = S (c - A) ∧
        X.history.interface (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ S X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I X.history.interface ∧
      (∃ e : ↥B.val.history.lower.outerDefects ≃ ↥X.history.lower.outerDefects,
        AuxiliaryOwnerCollarMatch 0 e T W A D ∧ ownerCollarMembershipAgrees 0 e T W A D) ∧
      (∃ e : ↥B.val.history.lower.innerDefects ≃ ↥X.history.lower.innerDefects,
        AuxiliaryOwnerCollarMatch 1 e S W A D ∧ ownerCollarMembershipAgrees 1 e S W A D) ∧
      (∃ e : ↥B.val.history.verticalDefects ≃ ↥X.history.verticalDefects,
        AuxiliaryOwnerCollarMatch 2 e I W A D ∧ ownerCollarMembershipAgrees 2 e I W A D) := by
  intro N₀ N' a b A D W T S I φ
  obtain ⟨X, hcopy, hT, hS, hI, ⟨e₀, he₀⟩, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩, h₀, h₁, h₂⟩ :=
    auxiliaryNormalizedBlock_historyCopy_with_collarPeriods U s B P hP root hM hW
      N hN h₃M h₃N height
  have anchored (x : Cube) (hx : IsWCube W x) : IsWCube W (x - A) := by
    intro j
    rw [sub_eq_add_neg, hexTri_vertical _ _ (by simp [A, diagProj])]
    exact hx j
  have period {i : Fin 3} {σ τ : Cube → Bool}
      (h : ∀ (x y : Cube), IsWCube W x → IsWCube W y → σ x ≠ τ x → σ y ≠ τ y →
        ∀ z ∈ nbhd2 {axisPlanePoint i x}, ∀ w ∈ nbhd2 {axisPlanePoint i y}, ∀ l : Λ,
          (w + axisProjection i (auxiliaryPeriodMap S₀ l) = z ∨
            w + axisProjection i (matchingPeriodHom N' l) = z) →
          l ∈ P.componentStabilizer root ∧ auxiliaryPeriodMap S₀ l = matchingPeriodHom N' l) :
      ∀ x y, IsWCube W x → IsWCube W y → σ (x - A) ≠ τ (x - A) → σ (y - A) ≠ τ (y - A) →
        ∀ z ∈ nbhd2 {axisPlanePoint i x}, ∀ w ∈ nbhd2 {axisPlanePoint i y}, ∀ l : Λ,
          (w + axisProjection i (auxiliaryPeriodMap S₀ l) = z ∨
            w + axisProjection i (matchingPeriodHom N' l) = z) →
          auxiliaryPeriodMap S₀ l = matchingPeriodHom N' l := by
    intro x y hx hy hx' hy' z hz w hw l hl
    refine (h (x - A) (y - A) (anchored x hx) (anchored y hy) hx' hy' _
      ((axisCollar_sub_mem_iff i x A z).mpr hz) _
      ((axisCollar_sub_mem_iff i y A w).mpr hw) l ?_).2
    rcases hl with hl | hl
    · left
      rw [sub_add_eq_add_sub, hl]
    · right
      rw [sub_add_eq_add_sub, hl]
  exact ⟨X, hcopy, hT, hS, hI,
    ⟨e₀, he₀, ownerCollarMembership_of_periods he₀ (period h₀)⟩,
    ⟨e₁, he₁, ownerCollarMembership_of_periods he₁ (period h₁)⟩,
    ⟨e₂, he₂, ownerCollarMembership_of_periods he₂ (period h₂)⟩⟩

end TiltedIsing.Impl.RG
