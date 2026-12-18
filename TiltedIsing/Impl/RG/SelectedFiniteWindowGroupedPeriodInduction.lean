-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCutoffRecurrence
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedKineticPassage
import TiltedIsing.Impl.RG.SelectedFiniteWindowMovingPlaneWordStep

/-! # Physical-period passage of the grouped cutoff recurrence -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- Once the native kinetic read is identified on each generated grouped
prefix, the same word prices pass the signed kinetic read and the moving
Taylor branches through the real-period limit. -/
theorem selectedStagedRatioPeriod_of_groupedNativeKinetic
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ Γ θ : ℝ, 0 < κ₀ ∧ 1 ≤ Γ ∧ 0 < θ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (κ A : ℝ),
        0 < κ → κ ≤ κ₀ → 16*Real.sqrt Γ ≤ A →
      ∀ (Z : ℕ → ℝ → ℂ) (V : ℕ → ℝ → SelectedPlaneWords)
        (M : ℕ → PlaneInputIndex → ℝ≥0∞) (E : ℕ → (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞)
        (seed : ∀ q : SectorWord 0, VM q.1 0),
      let D := packet7C3SelectedChart P i
      let n := nativeStepRatio D (g : ℂ)
      let word (U : SelectedPlaneWords) (q : SelectedScalarInputWord) := U q.1.val 0 q.2 Fin.elim0
      let mass (j : ℕ) {f : ℕ} (μ : VM f 0) :=
        ∫⁻ x, referencePlanar_steinerWeight κ (stagedScale j • x) ∂μ.variation
      let atom (j : ℕ) (z Z : ℂ) (U : SelectedPlaneWords) (l : NativePositionLocalLabel 0) :=
        (∑' p, finiteWindowGroupedPlaneOrdinaryContact D z (1+Z) j U l p) - finiteWindowKineticContacts Z 0 l
      let read (j : ℕ) (z : ℂ) (U : SelectedPlaneWords) :=
        -(∑' p, finiteWindowGroupedKineticPlaneRead D z j U p) / ((packet7C3Parameters D).sqrtDisc : ℂ)
      let asWords := finiteWindowOrdinaryAsPlaneWords
      (∀ j q, M j q < ⊤) →
      (∀ j, (∑' q, envelopeActivity A 1 j (M j) q) < ⊤ ∧
        ENNReal.ofReal θ * (2 * ∑' q, envelopeActivity A 1 j (M j) q) ≤ (2 : ℝ≥0∞)⁻¹ ∧
        (∑' p, E j p) < ⊤) →
      Tendsto (Z 0) atTop (𝓝 (n 0)) → Tendsto (Z 1) atTop (𝓝 (n 1)) →
      (∀ q, Tendsto (fun L => mass 0 (word (V 0 L) q - word (asWords seed) q)) atTop (𝓝 0)) →
      (∀ j, ∀ᶠ L : ℝ in atTop, ‖Z j L‖ ≤ 1/201 ∧
        (∀ q, mass j (word (V j L) q) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩) ∧
        (0 < j → Z (j+1) L = read j (Z j L) (V j L) ∧
          ∀ p, ‖finiteWindowGroupedKineticPlaneRead D (Z j L) j (V j L) p‖ₑ ≤ E j p)) →
      (∀ j, ∀ᶠ L : ℝ in atTop, ∃ v : ∀ q : SectorWord 0, VM q.1 0,
        StagedOrdinaryGroupedPlaneStep D (Z j L) (1+Z (j+1) L) j (V j L)
          (atom j (Z j L) (Z (j+1) L) (V j L)) v ∧
        ∀ q : SelectedScalarInputWord, word (asWords v) q = word (V (j+1) L) q) →
      (∀ j, 0 < j → ∀ X : ℕ → ∀ q : SectorWord 0, VM q.1 0,
        X 0 = seed →
        (∀ k < j, StagedOrdinaryGroupedPlaneStep D (n k) (1+n (k+1)) k (asWords (X k))
          (atom k (n k) (n (k+1)) (asWords (X k))) (X (k+1))) →
        (∀ k ≤ j, ∀ q, mass k (word (asWords (X k)) q) ≤ M k ⟨q.1.val,0,q.2,Fin.elim0⟩) →
        n (j+1) = read j (n j) (asWords (X j))) →
      ∀ j, Tendsto (Z j) atTop (𝓝 (n j)) := by
  classical
  obtain ⟨κMove,Γ,θ,hκMove,hΓ,hθ,HM⟩ := selectedStagedPlaneWordLimit_succ_of_movingWords P
  obtain ⟨κRead,hκRead,HK⟩ := finiteWindowGroupedKineticPlaneRead_tendsto_of_wordVariation P
  refine ⟨min κMove κRead,Γ,θ,lt_min hκMove hκRead,hΓ,hθ,?_⟩
  intro i g κ A hκ hκcap hA Z V M E seed D n word mass atom read asWords
    hM hPrice hZ0 hZ1 hSeed hBounds hSteps hNative
  let price (j : ℕ) (X : ∀ q : SectorWord 0, VM q.1 0) :=
    ∀ q : SelectedScalarInputWord, mass j (word (asWords X) q) ≤ M j ⟨q.1.val,0,q.2,Fin.elim0⟩
  let compare (j : ℕ) (X : ∀ q : SectorWord 0, VM q.1 0) :=
    ∀ q : SelectedScalarInputWord,
      Tendsto (fun L => mass j (word (V j L) q - word (asWords X) q)) atTop (𝓝 0)
  let step (j : ℕ) (X Y : ∀ q : SectorWord 0, VM q.1 0) :=
    StagedOrdinaryGroupedPlaneStep D (n j) (1+n (j+1)) j (asWords X)
      (atom j (n j) (n (j+1)) (asWords X)) Y
  have hPriceLimit (j : ℕ) (X : ∀ q : SectorWord 0, VM q.1 0) (hX : compare j X) :
      price j X := fun q => weightedVariationMass_le_of_fixedWordLimit _ (fun L => word (V j L) q)
    _ _ ((hBounds j).mono fun _ h => h.2.1 q) (hX q)
  have hNativeNorm (j : ℕ) (hz : Tendsto (Z j) atTop (𝓝 (n j))) : ‖n j‖ ≤ 1/201 :=
    le_of_tendsto hz.norm ((hBounds j).mono fun _ h => h.1)
  have hStepChoice (j : ℕ) :
      ∃ v : ℝ → ∀ q : SectorWord 0, VM q.1 0, ∀ᶠ L : ℝ in atTop,
        StagedOrdinaryGroupedPlaneStep D (Z j L) (1+Z (j+1) L) j (V j L)
          (atom j (Z j L) (Z (j+1) L) (V j L)) (v L) ∧
        ∀ q : SelectedScalarInputWord, word (asWords (v L)) q = word (V (j+1) L) q := by
    let good L (v : ∀ q : SectorWord 0, VM q.1 0) :=
      StagedOrdinaryGroupedPlaneStep D (Z j L) (1+Z (j+1) L) j (V j L)
        (atom j (Z j L) (Z (j+1) L) (V j L)) v ∧
        ∀ q : SelectedScalarInputWord, word (asWords v) q = word (V (j+1) L) q
    refine ⟨fun L => if h : ∃ v, good L v then h.choose else 0,?_⟩
    filter_upwards [hSteps j] with L hL
    have h : ∃ v, good L v := hL
    simpa only [dif_pos h] using h.choose_spec
  have hAdvance (j : ℕ) (hpos : 0 < j) (X : ℕ → ∀ q : SectorWord 0, VM q.1 0)
      (hX₀ : X 0 = seed) (hStep : ∀ k < j, step k (X k) (X (k+1))) (hMass : ∀ k ≤ j, price k (X k))
      (hX : compare j (X j)) (hz : Tendsto (Z j) atTop (𝓝 (n j))) :
      Tendsto (Z (j+1)) atTop (𝓝 (n (j+1))) := by
    have hn : ‖n j‖ ≤ 1/4 := (hNativeNorm j hz).trans (by norm_num)
    have hT := HK i (g : ℂ) j κ hκ (hκcap.trans (min_le_right ..)) atTop (Z j) (n j)
      (V j) (asWords (X j)) (fun q => M j ⟨q.1.val,0,q.2,Fin.elim0⟩) (E j)
      hn hn hz ((hBounds j).mono fun _ h => h.1.trans (by norm_num)) (fun q => hM _ _)
      (hMass j le_rfl) ((hBounds j).mono fun _ h => h.2.1) hX (hPrice j).2.2.ne
      ((hBounds j).mono fun _ h => (h.2.2 hpos).2)
    have hSum : Tendsto (fun L => read j (Z j L) (V j L)) atTop
        (𝓝 (read j (n j) (asWords (X j)))) :=
      hT.2.1.neg.div_const _
    rw [← hNative j hpos X hX₀ hStep hMass] at hSum
    exact hSum.congr' ((hBounds j).mono fun _ h => (h.2.2 hpos).1.symm)
  have hInd (j : ℕ) : ∃ X : ℕ → ∀ q : SectorWord 0, VM q.1 0,
      X 0 = seed ∧ (∀ k < j, step k (X k) (X (k+1))) ∧
      (∀ k ≤ j, price k (X k)) ∧ compare j (X j) ∧
      Tendsto (Z j) atTop (𝓝 (n j)) ∧ Tendsto (Z (j+1)) atTop (𝓝 (n (j+1))) := by
    induction j with
    | zero =>
      refine ⟨fun _ => seed,rfl,fun k h => (Nat.not_lt_zero k h).elim,?_,hSeed,hZ0,hZ1⟩
      intro k hk
      have hk₀ : k = 0 := by omega
      subst k
      exact hPriceLimit 0 seed hSeed
    | succ j ih =>
      obtain ⟨X,hX₀,hStep,hMass,hX,hz,hZ⟩ := ih
      obtain ⟨u,hu⟩ := hStepChoice j
      obtain ⟨x,hStep',hNext⟩ := HM i j κ A hκ (hκcap.trans (min_le_left ..)) hA atTop
        (Z j) (Z (j+1)) (n j) (n (j+1)) (V j) (asWords (X j)) u (M j) (hM j)
        (hPrice j).1 (hPrice j).2.1 (hNativeNorm j hz) (hNativeNorm (j+1) hZ) hz hZ
        (((hBounds j).and (hBounds (j+1))).mono fun _ h => ⟨h.1.1,h.2.1⟩)
        (hMass j le_rfl) ((hBounds j).mono fun _ h => h.2.1) hX (hu.mono fun _ h => h.1)
      have hCompare : compare (j+1) x := fun q => (hNext q).congr'
        (hu.mono fun L h => by
          change mass (j+1) (word (asWords (u L)) q - word (asWords x) q) =
            mass (j+1) (word (V (j+1) L) q - word (asWords x) q)
          rw [h.2 q])
      let X' := Function.update X (j+1) x
      have hOld (k : ℕ) (hk : k ≤ j) : X' k = X k :=
        Function.update_of_ne (by omega) _ _
      have hNew : X' (j+1) = x := Function.update_self _ _ _
      have hSeed' : X' 0 = seed := (hOld 0 (Nat.zero_le _)).trans hX₀
      have hStepNew (k : ℕ) (hk : k < j+1) : step k (X' k) (X' (k+1)) := by
        rw [hOld k (by omega)]
        by_cases h : k < j
        · rw [hOld (k+1) (by omega)]
          exact hStep k h
        · have hkj : k = j := by omega
          subst k
          rw [hNew]
          exact hStep'
      have hMassNew (k : ℕ) (hk : k ≤ j+1) : price k (X' k) := by
        by_cases h : k ≤ j
        · rw [hOld k h]
          exact hMass k h
        · have hkj : k = j+1 := by omega
          subst k
          rw [hNew]
          exact hPriceLimit _ _ hCompare
      have hCmp' : compare (j+1) (X' (j+1)) := by rwa [hNew]
      exact ⟨X',hSeed',hStepNew,hMassNew,hCmp',hZ,hAdvance (j+1) (Nat.succ_pos _)
        X' hSeed' hStepNew hMassNew hCmp' hZ⟩
  exact fun j => (hInd j).choose_spec.2.2.2.2.1

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
