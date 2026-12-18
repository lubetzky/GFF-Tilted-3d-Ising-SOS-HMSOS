-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Scalar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Curvature
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes
import TiltedIsing.Impl.RG.InfraredTorusSpectralCounting
import Mathlib.Tactic

/-! # Outgoing absorption on the physical finite grid -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Weak51

noncomputable section

/-- A nearest representative in each shifted flavor grid. The selected
indices stay out of the normalized determinant, including in a tie. -/
def GridModes.IsPhysicalT2Nearest {n : ℕ} (F : GridModes n) (selected : Fin 2 → Fin n) : Prop :=
  haveI _sites := F.sites
  let q i := finiteVolumeBBFGridMomentum F.period F.twist (F.index i)
  (∀ w, (F.index (selected w)).1 = w) ∧
    ∀ i, momentumNorm (q (selected (F.index i).1)) ≤ momentumNorm (q i)

/-- The actual finite shifted grid has a nearest representative in each flavor. -/
theorem physicalT2_existsNearest {n : ℕ} (F : GridModes n) :
    ∃ selected : Fin 2 → Fin n, F.IsPhysicalT2Nearest selected := by
  haveI _sites := F.sites
  let q i := finiteVolumeBBFGridMomentum F.period F.twist (F.index i)
  let S (w : Fin 2) := Finset.univ.filter fun i : Fin n => (F.index i).1 = w
  have hS (w : Fin 2) : (S w).Nonempty := by
    refine ⟨F.index.symm (w, 1), ?_⟩
    simp [S]
  have hmin w := (S w).exists_min_image (fun i => momentumNorm (q i)) (hS w)
  choose k hk hbest using hmin
  refine ⟨k, (fun w => (Finset.mem_filter.mp (hk w)).2), ?_⟩
  intro i
  exact hbest (F.index i).1 i (by simp [S])

/-- Keep precisely the modes with nonzero remaining cutoff after deleting
the two selected representatives. -/
def physicalT2RegularModes {n : ℕ} (F : GridModes n)
    (selected : Fin 2 → Fin n) (j : ℕ) : Finset (Fin n) :=
  haveI _sites := F.sites
  let q i := finiteVolumeBBFGridMomentum F.period F.twist (F.index i)
  (coefficientRgRetainedCutoffModes F.chart j q) \ Finset.univ.image selected

/-- Absorb the outgoing kinetic term on the unselected remaining modes
of the same physical grid, before changing field units (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]).
The selected indices never enter a covariance inverse in this equality. -/
theorem physicalT2_gridGaussianAbsorption_of_caps (support : ℝ) (hsupport : 0 < support) :
    ∃ cap > 0, ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      ∀ (i : W.weights) (y : DressedSourceParameter s.val b)
        {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
        (j : ℕ) (V : JetKernel (movingNativeChart (P.O i y)).shell.p),
        let A := movingNativeChart (P.O i y)
        let F := physicalKernelGrid G A
        letI _sites := F.sites
        let h := (PhysicalT2BulkHistory.state A V (j+1)).1
        let z := physicalShellRatio h
        let Z := criticalComplexCumulativeNormalization z j
        (∀ k, ‖(h k).2‖ ≤ 1/4) →
        ∀ (selected : Fin 2 → Fin G.modes), F.IsPhysicalT2Nearest selected →
          let S := physicalT2RegularModes F selected (j+1)
          let tag i := ((F.index i).1, finiteVolumeBBFGridMomentum F.period F.twist (F.index i))
          let M := S.image tag
          ∃ enum : Fin S.card ≃ M, ∀ J : Algebra S.card,
            let q k := (enum k).val.2
            let w k := (enum k).val.1
            let L k := linearDispersion A.shell (w k) (q k)
            let E k := localDispersion A.shell (w k) (q k) - L k
            let χ k := (nativeAdaptedInfraredCutoff A (j+1) (q k) : ℂ)
            let K₀ := movingSlowQuadraticKernel (fun k => L k + E k / Z) χ
            let K₁ := movingSlowQuadraticKernel (fun k => (1+z (j+1)*χ k)*L k + E k / Z) χ
            let J₀ := J * bilinearExp S.card (movingSlowJetKernel (fun k => z (j+1) * L k))
            berezin S.card (J₀ * bilinearExp S.card K₀) =
              berezin S.card (J * bilinearExp S.card K₁) ∧
            K₀.det ≠ 0 ∧ K₁.det ≠ 0 ∧
            K₁.det / K₀.det = physicalKineticGaussianFactor A (j+1) (z (j+1)) Z M ∧
            movingSlowGaussianDensity K₀ J₀ =
              physicalKineticGaussianFactor A (j+1) (z (j+1)) Z M * movingSlowGaussianDensity K₁ J
    := by
  obtain ⟨cap, hcap, hCurv⟩ := physicalT2_remainingCurvature_of_member support hsupport
  refine ⟨cap, hcap, ?_⟩
  intro W s b P hs i y T G j V A F h z Z hh selected hSel S tag M
  haveI physicalT2GridSites := F.sites
  let q (k : Fin G.modes) := finiteVolumeBBFGridMomentum F.period F.twist (F.index k)
  have hInject : Function.Injective tag := by
    intro k k' he
    have hw₀ := congrArg (fun x : Fin 2 × (ℝ × ℝ) => x.1) he
    have hm₀ := congrArg (fun x : Fin 2 × (ℝ × ℝ) => x.2) he
    have hw : (F.index k).1 = (F.index k').1 := hw₀
    have hm : q k = q k' := hm₀
    apply F.index.injective
    refine Prod.ext hw ?_
    apply infraredShiftedCharacter_momentum_injective F.period (F.twist (F.index k).1)
      (F.unitary (F.index k).1)
    change infraredCharacterMomentum (infraredShiftedCharacter F.period (F.twist (F.index k).1)
      (F.index k).2) =
      infraredCharacterMomentum (infraredShiftedCharacter F.period (F.twist (F.index k).1)
        (F.index k').2)
    simpa only [q, finiteVolumeBBFGridMomentum, ← hw] using hm
  have hz (k : ℕ) : ‖z k‖ ≤ 1/4 := by
    by_cases hk : k ≤ j+1
    · simpa only [z, physicalShellRatio, dite_eq_left hk] using hh ⟨k, Nat.lt_succ_of_le hk⟩
    · simp [z, physicalShellRatio, hk]
  have hModes (m : Fin 2 × (ℝ × ℝ)) (hm : m ∈ M) :
      m.2 ≠ 0 ∧ nativeAdaptedInfraredCutoff A (j+1) m.2 ≠ 0 ∧
      ‖(localDispersion A.shell m.1 m.2 - linearDispersion A.shell m.1 m.2) / Z‖ ≤
        ‖linearDispersion A.shell m.1 m.2‖ / 4 := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    have hUnselected := (Finset.mem_sdiff.mp hk).2
    have hq : q k ≠ 0 := by
      intro hzero
      let k₀ := selected (F.index k).1
      have hL : momentumNorm (q k₀) ≤ momentumNorm (q k) := hSel.2 k
      have hzero₀ : q k₀ = 0 := by
        have hh := (momentumProductNorm_le (q k₀)).trans hL
        rw [hzero, show momentumNorm (0 : ℝ × ℝ) = 0 by simp [momentumNorm]] at hh
        exact norm_le_zero_iff.mp hh
      have hsame : tag k₀ = tag k :=
        Prod.ext (hSel.1 (F.index k).1) (hzero₀.trans hzero.symm)
      have hk₀ := hInject hsame
      exact hUnselected (Finset.mem_image.mpr ⟨(F.index k).1, Finset.mem_univ _, hk₀⟩)
    have hχ : nativeAdaptedInfraredCutoff A (j+1) (q k) ≠ 0 :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2
    exact ⟨hq, hχ, hCurv W s b P hs i y z hz j (tag k).1 (q k) hχ⟩
  have hCard : Fintype.card M = S.card :=
    (Fintype.card_coe M).trans (Finset.card_image_of_injective S hInject)
  let enum : Fin S.card ≃ M := (Fintype.equivFinOfCardEq hCard).symm
  refine ⟨enum, fun J => ?_⟩
  exact physicalT2_gaussianAbsorption A j (z (j+1)) Z M enum (hz (j+1)) hModes J

end
end TiltedIsing.Impl.RG.Packet3
