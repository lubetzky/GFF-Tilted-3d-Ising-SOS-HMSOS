-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSingletonTranslation
import all TiltedIsing.Impl.RG.DensityWardUVTransferSum
import all TiltedIsing.Impl.RG.DensityWardUVMarkHolomorphy
import TiltedIsing.Impl.RG.DensityWardComplexUVMarkLimits

public section

open Filter Finset Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

private theorem wardUVMarkLimit_eigen
    {m : ℕ} (F : Alg m →ₐ[ℂ] Alg m) (a : ℂ) (X : ℤ → Alg m)
    (hX : ∀ u, ∃ z, Tendsto (fun N => (basis m).coord u (X N)) atTop (𝓝 z))
    (hF : ∀ᶠ N in atTop, F (X N) = a • X N) :
    F (packet7C3UVMarkLimit X) = a • packet7C3UVMarkLimit X := by
  classical
  let Y := packet7C3UVMarkLimit X
  have hLim (u : Finset (Fin (4*m))) :
      Tendsto (fun N => (basis m).coord u (X N)) atTop (𝓝 ((basis m).coord u Y)) := by
    obtain ⟨z, hz⟩ := hX u
    change Tendsto _ _ (𝓝 ((basis m).coord u (packet7C3UVMarkLimit X)))
    rwa [coord_wardUVMarkLimit, hz.limUnder_eq]
  apply (basis m).repr.injective
  ext u
  change (basis m).coord u (F Y) = (basis m).coord u (a • Y)
  let f := ((basis m).coord u).comp F.toLinearMap
  have hsum (Z : Alg m) :
      (∑ v, (basis m).coord v Z * f (basis m v)) = f Z := by
    calc
      _ = f (∑ v, (basis m).repr Z v • basis m v) := by
        simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
      _ = _ := congrArg f ((basis m).sum_repr Z)
  have hf : Tendsto (fun N => f (X N)) atTop (𝓝 (f Y)) := by
    simpa only [hsum] using
      (tendsto_finsetSum Finset.univ (fun v _ => (hLim v).mul_const (f (basis m v))))
  have ha : Tendsto (fun N => (basis m).coord u (a • X N)) atTop
      (𝓝 ((basis m).coord u (a • Y))) := by
    simp only [map_smul, smul_eq_mul]
    exact (hLim u).const_mul a
  exact tendsto_nhds_unique hf (ha.congr' (hF.mono fun N hN =>
    (congrArg ((basis m).coord u) hN).symm))

private theorem wardAbsorbedSingleton_zero_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L T : ℝ) (hL : 0 < L)
    (w₁ w₂ : ℤˣ) (p q : ℤ × ℤ) (x : ℝ × ℝ) :
    let c := packet7InitialRadius D
    let U := nativeOrdinaryTranslate c L T x
    let a := finiteWindowTransferCharacter T x p
    let b := finiteWindowTransferCharacter T x q
    let V N := (packet7C3WardUVWeight D g L N w₁ w₂ (Pi.single p 1) (Pi.single q 1)).normalizedMarks
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂ (Pi.single p 1) (Pi.single q 1) 0
    (∀ u, ∃ z, Tendsto (fun N => (basis _).coord u (V N).2.2) atTop (𝓝 z)) →
    (∀ u, ∃ z, Tendsto (fun N => (basis _).coord u (V N).1) atTop (𝓝 z)) →
    (∀ u, ∃ z, Tendsto (fun N => (basis _).coord u (V N).2.1) atTop (𝓝 z)) →
    U A.1 = a • A.1 ∧ U A.2.1 = b • A.2.1 ∧ U A.2.2 = (a*b) • A.2.2 := by
  intro c U a b V A hJoint hLeft hRight
  dsimp only [A, packet7C3WardAbsorbedMarks]
  refine ⟨?_, ?_, ?_⟩
  · have he := wardUVMarkLimit_eigen U a (fun N => (V N).1) hLeft
    apply he
    filter_upwards [eventually_le_nativeUVRadius c] with N hN
    exact (wardUVNormalizedMarks_translate D g L T hL N hN w₁ w₂ p q x).1
  · have he := wardUVMarkLimit_eigen U b (fun N => (V N).2.1) hRight
    apply he
    filter_upwards [eventually_le_nativeUVRadius c] with N hN
    exact (wardUVNormalizedMarks_translate D g L T hL N hN w₁ w₂ p q x).2.1
  · have he := wardUVMarkLimit_eigen U (a*b) (fun N => (V N).2.2) hJoint
    apply he
    filter_upwards [eventually_le_nativeUVRadius c] with N hN
    exact (wardUVNormalizedMarks_translate D g L T hL N hN w₁ w₂ p q x).2.2

/-- The finite-volume singleton shells retain their ordered transfer
characters after removal of the UV cutoff and through every absorbed shell. -/
theorem selectedWardAbsorbedSingleton_translate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) δ, ∀ (w₁ w₂ : ℤˣ)
        (p q : ℤ × ℤ) (j : ℕ) (x : ℝ × ℝ),
        let T := c/2*L
        let Z := (packet7C3WardAbsorbedWeight D g L j
          (packet7C3WardAbsorbedMarks D g L w₁ w₂ (Pi.single p 1) (Pi.single q 1) j)).mixedLog
        nativeOrdinaryTranslate c L T x Z =
          (finiteWindowTransferCharacter T x p * finiteWindowTransferCharacter T x q) • Z := by
  let lo := s.val / (4 * (1 + b * s.val))
  let K := Icc lo (1/2)
  have hlo : 0 < lo := by
    unfold lo
    positivity [s.property, P.hb]
  have hK : K ⊆ Ioi 0 := fun _ hz => hlo.trans_le hz.1
  obtain ⟨δ, hδ, hUV⟩ := wardUVWeight_normalizedMarks_coord_tendsto_on_compact_complex
    K isCompact_Icc hK (s.val^2) (sq_pos_of_pos s.property)
  obtain ⟨d, hd, hOrd⟩ := selectedOrdinaryInput_translate P
  refine ⟨min δ d, lt_min hδ hd, ?_⟩
  intro i D c
  have hDisc : s.val^2 ≤ (packet7C3Parameters D).discriminant := by
    rw [← (packet7C3Parameters D).sqrtDisc_sq]
    exact pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) _
  have hc := packet7InitialRadius_half_pos D
  filter_upwards [hUV D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2 hDisc,
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1/(c/2))]
    with L hUVL hL hSide
  intro g hg w₁ w₂ p q j x
  have hSide' : 1 ≤ c/2*L := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hSide
  have hg' : ‖g‖ < d := (mem_ball_zero_iff.mp hg).trans_le (min_le_right ..)
  apply wardAbsorbedSingleton_translate_of_seed D g L (c/2*L) w₁ w₂ p q j x
  · exact fun k z => hOrd i g hg' L hL hSide' k z _ x
  obtain ⟨J₁, hJ₁, hEq₁⟩ := wardPeriodizedFourier_singleProfile D hL p
  obtain ⟨J₂, hJ₂, hEq₂⟩ := wardPeriodizedFourier_singleProfile D hL q
  have hProfiles (k : Fin 2) : HasCompactSupport ((![J₁,J₂] : Fin 2 → (ℝ × ℝ) → ℂ) k) := by
    fin_cases k
    · exact hJ₁
    · exact hJ₂
  have hMarks := hUVL ![w₁,w₂] ![J₁,J₂] hProfiles g (ball_subset_ball (min_le_left ..) hg)
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hEq₁, hEq₂] at hMarks
  exact wardAbsorbedSingleton_zero_translate D g L (c/2*L) hL w₁ w₂ p q x
    hMarks.1 hMarks.2.1 hMarks.2.2

end TiltedIsing.Impl.Reference.Packet7R1
