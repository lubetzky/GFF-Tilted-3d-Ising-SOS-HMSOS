-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledStopping
public import TiltedIsing.Impl.Transfer.HmsosGuardedRgPorts
import TiltedIsing.Impl.Transfer.CofinalCoefficientRgApplications

/-! # The common physical UV grids along a cofinal family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Filter

/-- A fixed cutoff comparison can use arbitrarily large admitted tori at
each active inverse temperature on a nonempty prescribed compact slope
set. The sequence is available for any slope parameter of the enlarged
family, since its torus carrier is common (Theorem 5.1 [`thm:coefficient-rg`]). -/
theorem hmsosI103SampledTori_large_of_nonempty
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (hne : K.Nonempty) :
    ∀ (β : ℝ) (N : ℕ), ∃ T ∈ ((FH K hK).slice β).tori, N ≤ (T.scale : ℕ) := by
  obtain ⟨⟨x, y⟩, hxy⟩ := hne
  obtain ⟨β', _, T, hT, hscale⟩ := (hmsosCoefficientRgFamily_cofinal_of_mem K hK hxy).exists
  intro β N
  obtain ⟨k, hk⟩ := (hscale.eventually_ge_atTop N).exists
  exact ⟨T k, hT k, hk⟩

/-- At one physical fast member, the nearest-mode construction gives a
cofinal family of ultraviolet charts on the exact inverse-character
grid. Its first size cutoff precedes the moving chart, and the caller
can add the size cutoff of the two UV comparisons before taking the limit
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosI103SampledUVCoordinates_of_largeTori
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (hTori : ∀ N : ℕ, ∃ T ∈ F.tori, N ≤ (T.scale : ℕ))
    (B sMin sep : ℝ) (hB : 0 < B) (hs : 0 < sMin) (hsep : 0 < sep) :
    ∃ N₀ : ℕ, ∀ (Nuv : ℕ) (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
      (A : DressedDispersionSourceFastFamily)
      (z : DressedSourceParameter A.s₀.val A.bStar),
      (∀ ν, D.shell.p ν = physicalDispersionPointCoordinates (sourceFastSetup A z) ν) →
      adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff (sourceFastSetup A z) →
      Real.sqrt 2 * ‖D.A.toContinuousLinearMap‖ * ((2 * Real.pi) * F.shapeConstant) ≤ B →
      sMin ≤ infraredScale D.shell 0 →
      sep ≤ dist (rgFourierProjection (D.shell.p 0)) (rgFourierProjection (D.shell.p 1)) →
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
      (∀ j, 0 < R.Z j) →
      ∀ y : Fin 3 → ℂ, ∃ T : ℕ → RGTorusShape,
        (∀ v, T v ∈ F.tori) ∧ (∀ v, max N₀ Nuv ≤ (T v).scale) ∧
        Tendsto (fun v => ((T v).scale : ℝ)) atTop atTop ∧
        ∃ S : ∀ v, LastModeMovingCoordinates (T v) y,
          ∀ v, (⟨(S v).family, (S v).member⟩ : Σ A' : DressedDispersionSourceFastFamily,
            DressedSourceParameter A'.s₀.val A'.bStar) = ⟨A, z⟩ := by
  obtain ⟨N₀, hstop⟩ := lastMode_exists_sampledStop_of_uniformGeometry F.shapeConstant B sMin sep hB hs hsep
  refine ⟨N₀, ?_⟩
  intro Nuv D H A z hCenter hCut hGeom hScale hSep R hZ y
  choose T hT hlarge using fun n : ℕ => hTori (max (max N₀ Nuv) n)
  have hsize (n : ℕ) : n ≤ ((T n).scale : ℕ) := (le_max_right _ _).trans (hlarge n)
  have hsize₀ (n : ℕ) : N₀ ≤ ((T n).scale : ℕ) :=
    (le_max_left N₀ Nuv).trans ((le_max_left _ _).trans (hlarge n))
  have hsizeuv (n : ℕ) : max N₀ Nuv ≤ ((T n).scale : ℕ) :=
    (le_max_left _ _).trans (hlarge n)
  have hInf : Tendsto (fun n => ((T n).scale : ℕ)) atTop atTop :=
    tendsto_atTop.mpr fun n => (eventually_ge_atTop n).mono fun m hm => hm.trans (hsize m)
  have hCoordinates (n : ℕ) : ∃ S : LastModeMovingCoordinates (T n) y,
      (⟨S.family, S.member⟩ : Σ A' : DressedDispersionSourceFastFamily,
        DressedSourceParameter A'.s₀.val A'.bStar) = ⟨A, z⟩ := by
    obtain ⟨S, hS, _⟩ := hstop D H A z hCenter hCut hGeom hScale hSep hZ (T n)
      (F.bounded_shape (T n) (hT n)) (hsize₀ n) y
    exact ⟨S, hS⟩
  choose S hS using hCoordinates
  exact ⟨T, hT, hsizeuv, (tendsto_natCast_atTop_atTop (R := ℝ)).comp hInf, S, hS⟩

end TiltedIsing.Impl.Transfer
