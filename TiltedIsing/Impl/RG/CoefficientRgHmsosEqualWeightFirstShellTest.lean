-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightSlopeIndex
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridTests
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridBasis
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import TiltedIsing.Impl.RG.JetKernelLocalSymbols
import Mathlib.Tactic

/-! # The first bilinear test on the symmetric HMSOS tori -/

public section

namespace TiltedIsing.Impl.RG

open Filter Grassmann Lozenge
open scoped Topology

/-- The plus-flavor zero-jet bilinear has a test on each sufficiently
large admitted symmetric HMSOS torus in a cofinal sequence. Its black
and white generators use the same reciprocal character and both survive
the shell-zero successor projection (Theorem 5.17 [`thm:conditional-renormalized-trees`]). The same mode can be used in both finite class
representatives so their exterior-coordinate normalization agrees. -/
theorem hmsosEqualWeight_firstShell_activePlusBilinear_of_cofinal
    (T : ℕ → RGTorusShape) (hT : ∀ v, T v ∈ hmsosEqualWeightSlopeSlice.tori)
    [∀ v, Fintype ((ℤ × ℤ) ⧸ rgPeriodLattice (T v).basis)]
    (hscale : Tendsto (fun v => ((T v).scale : ℝ)) atTop atTop)
    (θ : ℕ → AddChar (ℤ × ℤ) ℂ) (hθ : ∀ v x, ‖θ v x‖ = 1)
    (D : AdaptedInfraredCutoffData) (d : ℕ → ℕ)
    (grid : ∀ v, Fin (d v) ≃ FiniteVolumeBBFGrid (rgPeriodLattice (T v).basis)) :
    ∃ χ : ∀ v, AddChar ((ℤ × ℤ) ⧸ rgPeriodLattice (T v).basis) ℂ,
      let Γ v := rgPeriodLattice (T v).basis
      let q v := finiteVolumeBBFGridMomentum (Γ v) (finiteVolumeBBFFlavorTwist D.shell.p (θ v))
      let α := jetQuadraticLabels 0
      Tendsto (fun v => q v (0, χ v)) atTop (𝓝 0) ∧
      ∀ᶠ v in atTop,
        let f : Fin 2 → Fin 4 × AddChar ((ℤ × ℤ) ⧸ Γ v) ℂ := fun i => (α i, χ v)
        Function.Injective f ∧
        (∑ i, infraredPhysicalMomenta D.shell.p α
          (fun i => q v (infraredLabelFlavor (f i).1, (f i).2)) i) = 0 ∧
        ∀ i, (grid v).symm (infraredLabelFlavor (f i).1, (f i).2) ∈
          finiteVolumeAdaptedActiveModes D 1 (q v ∘ grid v) := by
  let α := jetQuadraticLabels 0
  have hα (i : Fin 2) : infraredLabelFlavor (α i) = 0 := by
    fin_cases i <;> decide
  have hzero (q : ℝ × ℝ) : ∑ i, infraredPhysicalMomenta D.shell.p α (fun _ => q) i = 0 := by
    simp only [Fin.sum_univ_two, infraredPhysicalMomenta, hα]
    simp [infraredSignedMomentum, α, jetQuadraticLabels, jetBlackLabel, jetWhiteLabel]
  have hrec : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta D.shell.p α 0 i) := by
    change InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta D.shell.p α (fun _ => 0) i)
    rw [hzero 0]
    exact ⟨0, 0, by ext <;> simp⟩
  have hinside (i : Fin 2) : momentumNorm (D.A ((0 : Fin 2 → ℝ × ℝ) i)) <
      2 * infraredScale D.shell 1 := by
    have hs : 0 < infraredScale D.shell 1 := div_pos D.shell.dStar.property (by positivity)
    simpa [momentumNorm] using (mul_pos (by norm_num : (0 : ℝ) < 2) hs)
  obtain ⟨χ, hlim, hactive⟩ := coefficientRgActualGridTests_of_cofinal T
    hmsosEqualWeightSlopeSlice.shapeConstant_pos
    (fun v => hmsosEqualWeightSlopeSlice.bounded_shape (T v) (hT v)) hscale θ hθ D 1 α
    (by unfold α jetQuadraticLabels InfraredBalancedLabels; decide) 0 hrec hinside
    (by simp [Real.pi_pos])
    (fun _ _ h => jetQuadraticLabels_injective 0 (congrArg Prod.fst h))
  refine ⟨fun v => χ v 0, ?_⟩
  intro Γ q _
  refine ⟨?_, ?_⟩
  · simpa only [q, Γ, hα, Pi.zero_apply] using tendsto_pi_nhds.mp hlim 0
  filter_upwards [hactive] with v hv
  intro f
  have hflavor (i : Fin 2) : infraredLabelFlavor (f i).1 = 0 := hα i
  refine ⟨fun _ _ h => jetQuadraticLabels_injective 0 (congrArg Prod.fst h), ?_, ?_⟩
  · simpa only [hflavor] using hzero (q v (0, χ v 0))
  · intro i
    rw [hflavor i, finiteVolumeAdaptedActiveModes, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by
      rw [Function.comp_apply, Equiv.apply_symm_apply]
      simpa only [q, Γ, f, hα] using (hv.2.1 0).le⟩

/-- In the black-first wedge the plus-flavor bilinear has positive
orientation. Its single inverse-volume factor cancels the Fourier volume
exactly, so the normalization in the signed coordinate comparison is one
for every torus and twist (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem finiteVolumeBBFGrid_plusBilinear_normalization_eq_one
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :
    let f : Fin 2 → Fin 4 × AddChar ((ℤ × ℤ) ⧸ Γ) ℂ := fun i => (jetQuadraticLabels 0 i, χ)
    let e := finiteVolumeBBFGridBasisEquiv Γ grid
    let b := Pi.basisFun ℂ (Fin (2 * d))
    let read := (monomialBasis d).coord (Finset.univ.image (e ∘ f))
    let coeff (a : Fin 4 × AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :=
      if a.1.val % 2 = 0 then (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ)⁻¹ else 1
    (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ) * (∏ i, coeff (f i)) *
      read (ExteriorAlgebra.ιMulti ℂ 2 (b ∘ e ∘ f)) = 1 := by
  classical
  intro f e b read coeff
  let h := e ∘ f
  let S := Finset.univ.image h
  let i := grid.symm (0, χ)
  have hlt : h 0 < h 1 := by
    have hleft : (h 0).val = i.val := by
      simp [h, e, f, i, finiteVolumeBBFGridBasisEquiv, jetQuadraticLabels, jetBlackLabel,
        infraredLabelFlavor]
    have hright : (h 1).val = d + i.val := by
      simp [h, e, f, i, finiteVolumeBBFGridBasisEquiv, jetQuadraticLabels, jetWhiteLabel,
        infraredLabelFlavor]
    change (h 0).val < (h 1).val
    rw [hleft, hright]
    omega
  have hmono : StrictMono h := Fin.strictMono_iff_lt_succ.mpr (by
    intro j
    fin_cases j
    exact hlt)
  have hcard : S.card = 2 := by
    simp [S, Finset.card_image_of_injective _ hmono.injective]
  have hmem j : h j ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hw : ExteriorAlgebra.ιMulti ℂ 2 (b ∘ e ∘ f) = monomialBasis d S := by
    symm
    rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard b hcard,
      ExteriorAlgebra.ιMulti_family, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    change ExteriorAlgebra.ιMulti ℂ 2 (b ∘ S.orderEmbOfFin hcard) =
      ExteriorAlgebra.ιMulti ℂ 2 (b ∘ h)
    rw [Finset.orderEmbOfFin_unique hcard hmem hmono]
  have hvol : (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := (ℤ × ℤ) ⧸ Γ)).ne'
  have hcoeff : (∏ i, coeff (f i)) = (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ)⁻¹ := by
    rw [Fin.prod_univ_two]
    change (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ)⁻¹ * 1 = _
    exact mul_one _
  have hread : read (monomialBasis d S) = 1 := by
    simp [read, S, h, Module.Basis.coord_apply]
  rw [hw, hread, hcoeff, mul_one, mul_inv_cancel₀ hvol]

end TiltedIsing.Impl.RG
