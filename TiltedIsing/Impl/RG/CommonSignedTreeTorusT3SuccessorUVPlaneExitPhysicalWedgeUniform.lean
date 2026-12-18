-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalWedgePhysical
public import TiltedIsing.Impl.Transfer.WitnessLastModeTorusVolume
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import TiltedIsing.Impl.RG.InfraredTorusCharacterMomentum
import TiltedIsing.Impl.Grassmann.Relabel
import Mathlib.Tactic

/-! # The section wedge bound is polynomial in the torus scale, uniformly in the grid

The bound `(CM * Cg)^4` of `uvPlaneSectionWedge_physicalEmit_le` depends on the grid only through
the number `G.modes` of Fourier modes, because the site coefficients have modulus at most one, the
character momenta lie in the Brillouin square, and the active-mode projection is a coordinate
projection. The number of modes is twice the volume of the torus, which is at most
`(H^2/2) * scale^2` on tori of shape norm at most `H`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

/-- The active-mode projection sends a coordinate vector to itself or to zero. -/
theorem finiteVolumeActiveModeProjection_single {n : ℕ} (S : Finset (Fin n)) (j : Fin (2 * n)) :
    finiteVolumeActiveModeProjection S (Pi.single j 1 : GeneratorSpace n) = Pi.single j 1 ∨
      finiteVolumeActiveModeProjection S (Pi.single j 1 : GeneratorSpace n) = 0 := by
  obtain ⟨s, rfl⟩ := (colorSumEquiv n).surjective j
  rcases s with i | i
  · rw [colorSumEquiv_inl]
    change finiteVolumeActiveModeProjection S (blackVector i) = blackVector i ∨
      finiteVolumeActiveModeProjection S (blackVector i) = 0
    by_cases hi : i ∈ S <;> simp [hi]
  · rw [colorSumEquiv_inr]
    change finiteVolumeActiveModeProjection S (whiteVector i) = whiteVector i ∨
      finiteVolumeActiveModeProjection S (whiteVector i) = 0
    by_cases hi : i ∈ S <;> simp [hi]

/-- The site coefficients of the assigned Fourier slots have modulus at most one. -/
theorem physicalT3AssignedSlotSiteCoefficient_norm_le {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (a : Fin (2 * G.modes)) (x : Q[T]) :
    ‖physicalT3AssignedSlotSiteCoefficient G a x‖ ≤ 1 := by
  have hc : 1 ≤ Fintype.card Q[T] := Fintype.card_pos
  have hinv : ‖((Fintype.card Q[T] : ℕ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hc)
  unfold physicalT3AssignedSlotSiteCoefficient
  split
  · rw [AddChar.norm_apply]
  · rw [norm_mul, AddChar.norm_apply, mul_one]
    exact hinv

/-- The test of one site evaluation on a coordinate vector has modulus at most one. -/
theorem uvQuarticSiteReadoutMap_single_norm_le {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (u : Fin 4 → JetLeg × Q[T]) (j : Fin (2 * G.modes))
    (i : Fin (2 * 2)) :
    ‖PhysicalT3Successor.uvQuarticSiteReadoutMap G u (Pi.single j 1) i‖ ≤ 1 := by
  change ‖physicalT3AssignedSiteReadout G (Pi.single j 1) (u i).1.1 (u i).2‖ ≤ 1
  unfold physicalT3AssignedSiteReadout
  rw [Finset.sum_eq_single j]
  · split_ifs
    · rw [Pi.single_eq_same, one_mul]
      exact physicalT3AssignedSlotSiteCoefficient_norm_le G j _
    · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The `ℓ¹` mass of the coordinate images under the readout of the projected modes is at most
`8 * modes`. -/
theorem uvPlane_readoutProjection_CM_le {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (u : Fin 4 → JetLeg × Q[T])
    (D' : AdaptedInfraredCutoffData) (j : ℕ) :
    ∑ k : Fin (2 * G.modes), ∑ i : Fin (2 * 2),
      ‖((PhysicalT3Successor.uvQuarticSiteReadoutMap G u).comp (G.projection D' j))
        (Pi.single k 1) i‖ ≤ 8 * G.modes := by
  have h1 : ∀ (k : Fin (2 * G.modes)) (i : Fin (2 * 2)),
      ‖((PhysicalT3Successor.uvQuarticSiteReadoutMap G u).comp (G.projection D' j))
        (Pi.single k 1) i‖ ≤ 1 := by
    intro k i
    rw [LinearMap.comp_apply]
    unfold CoefficientRgSampledPhysicalGrid.projection
    rcases finiteVolumeActiveModeProjection_single
      (coefficientRgRetainedCutoffModes D' j
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D') ∘ G.grid)) k with h | h
    · rw [h]
      exact uvQuarticSiteReadoutMap_single_norm_le G u k i
    · rw [h, map_zero]
      simp
  calc _ ≤ ∑ _k : Fin (2 * G.modes), ∑ _i : Fin (2 * 2), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => h1 k i
    _ = 8 * G.modes := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The grid constant `Cg` of the wedge bound is at most `2 * (1 + 2π)^2 * modes`. -/
theorem uvPlane_gridGram_le {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) :
    (‖((Fintype.card (Pt ⧸ torusFirstStepModePeriodLattice T) : ℕ) : ℂ)⁻¹‖ + 1) *
      ∑ i : Fin G.modes,
        (1 + |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
            (G.flavorTwist O) (G.grid i)).1| +
          |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
            (G.flavorTwist O) (G.grid i)).2|) ^ 2 ≤ 2 * (1 + 2 * Real.pi) ^ 2 * G.modes := by
  have hc : 1 ≤ Fintype.card Q[T] := Fintype.card_pos
  have hinv : ‖((Fintype.card Q[T] : ℕ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hc)
  have hterm : ∀ i : Fin G.modes,
      (1 + |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
            (G.flavorTwist O) (G.grid i)).1| +
          |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
            (G.flavorTwist O) (G.grid i)).2|) ^ 2 ≤ (1 + 2 * Real.pi) ^ 2 := by
    intro i
    obtain ⟨h1, h2⟩ := infraredCharacterMomentum_mem
      (infraredShiftedCharacter (torusFirstStepModePeriodLattice T)
        (G.flavorTwist O (G.grid i).1) (G.grid i).2)
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    apply pow_le_pow_left₀ (by positivity)
    unfold finiteVolumeBBFGridMomentum
    linarith
  have hsum : ∑ i : Fin G.modes,
      (1 + |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
            (G.flavorTwist O) (G.grid i)).1| +
          |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
            (G.flavorTwist O) (G.grid i)).2|) ^ 2 ≤ (1 + 2 * Real.pi) ^ 2 * G.modes := by
    calc _ ≤ ∑ _i : Fin G.modes, (1 + 2 * Real.pi) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = (1 + 2 * Real.pi) ^ 2 * G.modes := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have h0 : 0 ≤ (1 + 2 * Real.pi) ^ 2 * G.modes := by positivity
  calc _ ≤ 2 * ((1 + 2 * Real.pi) ^ 2 * G.modes) :=
        mul_le_mul (by linarith) hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
    _ = _ := by ring

/-- The wedge constant of the physical emission, polynomial in the number of grid modes. -/
@[expose] noncomputable def uvPlaneWedgeConstant {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) : ℝ :=
  (16 * (1 + 2 * Real.pi) ^ 2 * (G.modes : ℝ) ^ 2) ^ 4

theorem uvPlaneWedgeConstant_nonneg {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) :
    0 ≤ uvPlaneWedgeConstant G := by
  unfold uvPlaneWedgeConstant
  positivity

/-- **`hW` with an explicit constant.** The wedge of the physical emission is bounded by
`uvPlaneWedgeConstant G`, independently of the window, the enumeration and the output set. -/
theorem uvPlaneSectionWedge_physicalEmit_le_const {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (O D' : AdaptedInfraredCutoffData) (j : ℕ)
    (u : Fin 4 → JetLeg × (Pt ⧸ torusFirstStepModePeriodLattice T)) {m : ℕ} (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (I : Finset (Fin (2 * 2))) (α : Fin 4 → JetLeg) (x : Fin 4 → V) :
    ‖uvPlaneSectionWedge ix ((PhysicalT3Successor.uvQuarticSiteReadoutMap G u).comp
        ((G.projection D' j).comp (vacuumPlanarSpatial_gridEmit G O V ix))) I α x‖ ≤
      uvPlaneWedgeConstant G := by
  set M := (PhysicalT3Successor.uvQuarticSiteReadoutMap G u).comp (G.projection D' j) with hM
  have hCM := uvPlane_readoutProjection_CM_le G u D' j
  have hCg := uvPlane_gridGram_le G O
  have hS : ∀ a : JetLeg × V, ∑ k, ‖((PhysicalT3Successor.uvQuarticSiteReadoutMap G u).comp
      ((G.projection D' j).comp (vacuumPlanarSpatial_gridEmit G O V ix)))
        (vacuumPlanarSpatial_jetGenerator ix a) k‖ ≤
      16 * (1 + 2 * Real.pi) ^ 2 * (G.modes : ℝ) ^ 2 := by
    intro a
    have h1 : ∑ k, ‖M (vacuumPlanarSpatial_gridEmit G O V ix (vacuumPlanarSpatial_jetGenerator ix a))
        k‖ ≤ (∑ k : Fin (2 * G.modes), ∑ i : Fin (2 * 2), ‖M (Pi.single k 1) i‖) *
        ∑ k, ‖vacuumPlanarSpatial_gridEmit G O V ix (vacuumPlanarSpatial_jetGenerator ix a) k‖ :=
      sum_norm_linearMap_le M _
    have h2 := vacuumPlanarSpatial_gridEmit_generator_sum_norm_le G O V ix a
    have hCM0 : 0 ≤ ∑ k : Fin (2 * G.modes), ∑ i : Fin (2 * 2), ‖M (Pi.single k 1) i‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h3 : 0 ≤ ∑ k, ‖vacuumPlanarSpatial_gridEmit G O V ix
        (vacuumPlanarSpatial_jetGenerator ix a) k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc _ ≤ _ := h1
      _ ≤ (8 * (G.modes : ℝ)) * (2 * (1 + 2 * Real.pi) ^ 2 * G.modes) :=
        mul_le_mul hCM (h2.trans hCg) h3 (by positivity)
      _ = _ := by ring
  refine (uvPlaneSectionWedge_norm_le ix _ I hS α x).trans (le_of_eq ?_)
  rfl

/-- The number of grid modes is at most twice the volume of the quotient. -/
theorem uvPlane_modes_le {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) :
    G.modes ≤ 2 * Fintype.card Q[T] := by
  have h1 : Nat.card (Fin G.modes) = Nat.card (FiniteVolumeBBFGrid Γ[T]) := Nat.card_congr G.grid
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_prod, Nat.card_eq_fintype_card] at h1
  have h2 : Nat.card (AddChar Q[T] ℂ) ≤ Fintype.card Q[T] := by
    rw [Nat.card_eq_fintype_card]
    exact (AddChar.card_eq (α := Q[T])).le
  rw [h1]
  simpa using Nat.mul_le_mul_left 2 h2

/-- On a torus of shape norm at most `H` the volume is at most `(H^2/2) * scale^2` (copy of the
private lemma `rgTorusVolume_le_of_shape` of `DeletedDeterminantComparison`). -/
theorem uvPlane_rgTorusVolume_le (T : RGTorusShape) (H : ℝ) (hT : rgTorusShapeNorm T ≤ H) :
    (rgTorusVolume T : ℝ) ≤ (H ^ 2 / 2) * (T.scale : ℝ) ^ 2 := by
  let B := T.basis
  let N : ℝ := T.scale
  let a : ℝ := B.a / N
  let b : ℝ := B.b / N
  let c : ℝ := B.c / N
  let d : ℝ := B.d / N
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hnorm : Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ≤ H :=
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hT
  have hnormSq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ H ^ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 by positivity),
      Real.sqrt_nonneg (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)]
  have hdet : |a * d - b * c| ≤ H ^ 2 / 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (a + d), sq_nonneg (a - d), sq_nonneg (b + c),
      sq_nonneg (b - c)]
  have he : a * d - b * c = ((B.a * B.d - B.b * B.c : ℤ) : ℝ) / N ^ 2 := by
    simp only [a, b, c, d, Int.cast_sub, Int.cast_mul]
    field_simp
  rw [he, abs_div, abs_of_nonneg (sq_nonneg N)] at hdet
  have hv : (rgTorusVolume T : ℝ) = |((B.a * B.d - B.b * B.c : ℤ) : ℝ)| := by
    change (((B.a * B.d - B.b * B.c).natAbs : ℕ) : ℝ) = _
    rw [← Int.cast_abs]
    have h := congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs (B.a * B.d - B.b * B.c))
    simpa only [Int.cast_natCast] using h
  rw [hv]
  exact (div_le_iff₀ (by positivity : 0 < N ^ 2)).mp hdet

/-- The quotient of positions by the mode period lattice has at most `(H^2/2) * scale^2` points. -/
theorem uvPlane_card_quotient_le (T : RGTorusShape) (H : ℝ) (hT : rgTorusShapeNorm T ≤ H) :
    (Fintype.card Q[T] : ℝ) ≤ (H ^ 2 / 2) * (T.scale : ℝ) ^ 2 := by
  have h1 : Nat.card Q[T] = Nat.card (HexCoord ⧸ rgPeriodLattice T.basis) :=
    (Nat.card_congr (torusFirstStepModeQuotientEquiv T).symm.toEquiv)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    witnessLastMode_card_siteQuotient] at h1
  rw [h1]
  exact uvPlane_rgTorusVolume_le T H hT

/-- The polynomial constant of the wedge bound. -/
@[expose] noncomputable def uvPlaneWedgeBound (H : ℝ) : ℝ :=
  (16 * (1 + 2 * Real.pi) ^ 2 * H ^ 4) ^ 4

/-- **`W' ≤ B * scale^16`.** On tori of shape norm at most `H`, the wedge constant is at most
`uvPlaneWedgeBound H * scale^16`, for every sampled grid. -/
theorem uvPlaneWedgeConstant_le {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {H : ℝ} (hT : rgTorusShapeNorm T ≤ H) :
    uvPlaneWedgeConstant G ≤ uvPlaneWedgeBound H * (T.scale : ℝ) ^ 16 := by
  have hm : (G.modes : ℝ) ≤ H ^ 2 * (T.scale : ℝ) ^ 2 := by
    have h1 : (G.modes : ℝ) ≤ 2 * (Fintype.card Q[T] : ℝ) := by exact_mod_cast uvPlane_modes_le G
    have h2 := uvPlane_card_quotient_le T H hT
    linarith
  have hm0 : (0 : ℝ) ≤ G.modes := Nat.cast_nonneg _
  have h3 : (G.modes : ℝ) ^ 2 ≤ (H ^ 2 * (T.scale : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hm0 hm 2
  have h4 : 16 * (1 + 2 * Real.pi) ^ 2 * (G.modes : ℝ) ^ 2 ≤
      16 * (1 + 2 * Real.pi) ^ 2 * (H ^ 2 * (T.scale : ℝ) ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 := pow_le_pow_left₀ (by positivity) h4 4
  unfold uvPlaneWedgeConstant uvPlaneWedgeBound
  refine h5.trans (le_of_eq ?_)
  ring

end TiltedIsing.Impl.RG.Packet3
