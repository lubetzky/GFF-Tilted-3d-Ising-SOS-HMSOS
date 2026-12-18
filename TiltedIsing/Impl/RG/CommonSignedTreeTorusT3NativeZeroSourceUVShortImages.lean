-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVShortMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVImages
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumWeightedNativeRows
import Mathlib.Tactic

/-! # Native image bounds for a short ultraviolet history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51

noncomputable section

/-- Translating both original slots reindexes every signed image by their
relative period shift, including the nonprincipal images of a residual
column. -/
theorem physicalT3_nativeUVImage_add_period
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (x z : HexCoord) (u v : rgPeriodLattice T.basis)
    (γ : torusFirstStepModePeriodLattice T) :
    let μ := torusFirstStep_periodModeEquiv T
    physicalVacuumNativeSiteImage S O 0 x z (μ (u-v) + γ) =
      physicalVacuumNativeSiteImage S O 0 (x+u.val) (z+v.val) γ := by
  intro μ
  let R := torusFirstStepModeCoordinates
  let τ := torusFirstStepOrientationCharacter y
  let f := physicalVacuumNativeLatticeRow S.family S.member O 0
  let gauge := torusFirstStepModeGauge y
  have hdisplacement :
      R x - R z + (R (u.val-v.val) + γ.val) = R (x+u.val) - R (z+v.val) + γ.val := by
    simp only [map_add, map_sub]
    abel
  change ((τ (R x))⁻¹ * (gauge * τ (R z))) *
      (τ⁻¹ (R (u.val-v.val) + γ.val) * f (R x - R z + (R (u.val-v.val) + γ.val))) =
    ((τ (R (x+u.val)))⁻¹ * (gauge * τ (R (z+v.val)))) *
      (τ⁻¹ γ.val * f (R (x+u.val) - R (z+v.val) + γ.val))
  rw [hdisplacement]
  simp only [AddChar.inv_apply', map_add, map_sub, sub_eq_add_neg, map_neg,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, mul_inv_rev, inv_inv]
  ring

/-- At the original, root-pinned short history, the native image bounds
give the exponential gain on the entire marked row mass. The selected
lines retain the displacement-dependent periodized mass, and a marked
cofactor uses the same complete lifted word. -/
theorem physicalT3_nativeUVShortHistory_mass_le
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData)
    {V : Type*} [Fintype V] [LinearOrder V] {q ne : ℕ}
    (tree : Finset (ForestPair V)) (b w : Fin q → V)
    (hist : ContractionHistory q tree.toList.length) (sign : ℂ)
    (amp : Fin ne → ℂ) (C : Matrix (Fin q) (Fin q) ℂ)
    (x z : Fin q → HexCoord) (shift : V → rgPeriodLattice T.basis)
    {a P₀ Gl Gr : ℝ} (ha : 0 ≤ a) (hP₀ : 0 ≤ P₀)
    (hC : ∀ i j, HasSum (physicalVacuumNativeSiteImage S O 0 (x i) (z j)) (C i j)) :
    let mass d := firstIntegrationSpatialWeight a d *
      ‖physicalVacuumNativeLatticeRow S.family S.member O 0 d‖
    let X i := x i + (shift (b i)).val
    let Z j := z j + (shift (w j)).val
    let d i j := torusFirstStepModeCoordinates (X i) - torusFirstStepModeCoordinates (Z j)
    let image i j (γ : rgPeriodLattice T.basis) :=
      physicalVacuumNativeSiteImage S O 0 (x i) (z j) (torusFirstStep_periodModeEquiv T γ)
    let L : Matrix (Fin q) (Fin q) ℂ := fun i j => image i j (shift (b i) - shift (w j))
    let R := Fin (q - tree.toList.length)
    Summable mass →
    (∀ i j, momentumNorm (rgIntegerDisplacement (d i j)) ≤ vacuumTreeSystole T / 4) →
    ‖outerResidualIntegral tree b w hist C‖ * P₀ ≤ Gl →
    (∀ i j : R, ‖shellResidualMarkedColumn tree b w hist C L j (Pi.single i 1)‖ * P₀ ≤ Gr) →
    let row := vacuumShortLiftChanges tree b w hist sign amp C image shift
    let M l := vacuumShortLineMajorant (torusFirstStepModePeriodLattice T) mass
      (d (jetKernelOneStepHistoryBlackEmbedding hist l) (jetKernelOneStepHistoryWhiteEmbedding hist l))
    Summable (fun i => ‖row i‖) ∧
      (∑' i, ‖row i‖) * P₀ ≤ Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
        (‖sign * ∏ v, amp v‖ * ∏ l, M l) *
        ((tree.toList.length : ℝ) * Gl + ((q-tree.toList.length : ℕ) : ℝ)^2 * ((∑' t, mass t) * Gr)) := by
  intro mass X Z d image L R hMass hShort hGl hGr row M
  let μ := torusFirstStep_periodModeEquiv T
  have hShift (i j : Fin q) (γ : rgPeriodLattice T.basis) :
      image i j (shift (b i) - shift (w j) + γ) =
        physicalVacuumNativeSiteImage S O 0 (X i) (Z j) (μ γ) := by
    change physicalVacuumNativeSiteImage S O 0 (x i) (z j) (μ (_ + _)) = _
    rw [map_add]
    exact physicalT3_nativeUVImage_add_period S O (x i) (z j) (shift (b i)) (shift (w j)) (μ γ)
  have hL (i j : Fin q) : L i j = physicalVacuumNativeSiteImage S O 0 (X i) (Z j) 0 := by
    simpa only [L, add_zero, map_zero] using hShift i j 0
  have hAbs (i j : Fin q) : Summable (fun γ => ‖image i j γ‖) := by
    let e (γ : rgPeriodLattice T.basis) :=
      torusFirstStepModeCoordinates (x i) - torusFirstStepModeCoordinates (z j) + (μ γ).val
    have hinj : Function.Injective e :=
      fun _ _ h => μ.injective (Subtype.ext (add_left_cancel h))
    apply (hMass.comp_injective hinj).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro γ
    rw [show ‖image i j γ‖ = _ from physicalVacuumNativeSiteImage_norm_eq S O 0 (x i) (z j) (μ γ)]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha (Real.sqrt_nonneg _)))
  have hTranslated (i j : Fin q) :
      HasSum (physicalVacuumNativeSiteImage S O 0 (X i) (Z j)) (C i j) := by
    let e := (Equiv.addLeft (μ (shift (b i) - shift (w j))))
    have h' := e.hasSum_iff.mpr (hC i j)
    refine h'.congr_fun ?_
    intro γ
    have hg := hShift i j (μ.symm γ)
    change physicalVacuumNativeSiteImage S O 0 (x i) (z j)
      (μ (shift (b i) - shift (w j) + μ.symm γ)) = _ at hg
    rw [map_add, μ.apply_symm_apply] at hg
    exact hg.symm
  let δ := Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4))
  refine vacuumPinnedShortHistory_mass_le_of_imageTails tree b w hist sign amp C image shift
    hAbs M (∑' t, mass t) δ P₀ Gl Gr (Real.exp_nonneg _) hP₀ ?_ ?_ hGl hGr
  · intro l
    let i := jetKernelOneStepHistoryBlackEmbedding hist l
    let j := jetKernelOneStepHistoryWhiteEmbedding hist l
    have h := physicalVacuumNativeSite_shortLine_le_of_fibreMass S O 0 (X i) (Z j) (C i j)
      ha (hShort i j) hMass (hTranslated i j)
    change ‖C i j‖ ≤ M l ∧ ‖L i j‖ ≤ M l ∧ ‖C i j - L i j‖ ≤ δ * M l
    rw [hL]
    exact h
  · intro i j
    let I := contractionResidualBlack hist i
    let J := contractionResidualWhite hist j
    let e : {γ : rgPeriodLattice T.basis // γ ≠ 0} ≃
        {γ : torusFirstStepModePeriodLattice T // γ ≠ 0} :=
      μ.toEquiv.subtypeEquiv (fun γ => by simp)
    simp_rw [hShift]
    let f (γ : {γ : torusFirstStepModePeriodLattice T // γ ≠ 0}) :=
      ‖physicalVacuumNativeSiteImage S O 0 (X I) (Z J) γ.val‖
    have he (γ : {γ : rgPeriodLattice T.basis // γ ≠ 0}) :
        ‖physicalVacuumNativeSiteImage S O 0 (X I) (Z J) (μ γ.val)‖ = f (e γ) := rfl
    change (∑' γ : {γ : rgPeriodLattice T.basis // γ ≠ 0},
      ‖physicalVacuumNativeSiteImage S O 0 (X I) (Z J) (μ γ.val)‖) ≤ _
    calc
      _ = ∑' γ, f (e γ) := tsum_congr he
      _ = ∑' γ, f γ := e.tsum_eq f
      _ ≤ _ := (physicalVacuumNativeSiteImage_mass_le_of_quarterSystole S O 0 (X I) (Z J)
        ha (hShort I J) hMass).2

/-- Select the weighted image mass on the supplied packet, with one
exponent and bound before the weight, source parameter and torus. The
same cap also supplies the signed covariance periodization. -/
theorem physicalT3_nativeUVImageReserves_on_member
    (support H : ℝ) (hsupport : 0 < support) (hH : 0 < H) :
    ∃ cap > 0,
    ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧
      (∀ (i : W.weights) (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar),
        let mass d := firstIntegrationSpatialWeight a d *
          ‖physicalVacuumNativeLatticeRow (P.fast i) z (P.O i z) 0 d‖
        Summable mass ∧ (∑' d, mass d) ≤ M) ∧
      ∀ {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ), F.shapeConstant ≤ H →
      ∀ {T : RGTorusShape}, T ∈ F.tori →
      ∀ (i : W.weights) (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
        (G : CoefficientRgSampledPhysicalGrid T)
        (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i),
      hf ▸ frame.member = z →
      ∀ (r : ℝ), r ≠ 0 →
      ∀ (l m : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) (x y : HexCoord),
        (x : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T l →
        (y : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T m →
        let image := physicalVacuumNativeSiteImage frame (P.O i z) 0 x y
        let C := physicalTorusUVEffectiveSiteCovariance G frame (P.O i z) (P.cut i) r G.sites 0
        Summable (fun γ => ‖image γ‖) ∧ HasSum image (C l m) := by
  obtain ⟨capMass,hMassPos,hMass⟩ :=
    physicalVacuumNativeLatticeRows_weightedMass_of_supportBound support hsupport
  obtain ⟨capImg,hImgPos,hImg⟩ := physicalT3_nativeUVEntry_images_on_member support H hsupport hH
  refine ⟨min capMass capImg, lt_min hMassPos hImgPos, ?_⟩
  intro W s b P hs
  obtain ⟨a, M, ha, hM, hMass⟩ := hMass P.C s (hs.trans (min_le_left _ _))
  obtain ⟨_, _, _, _, hImg⟩ := hImg W s b P (hs.trans (min_le_right _ _))
  refine ⟨a, M, ha, hM, ?_, ?_⟩
  · intro i z
    exact hMass i.val (P.fast i) z (P.O i z) (P.K i) rfl
      (P.support_eq i).le rfl (P.chart i z) (P.covariance_eq i z) 0
  · intro Ξ hΞ F hShape T hT i z G frame hf hz r hr l m x y hx hy
    have h := hImg F hShape hT i z G frame hf hz r hr l m x y hx hy
    dsimp only at h
    exact ⟨h.1, h.2.1⟩

end

end TiltedIsing.Impl.RG.Packet3
