-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCertifiedGram
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellCommonLineBudget
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCertifiedWinding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Absolute line images with the measured quotient Gram normalization -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped InnerProductSpace

/-- Choose a common spatial allowance for the winding estimates on any
certified family. At each admissible earlier shell, the absolute line
and the line-image envelope use the same Gram normalization as the
measured shell. The allowance is bounded by the signed seed weight
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.physicalImageBudgetAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B) :
    let C := h.data
    let H := ((FH K hK).slice 0).shapeConstant
    ∃ A cap : ℝ, 1 ≤ A ∧ 0 < cap ∧ cap ≤ C.seedWeight.val ∧
      ∀ (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
        (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
        (v : LiquidHoneycombWeights) (hv : v ∈ W.weights),
      let Q := B.bulk β hlarge hβ ξ hξ v hv
      let M := (C.atFrame β hlarge hβ ξ hξ v hv).2.choose
      let D := M.chart
      let g := Q.matched.normalizedShells
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ J : ℕ, C.data.lo.val ≤ (T.scale : ℝ) * infraredScale D.shell J →
      ∀ j ≤ J, ∀ w c : ℝ, 0 ≤ w → 0 ≤ c → w + c ≤ cap →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
      let s := infraredScale D.shell j
      let cGram := C.data.C.cΓ
      let Λ := A * (C.data.C.c₁ / cGram)
      let P := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cGram * s)
      let G := finiteVolumeBBFLiftedUnitPairing D τ (g j) s cGram
      let E := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ))
      C.data.C.c₁ / cGram ≤ Λ ∧
      SourceRGShellBounds D j w C.data.C.c₁ cGram (g j) ∧
      SourceRGShellBounds D j c C.data.C.c₁ cGram (g j) ∧
      SourceRGShellBounds D j (w + c) C.data.C.c₁ cGram (g j) ∧
      (∀ l m z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (w + c) s z ≤ Λ) ∧
      (∀ l m q, hmsosSampledShell_unitImageEnvelope Γ (g j) s cGram c l m q *
        finiteVolumeJetBBFLineWeight Γ w s q ≤ Λ) ∧
      (∀ l m, (∑' z, ‖P (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ w s z) ≤ Λ / s ^ 2) ∧
      ∃ X Y : JetLeg × ((ℤ × ℤ) ⧸ Γ) → E,
        (∀ l m, P l m = ⟪X l, Y m⟫_ℂ) ∧ (∀ l, ‖X l‖ ≤ 1) ∧ (∀ m, ‖Y m‖ ≤ 1) := by
  intro C H
  obtain ⟨I, hI, hInv⟩ := h.windingGeometryAt
  have hH : 0 < H := ((FH K hK).slice 0).shapeConstant_pos
  obtain ⟨A, a, hA, ha, hBudget⟩ := hmsosSampledShell_physicalWindingBudget_of_sampledF54
    C.data.C.κ H I C.data.lo.val C.data.C.κ_pos hH hI C.data.lo.property
  let cap := min a C.seedWeight.val
  refine ⟨A, cap, hA, lt_min ha C.seedWeight.property, min_le_right _ _, ?_⟩
  intro β hlarge hβ ξ hξ v hv Q M D g T hT θ hθ J hJ j hj w c hw hc hcap
  have hFrame := (C.atFrame β hlarge hβ ξ hξ v hv).2.choose_spec.choose_spec.choose_spec.choose_spec
  have hD : D = Q.cutoff := hFrame.2.1
  have hInvD : ‖jetAdaptedMomentumInverse D‖ ≤ I := by
    rw [hD]
    exact (hInv β hlarge hβ ξ hξ v hv).1
  let ζ := Q.matched.prescribedHistory.normalization
  have hF54 : LastModeSampledF54ShellBudget D g ζ H C.data.lo.val C.data.C :=
    h.matchedShellBudgetAt β hlarge hβ ξ hξ v hv
  have hwHalf : w ≤ C.data.C.κ / 2 :=
    ((le_add_of_nonneg_right hc).trans hcap).trans ((min_le_right _ _).trans C.seedWeight_le)
  exact hBudget D hInvD g ζ C.data.C C.data.C.cΓ C.data.C.cΓ_pos hF54 hF54.1
    T hT θ hθ J hJ j hj w c hw hc (hcap.trans (min_le_left _ _)) hwHalf

/-- One cutoff for the fixed support bounds the distance between
any two source locations in the long-image estimate. The same cutoff
applies to all positive Taylor tuples and all twists
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_sourcePositions_close_of_size
    (b : ℝ) (hb : 0 < b) (E : Finset CoefficientRgEdge) :
    ∃ N₀ : ℕ, ∀ (N : ℝ), (N₀ : ℝ) ≤ N → ∀ e e' : E,
      ‖rgIntegerDisplacement (selectedPatchFourierCoord e.val.1 - selectedPatchFourierCoord e'.val.1)‖ ≤
        b * N / (2 * Real.sqrt 2) := by
  let source (e : E) := rgIntegerDisplacement (selectedPatchFourierCoord e.val.1)
  let S := Set.range source
  let d := Metric.diam S
  let c := 2 * Real.sqrt 2
  have hc : 0 < c := mul_pos zero_lt_two (Real.sqrt_pos.2 zero_lt_two)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (d * c / b)
  refine ⟨N₀, fun N hN e e' => ?_⟩
  have hbnd : Bornology.IsBounded S := (Set.finite_range source).isBounded
  have hDist : dist (source e) (source e') ≤ d :=
    Metric.dist_le_diam_of_mem hbnd ⟨e, rfl⟩ ⟨e', rfl⟩
  have hSub (x y : ℤ × ℤ) : rgIntegerDisplacement (x - y) =
      rgIntegerDisplacement x - rgIntegerDisplacement y :=
    Prod.ext (Int.cast_sub x.1 y.1) (Int.cast_sub x.2 y.2)
  rw [hSub, ← dist_eq_norm]
  refine hDist.trans ((le_div_iff₀ hc).2 ?_)
  exact ((div_le_iff₀ hb).mp (hN₀.trans hN)).trans_eq (mul_comm N b)

private theorem sampledMixed_rescale_inverse_factor {c d s t : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (v : ℂ) :
    (((d * s * t : ℝ) : ℂ)⁻¹) * v = ((c / d : ℝ) : ℂ) * ((((c * s * t : ℝ) : ℂ)⁻¹) * v) := by
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hc, Complex.ofReal_ne_zero.mpr hd,
    Complex.ofReal_ne_zero.mpr hs, Complex.ofReal_ne_zero.mpr ht]

private theorem sampledMixed_quotientUnitPairing_rescale
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    {c d s : ℝ} (hc : 0 < c) (hd : 0 < d) (hs : 0 < s)
    (l m : JetLeg × ((ℤ × ℤ) ⧸ Γ)) :
    finiteVolumeJetBBFUnitPairing Γ τ g s (d * s) l m =
      ((c / d : ℝ) : ℂ) * finiteVolumeJetBBFUnitPairing Γ τ g s (c * s) l m := by
  unfold finiteVolumeJetBBFUnitPairing
  dsimp only
  split_ifs
  · exact sampledMixed_rescale_inverse_factor hc.ne' hd.ne' hs.ne' (pow_ne_zero _ hs.ne') _
  · exact (mul_zero _).symm

/-- Increasing the measured Gram normalization preserves the unit
Gram representation at the certified normalization member. Its
integrated line mass uses the new normalization and any comparison
weight up to the frame weight (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.quotientGramAndMassAt_of_baseLe
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B)
    (cGram : ℝ) (hBase : h.data.data.C.cΓ ≤ cGram) :
    let C := h.data
    ∀ (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
      (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
      (w : LiquidHoneycombWeights) (hw : w ∈ W.weights),
    let Q := B.bulk β hlarge hβ ξ hξ w hw
    let M := (C.atFrame β hlarge hβ ξ hξ w hw).2.choose
    let D := M.chart
    ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ ((FH K hK).slice β).shapeConstant →
    ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
    ∀ J : ℕ, C.data.lo.val ≤ (T.scale : ℝ) * infraredScale D.shell J → ∀ j ≤ J,
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s := infraredScale D.shell j
    let V := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ))
    let g := finiteVolumeJetBBFUnitPairing Γ τ (Q.matched.normalizedShells j) s (cGram * s)
    (∀ ω : ℝ, ω ≤ C.data.C.κ / 2 → ∀ l m,
      s ^ 2 * (∑ x, ‖g (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ ω s x) ≤ C.data.C.c₁ / cGram) ∧
    ∃ X Y : JetLeg × ((ℤ × ℤ) ⧸ Γ) → V,
      (∀ l m, g l m = ⟪X l, Y m⟫_ℂ) ∧ (∀ l, ‖X l‖ ≤ 1) ∧ (∀ m, ‖Y m‖ ≤ 1) := by
  intro C β hlarge hβ ξ hξ w hw Q M D T hT θ hθ J hJ j hj Γ τ s V g
  have hBudget := h.matchedShellBudgetAt β hlarge hβ ξ hξ w hw
  obtain ⟨_, _, _, hLine, X, Y, hGram, hX, hY⟩ := hBudget.2.2 T hT θ hθ J hJ j hj
  have hc : 0 < cGram := C.data.C.cΓ_pos.trans_le hBase
  let ratio := C.data.C.cΓ / cGram
  have hratio₀ : 0 ≤ ratio := div_nonneg C.data.C.cΓ_pos.le hc.le
  have hratio : ratio ≤ 1 := (div_le_one hc).2 hBase
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two j)
  let g₀ := finiteVolumeJetBBFUnitPairing Γ τ (Q.matched.normalizedShells j) s (C.data.C.cΓ * s)
  have hGram₀ (l m : JetLeg × ((ℤ × ℤ) ⧸ Γ)) : g₀ l m = ⟪X l, Y m⟫_ℂ := hGram l m
  have hRescale (l m : JetLeg × ((ℤ × ℤ) ⧸ Γ)) : g l m = (ratio : ℂ) * g₀ l m :=
    sampledMixed_quotientUnitPairing_rescale Γ τ (Q.matched.normalizedShells j) C.data.C.cΓ_pos hc hs l m
  refine ⟨?_, X, fun m => (ratio : ℂ) • Y m, ?_, hX, ?_⟩
  · intro ω hω l m
    let f (x : (ℤ × ℤ) ⧸ Γ) := ‖g₀ (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ ω s x
    let F (x : (ℤ × ℤ) ⧸ Γ) := ‖g₀ (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ (C.data.C.κ / 2) s x
    have hF (x : (ℤ × ℤ) ⧸ Γ) : f x ≤ F x := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hω (Real.sqrt_nonneg _))) (norm_nonneg _)
    have hSum : (∑ x, F x) ≤ (C.data.C.c₁ / C.data.C.cΓ) / s ^ 2 := by
      have hl := hLine l m
      rw [tsum_fintype] at hl
      exact hl
    have hArea : s ^ 2 * (∑ x, F x) ≤ C.data.C.c₁ / C.data.C.cΓ := by
      rw [mul_comm]
      exact (le_div_iff₀ (sq_pos_of_pos hs)).mp hSum
    simp only [hRescale, norm_mul, Complex.norm_real, Real.norm_of_nonneg hratio₀, mul_assoc,
      ← Finset.mul_sum]
    change s ^ 2 * (ratio * ∑ x, f x) ≤ _
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => hF x) (sq_nonneg s)).trans hArea) hratio₀).trans_eq ?_
    dsimp only [ratio]
    field_simp [C.data.C.cΓ_pos.ne', hc.ne']
  · intro l m
    rw [hRescale, hGram₀, inner_smul_right]
  · intro m
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hratio₀]
    exact (mul_le_of_le_one_right hratio₀ (hY m)).trans hratio

/-- A common Gram constant dominates both the physical and the wide
planar constants. It fits the wide degree budget and the packed
lattice point estimate, and it gives unit Gram vectors for the
actual measured pairing at every shell through the stop
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.wideQuotientGramAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B) :
    let C := h.data
    let cGram := max C.data.C.cΓ C.wideCalc.cΓ
    0 < cGram ∧ C.data.C.cΓ ≤ cGram ∧ C.wideCalc.cΓ ≤ cGram ∧
    4 * (Real.sqrt cGram / C.reserve.ρ.val) ≤ 0.09 ∧
    (C.widePoint.val / cGram) * C.reserve.dmax.val * C.reserve.B.val ≤ 1 / 160 ∧
    ∀ (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
      (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange) (w : LiquidHoneycombWeights) (hw : w ∈ W.weights),
    let Q := B.bulk β hlarge hβ ξ hξ w hw
    let M := (C.atFrame β hlarge hβ ξ hξ w hw).2.choose
    let D := M.chart
    ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ ((FH K hK).slice β).shapeConstant →
    ∀ (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
    ∀ J : ℕ, C.data.lo.val ≤ (T.scale : ℝ) * infraredScale D.shell J → ∀ j ≤ J,
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s := infraredScale D.shell j
    let V := PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ))
    let g := finiteVolumeJetBBFUnitPairing Γ τ (Q.matched.normalizedShells j) s (cGram * s)
    ∃ X Y : JetLeg × ((ℤ × ℤ) ⧸ Γ) → V,
      (∀ l m, g l m = ⟪X l, Y m⟫_ℂ) ∧ (∀ l, ‖X l‖ ≤ 1) ∧ (∀ m, ‖Y m‖ ≤ 1) := by
  intro C cGram
  have hbase : C.data.C.cΓ ≤ cGram := le_max_left _ _
  have hwide : C.wideCalc.cΓ ≤ cGram := le_max_right _ _
  have hc : 0 < cGram := C.data.C.cΓ_pos.trans_le hbase
  have hρ : C.data.C.ρ ≤ C.reserve.ρ.val := by
    have he := C.data.C.rho_ge_one
    have hw := C.reserve_degree
    linarith only [he, hw]
  have hdegree : 4 * (Real.sqrt cGram / C.reserve.ρ.val) ≤ 0.09 := by
    by_cases hb : C.wideCalc.cΓ ≤ C.data.C.cΓ
    · change 4 * (Real.sqrt (max C.data.C.cΓ C.wideCalc.cΓ) / C.reserve.ρ.val) ≤ _
      rw [max_eq_left hb]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
        (zero_lt_one.trans_le C.data.C.rho_ge_one) hρ) (by norm_num)).trans C.data.C.gram_reserve
    · change 4 * (Real.sqrt (max C.data.C.cΓ C.wideCalc.cΓ) / C.reserve.ρ.val) ≤ _
      rw [max_eq_right (le_of_not_ge hb), ← C.wideRho_eq]
      exact C.wideCalc.gram_reserve
  have hpoint : (C.widePoint.val / cGram) * C.reserve.dmax.val * C.reserve.B.val ≤ 1 / 160 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left C.widePoint.property.le C.wideCalc.cΓ_pos hwide)
      C.reserve.dmax.property.le) C.reserve.B.property.le).trans C.wideMarkedCap
  refine ⟨hc, hbase, hwide, hdegree, hpoint, ?_⟩
  intro β hlarge hβ ξ hξ w hw Q M D T hT θ hθ J hJ j hj Γ τ s V g
  exact (h.quotientGramAndMassAt_of_baseLe cGram hbase β hlarge hβ ξ hξ w hw T hT θ hθ J hJ j hj).2

/-- The carried defect is measured at the frame degree weight, while
undifferenced planar marked children have the wide degree reserve.
Since each marked child has degree at least two, converting its mass
to the frame weight pays the square of the degree ratio. The common
normalization below fits the frame Gram reserve and retains the wide
pointwise packing cap with that square (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.carriedGramBudget
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B) :
    let C := h.data
    let ε := C.data.C.ρ / C.reserve.ρ.val
    let cGram := max C.data.C.cΓ (ε ^ 2 * C.wideCalc.cΓ)
    0 < cGram ∧ C.data.C.cΓ ≤ cGram ∧ 0 < ε ∧ ε ≤ 4 / 5 ∧
      4 * (Real.sqrt cGram / C.data.C.ρ) ≤ 0.09 ∧
      (C.widePoint.val / cGram) * (ε ^ 2 * (C.reserve.dmax.val * C.reserve.B.val)) ≤ 1 / 160 := by
  intro C ε cGram
  have hρ : 0 < C.data.C.ρ := zero_lt_one.trans_le C.data.C.rho_ge_one
  have hε : 0 < ε := div_pos hρ C.reserve.ρ.property
  have hε' : ε ≤ 4 / 5 := by
    apply (div_le_iff₀ C.reserve.ρ.property).2
    linarith only [C.reserve_degree]
  have hBase : C.data.C.cΓ ≤ cGram := le_max_left _ _
  have hWide : ε ^ 2 * C.wideCalc.cΓ ≤ cGram := le_max_right _ _
  have hc : 0 < cGram := C.data.C.cΓ_pos.trans_le hBase
  have hRatio : Real.sqrt (ε ^ 2 * C.wideCalc.cΓ) / C.data.C.ρ =
      Real.sqrt C.wideCalc.cΓ / C.reserve.ρ.val := by
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
    dsimp only [ε]
    field_simp [hρ.ne', C.reserve.ρ.property.ne']
  have hGram : 4 * (Real.sqrt cGram / C.data.C.ρ) ≤ 0.09 := by
    by_cases hb : ε ^ 2 * C.wideCalc.cΓ ≤ C.data.C.cΓ
    · dsimp only [cGram]
      rw [max_eq_left hb]
      exact C.data.C.gram_reserve
    · change 4 * (Real.sqrt (max C.data.C.cΓ (ε ^ 2 * C.wideCalc.cΓ)) / C.data.C.ρ) ≤ _
      rw [max_eq_right (le_of_not_ge hb), hRatio, ← C.wideRho_eq]
      exact C.wideCalc.gram_reserve
  have hPoint : C.widePoint.val * (ε ^ 2 / cGram) ≤ C.widePoint.val * (1 / C.wideCalc.cΓ) :=
    mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ hc C.wideCalc.cΓ_pos).2 (hWide.trans_eq (one_mul cGram).symm))
      C.widePoint.property.le
  refine ⟨hc, hBase, hε, hε', hGram, ?_⟩
  calc
    _ = (C.widePoint.val * (ε ^ 2 / cGram)) * C.reserve.dmax.val * C.reserve.B.val := by ring
    _ ≤ (C.widePoint.val * (1 / C.wideCalc.cΓ)) * C.reserve.dmax.val * C.reserve.B.val :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPoint C.reserve.dmax.property.le) C.reserve.B.property.le
    _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul] using C.wideMarkedCap

end TiltedIsing.Impl.Transfer

end
