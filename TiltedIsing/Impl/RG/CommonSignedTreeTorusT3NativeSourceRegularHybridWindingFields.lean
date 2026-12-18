-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellLineEnvelope
public import TiltedIsing.Impl.Transfer.LastModeMovingPeriodGeometry
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedDatumTransport
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedImageLineCap
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellCommonLineBudget
import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds
import Mathlib.Tactic

/-! # Fixed-torus counterparts of three winding certificate fields

The canonical history mass `HmsosFiniteSourceCertificate.vacuumWindingHistoryMassAt` reads four
certificate fields. Three of them are statements about the shell pairing of an adapted cutoff on
a torus, not about the source seed. On one fixed torus shape `S`, one cutoff `D` and one shell
`k`, each follows from shell bounds and a point bound at a single weight; all constants may
depend on `S`, `D` and `k`. These are the native counterparts (the native trajectory supplies
the shell and point bounds through `runningShellCaps_of_supportBound`).

* `windingGeometry_of_cutoff` replaces `windingGeometryAt` (canonical source: the compact
 dispersion bound `lastMode_sampledCompactDispersionBounds_of_scaleFloor` on the frame).
* `windingQuotientGram_of_shellBounds` replaces `wideQuotientGramAt` (canonical source:
 `matchedShellBudgetAt`, i.e. The shell budget of the frame); here it is
 `lastMode_physicalShellBudget_of_reservedBounds` at the stop `cstar = S.scale * s_k`, followed
 by the Gram rescaling.
* `windingImagePoint_of_shellBounds` replaces `windingImagePointAt` (canonical source:
 `C.widePairing` and the frame floor); here it is
 `hmsosSampledShell_unitImageEnvelope_le_planarPoint_add_winding` at the floor
 `lo = S.scale * s_k`.
-/

public section

namespace TiltedIsing.Impl.RG

open Transfer
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- **Native `windingGeometryAt`.** Every adapted cutoff has an inverse-chart bound `I ≥ 1`,
and every shell is inside the no-wrap radius. -/
theorem windingGeometry_of_cutoff (D : AdaptedInfraredCutoffData) :
    ∃ I : ℝ, 1 ≤ I ∧ ‖jetAdaptedMomentumInverse D‖ ≤ I ∧
      ∀ j, ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi :=
  ⟨max 1 ‖jetAdaptedMomentumInverse D‖, le_max_left _ _, le_max_right _ _,
    lastMode_outerShell_chartRadius_lt_pi D⟩

private theorem wickRadius_lt_pi (D : AdaptedInfraredCutoffData) (j : ℕ) :
    jetWickAdaptedRadius D j < Real.pi := by
  unfold jetWickAdaptedRadius
  refine lt_of_le_of_lt ?_ (lastMode_outerShell_chartRadius_lt_pi D j)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (by norm_num)
    (div_nonneg D.shell.dStar.property.le (pow_pos zero_lt_two j).le)

private theorem unitPairing_rescale_factor {c d s t : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (v : ℂ) :
    (((d * s * t : ℝ) : ℂ)⁻¹) * v = ((c / d : ℝ) : ℂ) * ((((c * s * t : ℝ) : ℂ)⁻¹) * v) := by
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hc, Complex.ofReal_ne_zero.mpr hd,
    Complex.ofReal_ne_zero.mpr hs, Complex.ofReal_ne_zero.mpr ht]

/-- Changing the Gram normalization of the finite-volume unit pairing multiplies it by the
ratio of the two normalizations. -/
theorem finiteVolumeJetBBFUnitPairing_rescale
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    {c d s : ℝ} (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) (l m : JetLeg × Q[Γ]) :
    finiteVolumeJetBBFUnitPairing Γ τ g s (d * s) l m =
      ((c / d : ℝ) : ℂ) * finiteVolumeJetBBFUnitPairing Γ τ g s (c * s) l m := by
  unfold finiteVolumeJetBBFUnitPairing
  dsimp only
  split_ifs
  · exact unitPairing_rescale_factor hc.ne' hd.ne' hs.ne' (pow_ne_zero _ hs.ne') _
  · exact (mul_zero _).symm

/-- The Gram threshold of `windingQuotientGram_of_shellBounds`: the common physical Gram cost
`lastMode_physicalShellGramCost` at the shape bound `max 1 ‖S‖`, the inverse bound
`max 1 ‖jetAdaptedMomentumInverse D‖` and the stop `S.scale * s_k`. -/
@[expose] noncomputable def nativeWindingGramThreshold (S : RGTorusShape)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (c₁ cΓ : ℝ) : ℝ :=
  lastMode_physicalShellGramCost (max 1 (rgTorusShapeNorm S))
    (max 1 ‖jetAdaptedMomentumInverse D‖) ((S.scale : ℝ) * infraredScale D.shell k) c₁ cΓ

/-- **Native `wideQuotientGramAt`.** On a fixed torus shape, cutoff and shell, shell bounds at
one weight give a Gram threshold `c₀ ≥ cΓ` such that, at every Gram normalization `cg ≥ c₀`,
the finite-volume unit pairing has a Gram representation by vectors of norm at most one. -/
theorem windingQuotientGram_of_shellBounds (S : RGTorusShape) (D : AdaptedInfraredCutoffData)
    (k : ℕ) {κ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (g : Fin 2 → ℝ × ℝ → ℂ) (hg : SourceRGShellBounds D k κ c₁ cΓ g) :
    ∃ c₀ : ℝ, c₀ = nativeWindingGramThreshold S D k c₁ cΓ ∧ 0 < c₀ ∧ cΓ ≤ c₀ ∧
      ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
      ∀ cg : ℝ, c₀ ≤ cg →
      let Γ := torusFirstStepModePeriodLattice S
      let s := infraredScale D.shell k
      ∃ A B : JetLeg × Q[Γ] → PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar Q[Γ] ℂ)),
        (∀ l m, finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s) l m = ⟪A l, B m⟫_ℂ) ∧
          (∀ l, ‖A l‖ ≤ 1) ∧ (∀ m, ‖B m‖ ≤ 1) := by
  let H := max 1 (rgTorusShapeNorm S)
  let I := max 1 ‖jetAdaptedMomentumInverse D‖
  let s := infraredScale D.shell k
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two k)
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hN : 0 < (S.scale : ℝ) := by positivity
  obtain ⟨c₀, Λ, hc₀, hcost, _, hc₀eq, _, hBudget⟩ := lastMode_physicalShellBudget_of_reservedBounds
    H I ((S.scale : ℝ) * s) c₁ cΓ hH (le_max_left _ _) (mul_pos hN hs) hc₁ hcΓ
  refine ⟨c₀, hc₀eq, hc₀, hcost, ?_⟩
  intro τ hτ cg hcg Γ s'
  have hg' : SourceRGShellBounds D k (0 + κ) c₁ cΓ g := by rwa [zero_add]
  obtain ⟨_, _, A, B, hGram, hA, hB⟩ := hBudget S (le_max_right _ _) D (le_max_right _ _) k 0 κ
    hκ g (wickRadius_lt_pi D k) hg' τ hτ le_rfl
  have hcg₀ : 0 < cg := hc₀.trans_le hcg
  let ratio := c₀ / cg
  have hratio₀ : 0 ≤ ratio := div_nonneg hc₀.le hcg₀.le
  have hratio : ratio ≤ 1 := (div_le_one hcg₀).2 hcg
  refine ⟨A, fun m => (ratio : ℂ) • B m, ?_, hA, ?_⟩
  · intro l m
    rw [finiteVolumeJetBBFUnitPairing_rescale Γ τ g hc₀ hcg₀ hs l m, hGram l m, inner_smul_right]
  · intro m
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hratio₀]
    exact (mul_le_of_le_one_right hratio₀ (hB m)).trans hratio

/-- **Native `windingImagePointAt`.** On a fixed torus shape, cutoff and shell, shell bounds and
a point bound of the shell pairing at one weight `K` give, for every pair of weights `ω, c ≥ 0`
with `ω + c + a √√2 ≤ K`, the shell bounds at `ω`, `c` and `ω + c`, the lifted point bound and
the image-envelope bound with the common point constant `(Cp / cg) * factor`. -/
theorem windingImagePoint_of_shellBounds (S : RGTorusShape) (D : AdaptedInfraredCutoffData)
    (k : ℕ) {K c₁ cΓ Cp : ℝ} (hCp : 0 ≤ Cp) (g : Fin 2 → ℝ × ℝ → ℂ)
    (hg : SourceRGShellBounds D k K c₁ cΓ g)
    (hPoint : ∀ (l m : JetLeg) (z : ℤ × ℤ),
      ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight K (infraredScale D.shell k) z ≤
          Cp * (infraredScale D.shell k) ^ (1 + (l.2.order + m.2.order)))
    (a : ℝ) (ha : 0 < a) :
    ∃ factor : ℝ, 0 < factor ∧
      ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
      ∀ (cg : ℝ), 0 < cg →
      ∀ ω c : ℝ, 0 ≤ ω → 0 ≤ c → ω + c + a * Real.sqrt (Real.sqrt 2) ≤ K →
      let Γ := torusFirstStepModePeriodLattice S
      let s := infraredScale D.shell k
      let point := (Cp / cg) * factor
      SourceRGShellBounds D k ω c₁ cΓ g ∧
      SourceRGShellBounds D k c c₁ cΓ g ∧
      SourceRGShellBounds D k (ω + c) c₁ cΓ g ∧
      (∀ l m z, ‖finiteVolumeBBFLiftedUnitPairing D τ g s cg (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight (ω + c) s z ≤ point) ∧
      ∀ l m q, hmsosSampledShell_unitImageEnvelope Γ g s cg c l m q *
        finiteVolumeJetBBFLineWeight Γ ω s q ≤ point := by
  let H := max 1 (rgTorusShapeNorm S)
  let b := (4 * H)⁻¹
  let s := infraredScale D.shell k
  let N : ℝ := S.scale
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two k)
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have hb : 0 < b := inv_pos.mpr (mul_pos (by norm_num) hH)
  have hN : 0 < N := by dsimp only [N]; positivity
  obtain ⟨L, hL, hLine⟩ := hmsosSampledShell_unitImageEnvelope_le_planarPoint_add_winding
    a b (N * s) ha hb (mul_pos hN hs)
  let factor := 1 + L * Real.exp (-(a / 2) * Real.sqrt (s * (b * N / 2)))
  have hFactor : 0 < factor := add_pos zero_lt_one (mul_pos hL (Real.exp_pos _))
  refine ⟨factor, hFactor, ?_⟩
  intro τ hτ cg hcg ω c hω hc hK Γ s' point
  have hRoot : 0 ≤ a * Real.sqrt (Real.sqrt 2) := mul_nonneg ha.le (Real.sqrt_nonneg _)
  have hωcK : ω + c ≤ K := (le_add_of_nonneg_right hRoot).trans hK
  have hgωc := lastMode_sourceShellBounds_weakenWeight (add_nonneg hω hc) hωcK hg
  have hgω := lastMode_sourceShellBounds_weakenWeight hω (le_add_of_nonneg_right hc) hgωc
  have hgc := lastMode_sourceShellBounds_weakenWeight hc (le_add_of_nonneg_left hω) hgωc
  have hBound := hLine Γ (lastMode_shellPeriodBasis S) N D k hN le_rfl
    (lastMode_shellPeriodBasis_lower S hH (le_max_right _ _)) g τ hτ Cp cg K
  refine ⟨hgω, hgc, hgωc, ?_, ?_⟩
  · intro l m z
    have h0 := hBound 0 (ω + c) hCp hcg le_rfl (by simpa only [zero_add] using hK) hPoint l m
      (z : Q[Γ])
    simp only [finiteVolumeJetBBFLineWeight, zero_mul, Real.exp_zero, mul_one] at h0
    simpa only [finiteVolumeBBFLiftedUnitPairing, sub_zero] using
      (hmsosSampledShell_latticeLine_le_imageEnvelope Γ D k (ω + c) c₁ cΓ cg hcg
        τ hτ g hgωc l m z).trans h0
  · exact hBound ω c hCp hcg hω hK hPoint

/-- **Uniform native `wideQuotientGramAt`.** The Gram threshold is the common physical cost at a
shape bound `H`, an inverse bound `I` and a stop `lo`; it is chosen before the torus shape, the
cutoff and the shell, and serves every shell through the stop (`lo ≤ S.scale · s_k`). -/
theorem windingQuotientGram_uniform {H I lo c₁ cΓ : ℝ} (hH : 1 ≤ H) (hI : 1 ≤ I)
    (hlo : 0 < lo) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ c₀ : ℝ, c₀ = lastMode_physicalShellGramCost H I lo c₁ cΓ ∧ 0 < c₀ ∧ cΓ ≤ c₀ ∧
      ∀ (S : RGTorusShape), rgTorusShapeNorm S ≤ H →
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (k : ℕ) {κ : ℝ}, 0 ≤ κ → ∀ (g : Fin 2 → ℝ × ℝ → ℂ),
      SourceRGShellBounds D k κ c₁ cΓ g →
      lo ≤ (S.scale : ℝ) * infraredScale D.shell k →
      ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
      ∀ cg : ℝ, c₀ ≤ cg →
      let Γ := torusFirstStepModePeriodLattice S
      let s := infraredScale D.shell k
      ∃ A B : JetLeg × Q[Γ] → PiLp 2 (fun _ : Fin 2 => EuclideanSpace ℂ (AddChar Q[Γ] ℂ)),
        (∀ l m, finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s) l m = ⟪A l, B m⟫_ℂ) ∧
          (∀ l, ‖A l‖ ≤ 1) ∧ (∀ m, ‖B m‖ ≤ 1) := by
  obtain ⟨c₀, Λ, hc₀, hcost, _, hc₀eq, _, hBudget⟩ := lastMode_physicalShellBudget_of_reservedBounds
    H I lo c₁ cΓ (zero_lt_one.trans_le hH) hI hlo hc₁ hcΓ
  refine ⟨c₀, hc₀eq, hc₀, hcost, ?_⟩
  intro S hS D hD k κ hκ g hg hStop τ hτ cg hcg Γ s
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two k)
  have hg' : SourceRGShellBounds D k (0 + κ) c₁ cΓ g := by rwa [zero_add]
  obtain ⟨_, _, A, B, hGram, hA, hB⟩ := hBudget S hS D hD k 0 κ
    hκ g (wickRadius_lt_pi D k) hg' τ hτ hStop
  have hcg₀ : 0 < cg := hc₀.trans_le hcg
  let ratio := c₀ / cg
  have hratio₀ : 0 ≤ ratio := div_nonneg hc₀.le hcg₀.le
  have hratio : ratio ≤ 1 := (div_le_one hcg₀).2 hcg
  refine ⟨A, fun m => (ratio : ℂ) • B m, ?_, hA, ?_⟩
  · intro l m
    rw [finiteVolumeJetBBFUnitPairing_rescale Γ τ g hc₀ hcg₀ hs l m, hGram l m, inner_smul_right]
  · intro m
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hratio₀]
    exact (mul_le_of_le_one_right hratio₀ (hB m)).trans hratio

/-- **Uniform native `windingImagePointAt`.** The point factor `1 + L` depends only on the shape
bound `H`, the stop `lo` and the weight `a`; it is chosen before the torus shape, the cutoff
and the shell, and serves every shell through the stop. -/
theorem windingImagePoint_uniform {H lo a : ℝ} (hH : 1 ≤ H) (hlo : 0 < lo) (ha : 0 < a) :
    ∃ factor : ℝ, 0 < factor ∧
      ∀ (S : RGTorusShape), rgTorusShapeNorm S ≤ H →
      ∀ (D : AdaptedInfraredCutoffData) (k : ℕ) {K c₁ cΓ Cp : ℝ}, 0 ≤ Cp →
      ∀ (g : Fin 2 → ℝ × ℝ → ℂ), SourceRGShellBounds D k K c₁ cΓ g →
      (∀ (l m : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing D g).value (l, z) (m, 0)‖ *
          jetKernelOneStepLineWeight K (infraredScale D.shell k) z ≤
            Cp * (infraredScale D.shell k) ^ (1 + (l.2.order + m.2.order))) →
      lo ≤ (S.scale : ℝ) * infraredScale D.shell k →
      ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
      ∀ (cg : ℝ), 0 < cg →
      ∀ ω c : ℝ, 0 ≤ ω → 0 ≤ c → ω + c + a * Real.sqrt (Real.sqrt 2) ≤ K →
      let Γ := torusFirstStepModePeriodLattice S
      let s := infraredScale D.shell k
      let point := (Cp / cg) * factor
      SourceRGShellBounds D k ω c₁ cΓ g ∧
      SourceRGShellBounds D k c c₁ cΓ g ∧
      SourceRGShellBounds D k (ω + c) c₁ cΓ g ∧
      (∀ l m z, ‖finiteVolumeBBFLiftedUnitPairing D τ g s cg (l, z) (m, 0)‖ *
        jetKernelOneStepLineWeight (ω + c) s z ≤ point) ∧
      ∀ l m q, hmsosSampledShell_unitImageEnvelope Γ g s cg c l m q *
        finiteVolumeJetBBFLineWeight Γ ω s q ≤ point := by
  let b := (4 * H)⁻¹
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  have hb : 0 < b := inv_pos.mpr (mul_pos (by norm_num) hH₀)
  obtain ⟨L, hL, hLine⟩ := hmsosSampledShell_unitImageEnvelope_le_planarPoint_add_winding
    a b lo ha hb hlo
  refine ⟨1 + L, add_pos zero_lt_one hL, ?_⟩
  intro S hS D k K c₁ cΓ Cp hCp g hg hPoint hStop τ hτ cg hcg ω c hω hc hK Γ s point
  let N : ℝ := S.scale
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two k)
  have hN : 0 < N := by dsimp only [N]; positivity
  have hWeaken (v : ℝ) (hv : v ≤ (Cp / cg) * (1 + L * Real.exp (-(a / 2) *
      Real.sqrt (s * (b * N / 2))))) : v ≤ point := by
    refine hv.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hCp hcg.le))
    have hE : Real.exp (-(a / 2) * Real.sqrt (s * (b * N / 2))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _))
    nlinarith
  have hRoot : 0 ≤ a * Real.sqrt (Real.sqrt 2) := mul_nonneg ha.le (Real.sqrt_nonneg _)
  have hωcK : ω + c ≤ K := (le_add_of_nonneg_right hRoot).trans hK
  have hgωc := lastMode_sourceShellBounds_weakenWeight (add_nonneg hω hc) hωcK hg
  have hgω := lastMode_sourceShellBounds_weakenWeight hω (le_add_of_nonneg_right hc) hgωc
  have hgc := lastMode_sourceShellBounds_weakenWeight hc (le_add_of_nonneg_left hω) hgωc
  have hBound := hLine Γ (lastMode_shellPeriodBasis S) N D k hN hStop
    (lastMode_shellPeriodBasis_lower S hH₀ hS) g τ hτ Cp cg K
  refine ⟨hgω, hgc, hgωc, ?_, ?_⟩
  · intro l m z
    have h0 := hBound 0 (ω + c) hCp hcg le_rfl (by simpa only [zero_add] using hK) hPoint l m
      (z : Q[Γ])
    simp only [finiteVolumeJetBBFLineWeight, zero_mul, Real.exp_zero, mul_one] at h0
    exact hWeaken _ (by
      simpa only [finiteVolumeBBFLiftedUnitPairing, sub_zero] using
        (hmsosSampledShell_latticeLine_le_imageEnvelope Γ D k (ω + c) c₁ cΓ cg hcg
          τ hτ g hgωc l m z).trans h0)
  · intro l m q
    exact hWeaken _ (hBound ω c hCp hcg hω hK hPoint l m q)

end TiltedIsing.Impl.RG

