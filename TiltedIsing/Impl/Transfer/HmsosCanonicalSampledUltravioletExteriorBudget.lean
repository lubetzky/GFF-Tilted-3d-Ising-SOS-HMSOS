-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletExterior
public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalExternalBudgets
import TiltedIsing.Impl.RG.FirstStepFamilyExternalPeriodization
import TiltedIsing.Impl.RG.FirstStepFamilyPatch
import Mathlib.Tactic

/-! # Balanced exterior costs on the sampled ultraviolet grid -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped Classical

private theorem sampledUVExterior_kernel_eq {ι : Type*} {C : FirstStepFamilyConstants}
    (L : FirstStepFamilyData ι C) (z : ι) (D : TorusFirstStepCutoff)
    (hext : ∀ k, L.externalMultiplier z k =
      firstStepFamilyPeriodicExternal D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.val) k) :
    firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.val) 0 =
      L.externalKernel z := by
  funext x
  have hd : 0 < 2 * D.cutoff.d.val := mul_pos (by norm_num) D.cutoff.d.property
  rw [L.external_fourier, firstStepFamily_periodicExternal_fourier D.cutoff.weights
    D.profile.support hd D.externalSupportInsideFourierBoundary]
  simp only [Fin.val_zero, pow_zero, one_mul]
  exact congrArg (fun f => normalizedFourierInverse f x) (funext hext).symm

/-- The ordinary exterior coefficient on the actual twisted grid is the
image sum of the very line used by the sampled ultraviolet readout.
The identity preserves the complex phase (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem hmsosSampledUVActualExterior_eq_imageSum {ι : Type*} {C : FirstStepFamilyConstants}
    (L : FirstStepFamilyData ι C) (z : ι) (D : TorusFirstStepCutoff)
    (hext : ∀ k, L.externalMultiplier z k =
      firstStepFamilyPeriodicExternal D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.val) k)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (x : HexCoord) :
    let Γ := torusFirstStepModePeriodLattice T
    torusFirstStepActualExternalQuotientValue (T := T) D y 0 (x : HexCoord ⧸ Γ) =
      ∑' γ : Γ, hmsosSampledUVExteriorLine L z y (x + γ.val) := by
  intro Γ
  let τ := torusFirstStepOrientationCharacter y
  let E := torusFirstStepActualExternalQuotientValue (T := T) D y 0 (x : HexCoord ⧸ Γ)
  have hτ : τ x ≠ 0 := by
    exact norm_ne_zero_iff.mp (by rw [torusFirstStepOrientationCharacter_norm]; exact one_ne_zero)
  have himage : τ x * E =
      firstStepTwistedImageSum Γ (τ⁻¹.compAddMonoidHom Γ.subtype) (L.externalKernel z) x := by
    rw [← sampledUVExterior_kernel_eq L z D hext]
    exact torusFirstStep_actualExternal_eq_localImageSum D y 0 x
  calc
    E = (τ x)⁻¹ * (τ x * E) := by rw [← mul_assoc, inv_mul_cancel₀ hτ, one_mul]
    _ = _ := by
      rw [himage, firstStepTwistedImageSum, ← tsum_mul_left]
      apply tsum_congr
      intro γ
      simp only [hmsosSampledUVExteriorLine, AddChar.compAddMonoidHom_apply,
        AddSubgroup.subtype_apply, AddChar.inv_apply, τ, AddChar.map_add_eq_mul,
        AddChar.map_neg_eq_inv, mul_inv_rev]
      ring

private theorem sampledUVExterior_periodizedMass_le
    (T : RGTorusShape) (y : Fin 3 → ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (f : HexCoord → ℂ)
    (hf : Summable (fun x => firstIntegrationSpatialWeight b x * ‖f x‖)) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    firstStepTorusWeightedNorm Γ a
        (infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype) f) ≤
      firstIntegrationExternalWeightedL1 b f := by
  intro Γ τ
  have hmono (x : HexCoord) :
      firstIntegrationSpatialWeight a x * ‖f x‖ ≤
      firstIntegrationSpatialWeight b x * ‖f x‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))
  have hsum := hf.of_nonneg_of_le (fun _ => by
    unfold firstIntegrationSpatialWeight
    positivity) hmono
  exact (torusFirstStep_twistedKernel_weightedNorms Γ _ (fun γ => by
    rw [AddChar.compAddMonoidHom_apply]
    exact torusFirstStepOrientationCharacter_norm y (-(γ : HexCoord))) a ha f hsum).trans
    (hsum.tsum_le_tsum hmono hf)

set_option backward.isDefEq.respectTransparency false in
/-- The balanced exterior vectors of the sampled ultraviolet patch use the
family's smooth plateau kernel on the actual torus grid. The white row and
an interior black column cost at most the common constant times the square
root of the cutoff radius. Exceptional black columns cost its inverse
square root. The pinned bound retains the unused spatial reserve.

Statement (the proof of Proposition 5.12 [`prop:conditional-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). The radius and mass are those of the common first-step
family. The multiplier identity selects its same physical plateau as in
`hmsosSampledUVSiteReadout_eq_exteriorConvolution`. The exterior vectors
are evaluated on the shifted quotient grid for every unit twist. The
interior bound uses the unmodified Kasteleyn stencil. -/
theorem hmsosSampledUVActualExterior_markedBudgets
    {ι : Type*} {C : FirstStepFamilyConstants}
    (L : FirstStepFamilyData ι C) (z : ι) (D : TorusFirstStepCutoff)
    (hscale : C.scale = D.cutoff.d.val) (hw : L.weights = D.cutoff.weights)
    (hext : ∀ k, L.externalMultiplier z k =
      firstStepFamilyPeriodicExternal D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.val) k)
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V]
    {n t : V → ℕ} {d : ℕ}
    (a b : V → ℝ) (Q : V → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (Q v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (Q v)).white : Set HexCoord))
    (hcharts : ∀ v (p : Fin (t v)), ∃ V₀ : Finset HexCoord,
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V₀ : Set HexCoord) ∪ (V₀.biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
      ∀ i, (S v).patch i = some p → (S v).black i ∈ V₀ ∧ (S v).white i ∈ V₀)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy : ∀ j, ‖y j‖ = 1)
    (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (s ε : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hres : 2 * s + ε ≤ C.externalExponent) :
    let Γ := rgPeriodLattice T.basis
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (Q v) (S v) (hB v) (hW v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let e := torusFirstTreesPhysicalExternalVector ST D y
      (1 / Real.sqrt D.cutoff.d.val) (Real.sqrt D.cutoff.d.val) out
    let cost (x : FirstTreePatchLabel n) (j : Fin (2 * d)) :=
      torusFirstTreesQuotientEdgeCost Γ (torusFirstTreesSelectedSite Γ S x).1 (out j).1
    let M := Real.exp (2 * s + ε) * (3 * Real.exp C.externalExponent * C.externalMass)
    let budget (x : FirstTreePatchLabel n) :=
      if x.2 = true ∨ (S x.1.1).IsWhiteInterior x.1.2 then M * Real.sqrt C.scale
      else M / Real.sqrt C.scale
    (∀ x, (∑ j, ‖torusFirstTreesTransformExternal K e x j‖ * Real.exp (2 * s * cost x j)) ≤
      budget x) ∧
    (∀ x j, ‖torusFirstTreesTransformExternal K e x j‖ * Real.exp (2 * s * cost x j) ≤
      budget x * Real.exp (-ε * cost x j)) := by
  intro Γ ST K e cost M budget
  let q := 2 * s + ε
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hroot : 0 < Real.sqrt C.scale := Real.sqrt_pos.2 C.scale_pos
  have he : e = torusFirstTreesPhysicalExternalVector ST D y
      (1 / Real.sqrt C.scale) (Real.sqrt C.scale) out := by
    dsimp only [e]
    rw [hscale]
  rw [he]
  let B (x : FirstTreePatchLabel n) := torusFirstTreesPhysicalExternalBudget (T := T) S D y
    (1 / Real.sqrt C.scale) (Real.sqrt C.scale) q x
  obtain ⟨_, hrow, hpin⟩ := torusFirstTrees_actualExternal_markedBudgets D a b Q S hB hW
    hcharts y hy₀ (hy 1) (hy 2) (1 / Real.sqrt C.scale) (Real.sqrt C.scale)
    (by positivity) hroot.le out s ε hs hε
  have hkernel := sampledUVExterior_kernel_eq L z D hext
  let Γm := torusFirstStepModePeriodLattice T
  let τ := (torusFirstStepOrientationCharacter y)⁻¹
  let mass (f : HexCoord → ℂ) := firstStepTorusWeightedNorm Γm q
    (infraredTwistedPeriodization Γm (τ.compAddMonoidHom Γm.subtype) f)
  have hwhite : mass (L.externalKernel z) ≤ C.externalMass :=
    (sampledUVExterior_periodizedMass_le T y hq hres _ (L.external_summable z)).trans
      (L.external_mass z)
  have hblack (x : FirstTreePatchLabel n) :
      mass (firstStepFamilyBlackKernel (S x.1.1) L.weights (L.externalKernel z) x.1.2) ≤
        3 * Real.exp C.externalExponent * C.externalMass := by
    obtain ⟨hsm, hl⟩ := firstStepFamilyBlackKernel_weightedL1_le (S x.1.1) L.weights
      (L.externalKernel z) x.1.2 C.externalExponent C.externalExponent_pos.le
      (L.external_summable z)
    exact (sampledUVExterior_periodizedMass_le T y hq hres _ hsm).trans
      (hl.trans (mul_le_mul_of_nonneg_left (L.external_mass z) (by positivity)))
  have hinterior (x : FirstTreePatchLabel n) (hx : (S x.1.1).IsWhiteInterior x.1.2) :
      mass (firstStepFamilyBlackKernel (S x.1.1) L.weights (L.externalKernel z) x.1.2) ≤
        C.externalMass * C.scale := by
    rw [show firstStepFamilyBlackKernel (S x.1.1) L.weights (L.externalKernel z) x.1.2 =
      L.externalInterior z from funext (firstStepFamilyBlackKernel_interior L z (S x.1.1) _ hx)]
    exact (sampledUVExterior_periodizedMass_le T y hq hres _ (L.external_interior_summable z)).trans
      (L.external_interior_mass z)
  have hlarge : C.externalMass ≤ 3 * Real.exp C.externalExponent * C.externalMass := by
    have hexp := Real.one_le_exp C.externalExponent_pos.le
    exact le_mul_of_one_le_left C.externalMass_pos.le (by linarith)
  have hM₁ : Real.exp q * C.externalMass ≤ M :=
    mul_le_mul_of_nonneg_left hlarge (Real.exp_pos _).le
  have hB' (x : FirstTreePatchLabel n) : B x ≤ budget x := by
    by_cases hx : x.2 = true
    · simp only [B, torusFirstTreesPhysicalExternalBudget, hx, ite_true, budget, true_or]
      rw [hkernel, mul_assoc, mul_comm M]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hwhite (Real.exp_pos _).le).trans hM₁) hroot.le
    have hx' := Bool.eq_false_iff.mpr hx
    have hb : B x = (1 / Real.sqrt C.scale) * Real.exp q *
        mass (firstStepFamilyBlackKernel (S x.1.1) L.weights (L.externalKernel z) x.1.2) := by
      simp only [B, torusFirstTreesPhysicalExternalBudget, hx', Bool.false_eq_true, ite_false,
        mass, Γm, τ]
      have heq : firstBalanceBlackKernel (S x.1.1) D.cutoff.weights D.profile.toFun
          (2 * D.cutoff.d.val) x.1.2 =
          firstStepFamilyBlackKernel (S x.1.1) L.weights (L.externalKernel z) x.1.2 := by
        rw [hw, ← hkernel]
        unfold firstBalanceBlackKernel firstStepFamilyBlackKernel
        rfl
      rw [heq]
    rw [hb, mul_assoc]
    by_cases hi : (S x.1.1).IsWhiteInterior x.1.2
    · simp only [budget, hi, or_true, ite_true]
      calc
        _ ≤ (1 / Real.sqrt C.scale) * (Real.exp q * (C.externalMass * C.scale)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hinterior x hi)
            (Real.exp_pos _).le) (by positivity)
        _ = (Real.exp q * C.externalMass) * Real.sqrt C.scale := by
          field_simp [hroot.ne']
          rw [Real.sq_sqrt C.scale_pos.le, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_right hM₁ hroot.le
    · simp only [budget, hx', Bool.false_eq_true, hi, or_self, ite_false]
      rw [one_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hblack x) (Real.exp_pos _).le)
        (inv_nonneg.mpr hroot.le)
  exact ⟨fun x => (hrow x).trans (hB' x),
    fun x j => (hpin x j).trans (mul_le_mul_of_nonneg_right (hB' x) (Real.exp_pos _).le)⟩

end TiltedIsing.Impl.Transfer

end
