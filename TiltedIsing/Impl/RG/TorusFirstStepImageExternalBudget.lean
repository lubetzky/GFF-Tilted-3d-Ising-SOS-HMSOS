-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedPlanarSummand

/-! # External-leg mass on the quotient output

The output of one external leg can be summed over the period images
without choosing an ordering of the output set. The modulus is taken
after the entire selected column acts, preserving its cancellations.
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal Classical

/-- At a fixed lifted input, the image mass is the positive pushforward
of its principal external leg through the quotient. -/
theorem torusFirstStep_externalImageMass_eq_fibre (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (rB rW : ℝ) {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (x : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (o : HexVertex) :
    (∑' γ : torusFirstStepModePeriodLattice T, ENNReal.ofReal
      ‖torusFirstStepProjectedExternalImage T L M D y rB rW p hi 0 x o γ‖) =
    ∑' v : {v : HexVertex // quotientHex (rgPeriodLattice T.basis) v =
      quotientHex (rgPeriodLattice T.basis) o}, ENNReal.ofReal
      ‖torusFirstStepProjectedExternalImage T L M D y rB rW p hi 0 x v.val 0‖ := by
  let Λ := rgPeriodLattice T.basis
  let q := quotientHex Λ
  let V := {v : HexVertex // q v = q o}
  let e : Λ ≃ V :=
    { toFun := fun d => ⟨(o.1 + d.val, o.2), by
        apply Prod.ext
        · exact quotientMk_add_period T o.1 d
        · rfl⟩
      invFun := fun v => ⟨v.val.1 - o.1,
        QuotientAddGroup.eq_iff_sub_mem.mp (congrArg Prod.fst v.property)⟩
      left_inv := fun d => Subtype.ext (by change o.1 + d.val - o.1 = d.val; abel)
      right_inv := fun v => Subtype.ext (Prod.ext (by change o.1 + (v.val.1 - o.1) = v.val.1; abel)
        (congrArg Prod.snd v.property).symm) }
  let f (v : HexVertex) := ENNReal.ofReal
    ‖torusFirstStepProjectedExternalImage T L M D y rB rW p hi 0 x v 0‖
  let shift : Λ ≃ Λ := if x.2 then Equiv.neg Λ else Equiv.refl Λ
  let modes := shift.trans (torusFirstStep_periodModeEquiv T).toEquiv
  rw [← modes.tsum_eq, ← e.tsum_eq (fun v => f v.val)]
  apply tsum_congr
  intro δ
  have hshift : modes δ =
      torusFirstStep_periodModeEquiv T (if x.2 then (0 : Λ) - δ else δ - 0) := by
    cases h : x.2 <;> simp [modes, shift, Λ, h]
  rw [hshift]
  simpa only [Pi.zero_apply, Function.comp_apply, f, e, Equiv.coe_fn_mk] using
    congrArg (ENNReal.ofReal ∘ norm)
      (torusFirstStep_projectedExternalImage_shift T L M D y rB rW p hi 0 x o δ)

/-- Summing the external leg over all quotient outputs and their images
gives its full sum over planar outputs. -/
theorem torusFirstStep_externalImageMass_total (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (rB rW : ℝ) {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (x : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1)) :
    (∑' o : QuotientHexVertex (rgPeriodLattice T.basis),
      ∑' γ : torusFirstStepModePeriodLattice T, ENNReal.ofReal
        ‖torusFirstStepProjectedExternalImage T L M D y rB rW p hi 0 x (o.1.out, o.2) γ‖) =
      ∑' v : HexVertex, ENNReal.ofReal
        ‖torusFirstStepProjectedExternalImage T L M D y rB rW p hi 0 x v 0‖ := by
  let q := quotientHex (rgPeriodLattice T.basis)
  let f (v : HexVertex) := ENNReal.ofReal
    ‖torusFirstStepProjectedExternalImage T L M D y rB rW p hi 0 x v 0‖
  change _ = ∑' v, f v
  rw [← (Equiv.sigmaFiberEquiv q).tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro o
  have h : q (o.1.out, o.2) = o := Prod.ext (QuotientAddGroup.out_eq' _) rfl
  rw [torusFirstStep_externalImageMass_eq_fibre]
  change (∑' v : {v : HexVertex // q v = q (o.1.out, o.2)}, f v.val) =
    ∑' v : {v : HexVertex // q v = o}, f v.val
  exact congrArg (fun z => ∑' v : {v : HexVertex // q v = z}, f v.val) h

/-- External image mass on the actual quotient output carrier. -/
@[expose] noncomputable def torusFirstStepExternalImageMassAt
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (x : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (o : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞ :=
  ∑' γ : torusFirstStepModePeriodLattice T, ENNReal.ofReal
    ‖torusFirstStepProjectedExternalImage T L M D y rB rW p hi 0 x (o.1.out, o.2) γ‖

/-- A representative can be used to compute the quotient output mass. -/
theorem torusFirstStep_externalImageMassAt_rep
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (x : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (o : HexVertex) :
    (∑' γ : torusFirstStepModePeriodLattice T, ENNReal.ofReal
      ‖torusFirstStepProjectedExternalImage T L M D y rB rW p hi 0 x o γ‖) =
      torusFirstStepExternalImageMassAt T L M D y rB rW p hi x
        (quotientHex (rgPeriodLattice T.basis) o) := by
  let π := quotientHex (rgPeriodLattice T.basis)
  let v := π o
  unfold torusFirstStepExternalImageMassAt
  rw [torusFirstStep_externalImageMass_eq_fibre, torusFirstStep_externalImageMass_eq_fibre]
  have hv : π (v.1.out, v.2) = π o := Prod.ext (QuotientAddGroup.out_eq' _) rfl
  exact congrArg (fun z => ∑' w : {w : HexVertex // π w = z}, ENNReal.ofReal
    ‖torusFirstStepProjectedExternalImage T L M D y rB rW p hi 0 x w.val 0‖) hv.symm

end TiltedIsing.Impl.RG
