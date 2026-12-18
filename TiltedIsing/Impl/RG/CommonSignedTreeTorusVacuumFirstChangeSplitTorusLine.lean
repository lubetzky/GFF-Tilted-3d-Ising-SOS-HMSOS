-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitIndex
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumNativeImages
import Mathlib.Tactic

/-! # Torus line masses with the shortest displacement reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped ENNReal

/-- The shortest representative has the same length in the plane and
in the reflected Fourier coordinates. The minimizing representatives
may depend on the coordinate choice. -/
theorem vacuumTreeShortestShift_modeLength_eq (T : RGTorusShape) (x : HexCoord) :
    let F := torusFirstStepModeCoordinates
    let Γ := rgPeriodLattice T.basis
    let Γ' := torusFirstStepModePeriodLattice T
    momentumNorm (rgIntegerDisplacement (F x + (vacuumTreeShortestShift Γ' (F x)).val)) =
      momentumNorm (rgIntegerDisplacement (x + (vacuumTreeShortestShift Γ x).val)) := by
  intro F Γ Γ'
  let p := vacuumTreeShortestShift Γ x
  let q := vacuumTreeShortestShift Γ' (F x)
  let e := torusFirstStep_periodModeEquiv T
  have hnorm (v : HexCoord) :
      momentumNorm (rgIntegerDisplacement (F v)) = momentumNorm (rgIntegerDisplacement v) := by
    change momentumNorm (v.1, ((-v.2 : ℤ) : ℝ)) = momentumNorm (v.1,v.2)
    simp [momentumNorm]
  have he (v : Γ) : (e v).val = F v.val := rfl
  have hu : q.val = F (e.symm q).val := (congrArg Subtype.val (e.apply_symm_apply q)).symm
  apply le_antisymm
  · exact (vacuumTreeShortestShift_length_le Γ' (F x) (e p)).trans_eq (by rw [he, ← map_add, hnorm])
  · exact (vacuumTreeShortestShift_length_le Γ x (e.symm q)).trans_eq (by rw [hu, ← map_add, hnorm])

/-- The weighted torus line bound controls the same selected length
used by the full shortest lift in the vacuum split. -/
theorem VacuumRegularAllocatedHistory.selectedLength_shortestLift_mode_eq
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} {word : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) word) (l : a.Line) :
    let x := (a.lineSites hT l).1
    let y := (a.lineSites hT l).2
    let z := torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates y
    let Γ := torusFirstStepModePeriodLattice T
    a.selectedLength hT (a.shortestLift hT) l =
      momentumNorm (rgIntegerDisplacement (z + (vacuumTreeShortestShift Γ z).val)) := by
  intro x y z Γ
  rw [VacuumRegularAllocatedHistory.selectedLength, VacuumRegularAllocatedHistory.shortestLift,
    Equiv.apply_symm_apply]
  have h := (vacuumTreeShortestShift_modeLength_eq T (x-y)).symm
  simpa only [map_sub] using h

/-- The normalized absolute mass of one image is exactly the mass of
its absorbed lattice row. Unit phases do not change that mass. -/
theorem physicalVacuumNativeSiteImage_norm_eq
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (x z : HexCoord)
    (γ : torusFirstStepModePeriodLattice T) :
    ‖physicalVacuumNativeSiteImage S O j x z γ‖ =
      ‖physicalVacuumNativeLatticeRow S.family S.member O j
        (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates z + γ.val)‖ := by
  have hgauge : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  simp [physicalVacuumNativeSiteImage, torusFirstTreesWhiteSiteGauge,
    torusFirstTreesBlackSiteGauge, torusFirstStepOrientationCharacter_norm, hgauge]

/-- The torus row with shortest-displacement spatial weights is
bounded by the full weighted planar line mass. Each column and its
images occupy disjoint displacement sets. The estimate is uniform
over twists and torus sizes at the same absorbed planar row. -/
theorem physicalVacuumNativeSite_weightedRow_le_of_periodization
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (x : HexCoord) {n : ℕ}
    (z : Fin n → HexCoord) (C : Fin n → ℂ)
    (hz : Function.Injective (fun i => (torusFirstStepModeCoordinates (z i) :
      HexCoord ⧸ torusFirstStepModePeriodLattice T)))
    (hC : ∀ i, HasSum (physicalVacuumNativeSiteImage S O j x (z i)) (C i))
    {a : ℝ} (ha : 0 ≤ a) :
    let Γ := torusFirstStepModePeriodLattice T
    let d i := torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates (z i)
    let f := physicalVacuumNativeLatticeRow S.family S.member O j
    let mass (p : HexCoord) := firstIntegrationSpatialWeight a p * ‖f p‖
    Summable mass →
    (∑ i, firstIntegrationSpatialWeight a (d i + (vacuumTreeShortestShift Γ (d i)).val) * ‖C i‖) ≤
      ∑' p, mass p := by
  intro Γ d f mass hf
  let lift (i : Fin n) (γ : Γ) : HexCoord := d i + γ.val
  have hproj (i : Fin n) (γ : Γ) : (lift i γ : HexCoord ⧸ Γ) = (d i : HexCoord ⧸ Γ) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (by
      convert γ.property using 1
      dsimp only [lift]
      abel)
  have hinj : Function.Injective (fun p : Σ _ : Fin n, Γ => lift p.1 p.2) := by
    rintro ⟨i,p⟩ ⟨k,q⟩ h
    change lift i p = lift k q at h
    have hq' := (hproj i p).symm.trans ((congrArg (fun w : HexCoord => (w : HexCoord ⧸ Γ)) h).trans (hproj k q))
    have hi : i = k := hz (by
      change ((torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates (z i) :
        HexCoord) : HexCoord ⧸ Γ) =
        (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates (z k) : HexCoord) at hq'
      simp only [QuotientAddGroup.mk_sub] at hq'
      exact sub_right_injective hq')
    subst k
    have hpq : p = q := Subtype.ext (add_left_cancel h)
    rw [hpq]
  let v (i : Fin n) := firstIntegrationSpatialWeight a (d i + (vacuumTreeShortestShift Γ (d i)).val)
  have hdom (i : Fin n) (γ : Γ) :
      v i * ‖physicalVacuumNativeSiteImage S O j x (z i) γ‖ ≤ mass (lift i γ) := by
    rw [physicalVacuumNativeSiteImage_norm_eq]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (vacuumTreeShortestShift_length_le Γ (d i) γ)) ha)
  have hrow (i : Fin n) : v i * ‖C i‖ ≤ ∑' γ, mass (lift i γ) := by
    have hs := hf.comp_injective (fun _ _ he => Subtype.ext (add_left_cancel he) :
      Function.Injective (lift i))
    have h₀ : 0 < v i := Real.exp_pos _
    let b (γ : Γ) := ‖physicalVacuumNativeSiteImage S O j x (z i) γ‖
    have hb : Summable b := by
      apply (hs.mul_left (v i)⁻¹).of_nonneg_of_le (fun _ => norm_nonneg _)
      intro γ
      have h := mul_le_mul_of_nonneg_left (hdom i γ) (inv_nonneg.mpr h₀.le)
      rw [← mul_assoc, inv_mul_cancel₀ h₀.ne', one_mul] at h
      exact h
    have hv := hb.mul_left (v i)
    calc
      _ ≤ v i * (∑' γ, b γ) := mul_le_mul_of_nonneg_left
        (by rw [← (hC i).tsum_eq]; exact norm_tsum_le_tsum_norm hb) h₀.le
      _ ≤ _ := by
        rw [← tsum_mul_left]
        exact hv.tsum_le_tsum (hdom i) hs
  calc
    _ ≤ ∑ i, ∑' γ, mass (lift i γ) := Finset.sum_le_sum (fun i _ => hrow i)
    _ = ∑' p : Σ _ : Fin n, Γ, mass (lift p.1 p.2) := by
      have h : Summable (fun p : Σ _ : Fin n, Γ => mass (lift p.1 p.2)) := hf.comp_injective hinj
      rw [h.tsum_sigma, tsum_fintype]
    _ ≤ _ := tsum_comp_le_tsum_of_inj hf
      (fun p => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hinj

end TiltedIsing.Impl.RG.Packet3

