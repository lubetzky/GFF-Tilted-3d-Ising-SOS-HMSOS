-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3ReceivingPairing
import Mathlib.Tactic

/-! # Receiving-fibre regrouping of the native regular covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

private theorem physicalT3Pairing_fourier
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) (v : Fin 2)
    (m m' : JetMultiIndex) (x y : Q[T]) :
    let D := physicalNativeShellChart A
    let q (χ : AddChar Q[T] ℂ) := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) (v, χ)
    let c (χ : AddChar Q[T] ℂ) := physicalTorusGridMatrix G A k h
      (G.grid.symm (v, χ)) (G.grid.symm (v, χ))
    physicalTorusPairing Γ[T] (G.flavorTwist A) A k h
        ((jetBlackLabel v, m), x) ((jetWhiteLabel v, m'), y) =
      (Fintype.card Q[T] : ℂ)⁻¹ * ∑ χ : AddChar Q[T] ℂ,
        (jetLegMultiplier (jetBlackLabel v) m (q χ) * χ x) * c χ *
          (jetLegMultiplier (jetWhiteLabel v) m' (q χ) * (χ y)⁻¹) := by
  intro D q c
  have hτ : ∀ z, ‖G.flavorTwist A v z‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one A.shell.p (physicalTorusBoundary G)
      (fun z => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]) v
  rw [physicalTorusPairing_eq_grid G A k h (v,m,x) (v,m',y)]
  unfold finiteVolumeBBFGridPairing
  simp only [ite_true]
  rw [finiteVolumeJetGaugeShell_eq_fourier_pullback Γ[T] _ hτ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  have hc : c χ = criticalComplexShells D (physicalShellRatio h) false k v (q χ) := by
    dsimp only [c]
    rw [physicalTorusGridMatrix_eq_grid]
    simp only [finiteVolumeBBFGridCovariance, Matrix.diagonal_apply_eq, Equiv.apply_symm_apply]
    rfl
  rw [hc]
  change ((Fintype.card Q[T] : ℂ)⁻¹ * jetLegMultiplier (jetBlackLabel v) m (q χ) * χ x) *
    criticalComplexShells D (physicalShellRatio h) false k v (q χ) *
    (jetLegMultiplier (jetWhiteLabel v) m' (q χ) * (χ y)⁻¹) = _
  ring

/-- In a colour-compatible native pairing, sum the receiving sites of
the black endpoint over the whole quotient. This absorbs its sharp
projector before the spatial estimate and retains its derivative. -/
theorem physicalT3_preparedBlack_sum_pairing
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) (z : ℂ) (v : Fin 2)
    (m m' : JetMultiIndex) (x y : Q[T]) :
    let b := jetBlackLabel v
    let w := jetWhiteLabel v
    let g := physicalTorusPairing Γ[T] (G.flavorTwist A) A k h
    (∑ u : Q[T], physicalT3PreparedSiteSlot G A k z ((b, m), x) u *
        g ((b, JetMultiIndex.zero), u) ((w, m'), y)) =
      (if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))) * g ((b, m), x) ((w, m'), y) := by
  intro b w g
  let D := physicalNativeShellChart A
  let q (χ : AddChar Q[T] ℂ) := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) (v, χ)
  let a (χ : AddChar Q[T] ℂ) :=
    (Fintype.card Q[T] : ℂ)⁻¹ * (jetLegMultiplier w m' (q χ) * (χ y)⁻¹)
  have hv : infraredLabelFlavor b = v := by
    apply Fin.ext
    simp [b, jetBlackLabel, infraredLabelFlavor]
  have hb : b.val % 2 = 0 := by simp [b, jetBlackLabel]
  have hp (u : Q[T]) (d : JetMultiIndex) :
      g ((b, d), u) ((w, m'), y) = ∑ χ : AddChar Q[T] ℂ,
        (jetLegMultiplier b d (q χ) * χ u) *
          (physicalTorusGridMatrix G A k h (G.grid.symm (v,χ)) (G.grid.symm (v,χ)) * a χ) := by
    rw [show g ((b, d), u) ((w, m'), y) = _ from physicalT3Pairing_fourier G A k h v d m' u y]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    dsimp only [a, q]
    ring
  simp_rw [hp]
  simpa only [hv, finiteVolumeBBFCharge, hb, ite_true, jetLegMultiplier_zero, one_mul, a, q, D] using
    (physicalT3_preparedSiteSlot_sum_mul_shell G A k h z ((b,m),x) a)

/-- The same exact regrouping on the white endpoint, with its inverse
quotient character and with the inverse volume still attached to the
native pairing. -/
theorem physicalT3_preparedWhite_sum_pairing
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) (z : ℂ) (v : Fin 2)
    (m m' : JetMultiIndex) (x y : Q[T]) :
    let b := jetBlackLabel v
    let w := jetWhiteLabel v
    let g := physicalTorusPairing Γ[T] (G.flavorTwist A) A k h
    (∑ u : Q[T], physicalT3PreparedSiteSlot G A k z ((w, m'), y) u *
        g ((b, m), x) ((w, JetMultiIndex.zero), u)) =
      (if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))) * g ((b, m), x) ((w, m'), y) := by
  intro b w g
  let D := physicalNativeShellChart A
  let q (χ : AddChar Q[T] ℂ) := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) (v, χ)
  let a (χ : AddChar Q[T] ℂ) :=
    (Fintype.card Q[T] : ℂ)⁻¹ * (jetLegMultiplier b m (q χ) * χ x)
  have hv : infraredLabelFlavor w = v := by
    apply Fin.ext
    dsimp [w, jetWhiteLabel, infraredLabelFlavor]
    omega
  have hw : ¬ w.val % 2 = 0 := by
    dsimp [w, jetWhiteLabel]
    omega
  have hp (u : Q[T]) (d : JetMultiIndex) :
      g ((b, m), x) ((w, d), u) = ∑ χ : AddChar Q[T] ℂ,
        (jetLegMultiplier w d (q χ) * (χ u)⁻¹) *
          (physicalTorusGridMatrix G A k h (G.grid.symm (v,χ)) (G.grid.symm (v,χ)) * a χ) := by
    rw [show g ((b, m), x) ((w, d), u) = _ from physicalT3Pairing_fourier G A k h v m d x u]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    dsimp only [a, q]
    ring
  simp_rw [hp]
  simpa only [hv, finiteVolumeBBFCharge, hw, ite_false, AddChar.inv_apply, AddChar.map_neg_eq_inv,
    jetLegMultiplier_zero, one_mul, a, q, D] using
    (physicalT3_preparedSiteSlot_sum_mul_shell G A k h z ((w,m'),y) a)

/-- A selected line or residual entry with two inherited endpoints
absorbs one field conversion at each end when both receiving fibres
are complete. The resulting differentiated entry is the original
native covariance at the emitted positions. -/
theorem physicalT3_preparedBoth_sum_pairing
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) (z : ℂ) (v : Fin 2)
    (m m' : JetMultiIndex) (x y : Q[T]) :
    let b := jetBlackLabel v
    let w := jetWhiteLabel v
    let g := physicalTorusPairing Γ[T] (G.flavorTwist A) A k h
    (∑ u : Q[T], ∑ t : Q[T],
      physicalT3PreparedSiteSlot G A k z ((b, m), x) u *
      physicalT3PreparedSiteSlot G A k z ((w, m'), y) t *
      g ((b, JetMultiIndex.zero), u) ((w, JetMultiIndex.zero), t)) =
      (if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))) ^ 2 * g ((b, m), x) ((w, m'), y) := by
  intro b w g
  let U : ℂ := if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))
  calc
    _ = ∑ u : Q[T], U *
        (physicalT3PreparedSiteSlot G A k z ((b,m),x) u *
          g ((b, JetMultiIndex.zero), u) ((w, m'), y)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [show (∑ t : Q[T], physicalT3PreparedSiteSlot G A k z ((b,m),x) u *
            physicalT3PreparedSiteSlot G A k z ((w,m'),y) t *
            g ((b, JetMultiIndex.zero),u) ((w, JetMultiIndex.zero),t)) =
          physicalT3PreparedSiteSlot G A k z ((b,m),x) u *
            (∑ t : Q[T], physicalT3PreparedSiteSlot G A k z ((w,m'),y) t *
              g ((b, JetMultiIndex.zero),u) ((w, JetMultiIndex.zero),t)) by
        simp only [Finset.mul_sum, mul_assoc]]
      rw [physicalT3_preparedWhite_sum_pairing G A k h z v JetMultiIndex.zero m' u y]
      exact mul_left_comm _ U _
    _ = _ := by
      rw [← Finset.mul_sum, physicalT3_preparedBlack_sum_pairing G A k h z v m m' x y]
      rw [pow_two, mul_assoc]

/-- Each black receiving site has some white partner with a nonzero
native covariance whenever this flavour has a nonzero shell mode. -/
private theorem physicalT3Pairing_exists_right_ne_zero
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) (v : Fin 2)
    (χ : AddChar Q[T] ℂ) (x : Q[T])
    (hc : physicalTorusGridMatrix G A k h (G.grid.symm (v,χ)) (G.grid.symm (v,χ)) ≠ 0) :
    ∃ y : Q[T], physicalTorusPairing Γ[T] (G.flavorTwist A) A k h
      ((jetBlackLabel v, JetMultiIndex.zero), x) ((jetWhiteLabel v, JetMultiIndex.zero), y) ≠ 0 := by
  by_contra! hz
  let N : ℂ := Fintype.card Q[T]
  let c (η : AddChar Q[T] ℂ) :=
    physicalTorusGridMatrix G A k h (G.grid.symm (v,η)) (G.grid.symm (v,η))
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have horth (η : AddChar Q[T] ℂ) :
      (∑ u : Q[T], (η u)⁻¹ * χ u) = if η = χ then N else 0 := by
    have he : (∑ u : Q[T], (η u)⁻¹ * χ u) = ∑ u : Q[T], (χ / η) u := by
      apply Finset.sum_congr rfl
      intro u _
      rw [AddChar.div_apply, AddChar.map_neg_eq_inv, mul_comm]
    rw [he, AddChar.sum_eq_ite]
    simp [N, show χ / η = 0 ↔ η = χ by change χ / η = 1 ↔ _; rw [div_eq_one, eq_comm]]
  have hs (y : Q[T]) : (∑ η : AddChar Q[T] ℂ, (η x * c η) * (η y)⁻¹) = 0 := by
    have hy := hz y
    rw [physicalT3Pairing_fourier G A k h v _ _ x y] at hy
    simp only [jetLegMultiplier_zero, one_mul] at hy
    exact (mul_eq_zero.mp hy).resolve_left (inv_ne_zero hN)
  have hsum : (∑ y : Q[T], (∑ η : AddChar Q[T] ℂ, (η x * c η) * (η y)⁻¹) * χ y) =
      χ x * c χ * N := by
    calc
      _ = ∑ y : Q[T], ∑ η : AddChar Q[T] ℂ, (η x * c η) * ((η y)⁻¹ * χ y) := by
        simp only [Finset.sum_mul, mul_assoc]
      _ = ∑ η : AddChar Q[T] ℂ, (η x * c η) * ∑ y : Q[T], (η y)⁻¹ * χ y := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
      _ = _ := by
        simp_rw [horth]
        simp
  simp only [hs, zero_mul, Finset.sum_const_zero] at hsum
  exact (mul_ne_zero (mul_ne_zero (χ.val_isUnit x).ne_zero hc) hN) hsum.symm

/-- A sharp preparation coefficient at an off-diagonal black receiving
site can survive multiplication by both inherited slots and the actual
next-shell covariance. Thus an individual term has no plane preimage
when the proposed inverse identifies emission and reception. -/
theorem physicalT3_nonzero_offDiagonal_pairing_term_of_active_drop
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) (z : ℂ) (v : Fin 2)
    (χ η : AddChar Q[T] ℂ)
    (hscale : (if k = 0 then (1 : ℂ) else (1 + z)^(-(1/2 : ℂ))) ≠ 0)
    (hχ : adaptedInfraredCutoff (physicalNativeShellChart A) k
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist (physicalNativeShellChart A)) (v, χ)) ≠ 0)
    (hη : adaptedInfraredCutoff (physicalNativeShellChart A) k
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist (physicalNativeShellChart A)) (v, η)) = 0)
    (hc : physicalTorusGridMatrix G A k h (G.grid.symm (v,χ)) (G.grid.symm (v,χ)) ≠ 0) :
    let b := jetBlackLabel v
    let w := jetWhiteLabel v
    let g := physicalTorusPairing Γ[T] (G.flavorTwist A) A k h
    ∃ r t y : Q[T],
      physicalT3PreparedSiteSlot G A k z ((b, JetMultiIndex.zero), 0) r *
      physicalT3PreparedSiteSlot G A k z ((w, JetMultiIndex.zero), y) t *
      g ((b, JetMultiIndex.zero), r) ((w, JetMultiIndex.zero), t) ≠ 0 ∧
      ¬ ∃ x : ℤ × ℤ, (x : Q[T]) = 0 ∧ (x : Q[T]) = r := by
  intro b w g
  have hv : infraredLabelFlavor b = v := by
    apply Fin.ext
    simp [b, jetBlackLabel, infraredLabelFlavor]
  obtain ⟨r, hr, hPlane⟩ := physicalT3_preparedSiteSlot_no_diagonalPlaneLift_of_active_drop
    G A k z b χ η hscale (by simpa only [hv] using hχ) (by simpa only [hv] using hη)
  obtain ⟨y, hy⟩ := physicalT3Pairing_exists_right_ne_zero G A k h v χ r hc
  have hs := physicalT3_preparedWhite_sum_pairing G A k h z v
    JetMultiIndex.zero JetMultiIndex.zero r y
  have ht : ∃ t : Q[T], physicalT3PreparedSiteSlot G A k z ((w, JetMultiIndex.zero), y) t *
      g ((b, JetMultiIndex.zero), r) ((w, JetMultiIndex.zero), t) ≠ 0 := by
    by_contra! ht
    have hzero : (∑ t : Q[T], physicalT3PreparedSiteSlot G A k z ((w, JetMultiIndex.zero), y) t *
        g ((b, JetMultiIndex.zero), r) ((w, JetMultiIndex.zero), t)) = 0 := by
      simp only [ht, Finset.sum_const_zero]
    exact (mul_ne_zero hscale hy) (hs.symm.trans hzero)
  obtain ⟨t, ht⟩ := ht
  exact ⟨r, t, y, by rw [mul_assoc]; exact mul_ne_zero hr ht, hPlane⟩

end TiltedIsing.Impl.RG.Packet3
